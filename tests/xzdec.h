/* In-memory decoder of .xz files whose blocks use the LZMA2 filter alone (what `xz` and Python's
 * lzma module write by default: no BCJ or delta filter).  For the reference tables of
 * tests/reftab.h, which are kept compressed on disk.
 *
 * Provenance and licence: written for mathri after the LZMA specification (the LZMA SDK's
 * LzmaDec.c and Lzma2Dec.c, Igor Pavlov, public domain, and XZ Embedded, public domain, give the
 * same algorithm); no code was copied.  This file is released into the public domain under the same
 * terms (CC0 where public domain does not exist).
 *
 * Not done: the CRC of the blocks and of the index (the callers check a hash of the contents),
 * several streams in one file, and other filters.  Errors give a message, not a crash, whatever the
 * input.
 *
 *     uint64_t n;
 *     const char *e = xzdec_size(in, len, &n);                  the size of the decoded data
 *     if (!e) e = xzdec_decode(in, len, out, n);                out: n bytes
 */
#ifndef MATHRI_XZDEC_H
#define MATHRI_XZDEC_H

#include <stddef.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ---- the container ---- */

/* The varint at *p (at most 9 bytes) below end; 0 on success. */
static inline int xzdec_varint(const uint8_t **p, const uint8_t *end, uint64_t *v) {
  *v = 0;
  for (int i = 0; i < 9 && *p < end; i++) {
    uint8_t b = *(*p)++;
    *v |= (uint64_t)(b & 0x7f) << (7 * i);
    if (!(b & 0x80)) return 0;
  }
  return 1;
}

static inline unsigned xzdec_checklen(unsigned type) {
  static const unsigned len[16] = {0, 4, 4, 4, 8, 8, 8, 16, 16, 16, 32, 32, 32, 64, 64, 64};
  return len[type & 15];
}

/* The sum of the uncompressed sizes of the blocks, from the index. */
static inline const char *xzdec_size(const uint8_t *in, size_t n, uint64_t *size) {
  static const uint8_t magic[6] = {0xFD, '7', 'z', 'X', 'Z', 0};
  if (n < 12 + 12 + 8 || memcmp(in, magic, 6) || in[6] != 0) return "not an .xz file";
  const uint8_t *ft = in + n - 12;
  if (ft[10] != 'Y' || ft[11] != 'Z') return "bad .xz footer (several streams or padding?)";
  uint64_t isz = ((uint64_t)ft[4] | (uint64_t)ft[5] << 8 | (uint64_t)ft[6] << 16 |
                  (uint64_t)ft[7] << 24) * 4 + 4;
  if (isz > n - 24) return "bad .xz index size";
  const uint8_t *p = ft - isz, *end = ft;
  uint64_t nrec, total = 0;
  if (*p++ != 0 || xzdec_varint(&p, end, &nrec)) return "bad .xz index";
  for (uint64_t i = 0; i < nrec; i++) {
    uint64_t unp, u;
    if (xzdec_varint(&p, end, &unp) || xzdec_varint(&p, end, &u)) return "bad .xz index";
    if (u > ((uint64_t)1 << 40) || (total += u) > ((uint64_t)1 << 40)) return "unreasonable size";
  }
  *size = total;
  return NULL;
}

/* ---- LZMA ---- */

enum { XZ_LC_MAX = 4 };

typedef struct {
  const uint8_t *in, *end;
  uint32_t range, code;
  int err;
} xzdec_rc;

typedef struct {
  uint16_t is_match[12][16], is_rep[12], is_g0[12], is_g1[12], is_g2[12], is_rep0long[12][16];
  uint16_t slot[4][64], spec[115], align[16];
  uint16_t len[2][2 + 16 * 8 * 2 + 256]; /* choice, choice2, low[16][8], mid[16][8], high[256] */
  uint16_t lit[0x300 << XZ_LC_MAX];
  uint32_t state, rep[4];
  unsigned lc, lp, pb;
} xzdec_lzma;

static inline void xzdec_norm(xzdec_rc *r) {
  if (r->range < ((uint32_t)1 << 24)) {
    r->range <<= 8;
    uint8_t b = 0;
    if (r->in < r->end) b = *r->in++; else r->err = 1;
    r->code = (r->code << 8) | b;
  }
}

static inline unsigned xzdec_bit(xzdec_rc *r, uint16_t *p) {
  xzdec_norm(r);
  uint32_t bound = (r->range >> 11) * *p;
  if (r->code < bound) {
    r->range = bound;
    *p += (2048 - *p) >> 5;
    return 0;
  }
  r->range -= bound;
  r->code -= bound;
  *p -= *p >> 5;
  return 1;
}

static inline unsigned xzdec_tree(xzdec_rc *r, uint16_t *p, int bits) {
  unsigned m = 1;
  for (int i = 0; i < bits; i++) m = (m << 1) | xzdec_bit(r, p + m);
  return m - ((unsigned)1 << bits);
}

static inline unsigned xzdec_rtree(xzdec_rc *r, uint16_t *p, int bits) {
  unsigned m = 1, v = 0;
  for (int i = 0; i < bits; i++) {
    unsigned b = xzdec_bit(r, p + m);
    m = (m << 1) | b;
    v |= b << i;
  }
  return v;
}

static inline void xzdec_reset(xzdec_lzma *s) {
  uint16_t *p = (uint16_t *)s;
  for (size_t i = 0; i < offsetof(xzdec_lzma, state) / 2; i++) p[i] = 1024;
  s->state = 0;
  s->rep[0] = s->rep[1] = s->rep[2] = s->rep[3] = 0;
}

static inline unsigned xzdec_len(xzdec_rc *r, uint16_t *p, unsigned ps) {
  if (!xzdec_bit(r, p)) return xzdec_tree(r, p + 2 + ps * 8, 3);
  if (!xzdec_bit(r, p + 1)) return 8 + xzdec_tree(r, p + 2 + 128 + ps * 8, 3);
  return 16 + xzdec_tree(r, p + 2 + 256, 8);
}

/* Decode one LZMA chunk of `n` bytes into out[pos .. pos + n); base: where the dictionary starts.
   NULL if fine. */
static inline const char *xzdec_chunk(xzdec_lzma *s, xzdec_rc *r, uint8_t *out, size_t base,
                                      size_t pos, size_t n) {
  const size_t stop = pos + n;
  const unsigned pbm = (1u << s->pb) - 1, lpm = (1u << s->lp) - 1;
  uint32_t st = s->state, r0 = s->rep[0], r1 = s->rep[1], r2 = s->rep[2], r3 = s->rep[3];
  while (pos < stop) {
    if (r->err) return "truncated LZMA data";
    unsigned ps = (unsigned)(pos - base) & pbm;
    if (!xzdec_bit(r, &s->is_match[st][ps])) {
      unsigned prev = pos > base ? out[pos - 1] : 0;
      uint16_t *p = s->lit + 0x300 * ((((unsigned)(pos - base) & lpm) << s->lc) + (prev >> (8 - s->lc)));
      unsigned sym = 1;
      if (st >= 7) {
        if (r0 >= pos - base) return "bad LZMA distance";
        unsigned mb = out[pos - r0 - 1], offs = 0x100;
        do {
          mb <<= 1;
          unsigned mbit = mb & offs, b = xzdec_bit(r, p + offs + mbit + sym);
          sym = (sym << 1) | b;
          offs &= b ? mbit : ~mbit;
        } while (sym < 0x100);
      } else {
        do sym = (sym << 1) | xzdec_bit(r, p + sym); while (sym < 0x100);
      }
      out[pos++] = (uint8_t)sym;
      st = st < 4 ? 0 : st < 10 ? st - 3 : st - 6;
      continue;
    }
    unsigned len;
    if (!xzdec_bit(r, &s->is_rep[st])) {
      len = xzdec_len(r, s->len[0], ps);
      r3 = r2; r2 = r1; r1 = r0;
      unsigned ls = len < 4 ? len : 3, sl = xzdec_tree(r, s->slot[ls], 6);
      if (sl < 4) r0 = sl;
      else {
        unsigned nd = (sl >> 1) - 1;
        r0 = (2 | (sl & 1));
        if (sl < 14) {
          r0 <<= nd;
          r0 += xzdec_rtree(r, s->spec + r0 - sl - 1, (int)nd);
        } else {
          for (unsigned i = 0; i < nd - 4; i++) {
            xzdec_norm(r);
            r->range >>= 1;
            unsigned b = r->code >= r->range;
            if (b) r->code -= r->range;
            r0 = (r0 << 1) | b;
          }
          r0 = (r0 << 4) | xzdec_rtree(r, s->align, 4);
          if (r0 == 0xFFFFFFFFu) return "unexpected LZMA end marker";
        }
      }
      st = st < 7 ? 7 : 10;
    } else {
      if (pos == base) return "bad LZMA repeat";
      if (!xzdec_bit(r, &s->is_g0[st])) {
        if (!xzdec_bit(r, &s->is_rep0long[st][ps])) {
          if (r0 >= pos - base) return "bad LZMA distance";
          out[pos] = out[pos - r0 - 1];
          pos++;
          st = st < 7 ? 9 : 11;
          continue;
        }
      } else {
        uint32_t d;
        if (!xzdec_bit(r, &s->is_g1[st])) d = r1;
        else {
          if (!xzdec_bit(r, &s->is_g2[st])) d = r2;
          else { d = r3; r3 = r2; }
          r2 = r1;
        }
        r1 = r0;
        r0 = d;
      }
      len = xzdec_len(r, s->len[1], ps);
      st = st < 7 ? 8 : 11;
    }
    len += 2;
    if (r0 >= pos - base) return "bad LZMA distance";
    if (len > stop - pos) return "LZMA match past the end of its chunk";
    const uint8_t *from = out + pos - r0 - 1;
    uint8_t *to = out + pos;
    if (r0 + 1 >= len) memcpy(to, from, len);
    else for (unsigned i = 0; i < len; i++) to[i] = from[i];
    pos += len;
  }
  if (r->err) return "truncated LZMA data";
  s->state = st; s->rep[0] = r0; s->rep[1] = r1; s->rep[2] = r2; s->rep[3] = r3;
  return NULL;
}

/* One LZMA2 stream at *pp: out + *pos, the dictionary starting at out + base. */
static inline const char *xzdec_lzma2(xzdec_lzma *s, const uint8_t **pp, const uint8_t *end,
                                      uint8_t *out, size_t outn, size_t base, size_t *pos) {
  const uint8_t *p = *pp;
  int have_props = 0;
  for (;;) {
    if (p >= end) return "truncated LZMA2 data";
    unsigned c = *p++;
    if (c == 0) break;
    if (c == 1) base = *pos;
    if (c < 0x80) {
      if (c > 2) return "bad LZMA2 control byte";
      if (end - p < 2) return "truncated LZMA2 data";
      size_t n = ((size_t)p[0] << 8 | p[1]) + 1;
      p += 2;
      if ((size_t)(end - p) < n) return "truncated LZMA2 data";
      if (n > outn - *pos) return "decoded data larger than the index says";
      memcpy(out + *pos, p, n);
      p += n;
      *pos += n;
      continue;
    }
    if (end - p < 4) return "truncated LZMA2 data";
    size_t un = (((size_t)(c & 0x1f) << 16) | (size_t)p[0] << 8 | p[1]) + 1;
    size_t pn = ((size_t)p[2] << 8 | p[3]) + 1;
    p += 4;
    unsigned mode = (c >> 5) & 3;
    if (mode == 3) base = *pos;
    if (mode >= 2) {
      if (p >= end) return "truncated LZMA2 data";
      unsigned pr = *p++, lc = pr % 9, lp = pr / 9 % 5, pb = pr / 45;
      if (pr >= 225 || lc + lp > XZ_LC_MAX) return "unsupported LZMA properties";
      s->lc = lc; s->lp = lp; s->pb = pb;
      have_props = 1;
    }
    if (!have_props) return "LZMA2 chunk without properties";
    if (mode >= 1) xzdec_reset(s);
    if ((size_t)(end - p) < pn || pn < 5) return "truncated LZMA2 data";
    if (un > outn - *pos) return "decoded data larger than the index says";
    xzdec_rc r = {p + 5, p + pn, 0, 0, 0};
    if (p[0] != 0) return "bad LZMA range coder start";
    r.range = 0xFFFFFFFFu;
    r.code = (uint32_t)p[1] << 24 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 8 | p[4];
    const char *e = xzdec_chunk(s, &r, out, base, *pos, un);
    if (e) return e;
    *pos += un;
    p += pn;
  }
  *pp = p;
  return NULL;
}

/* Decode the whole file into out, which must be exactly the size xzdec_size gave. */
static inline const char *xzdec_decode(const uint8_t *in, size_t n, uint8_t *out, size_t outn) {
  /* the footer's backward size says where the index, the end of the blocks, starts */
  const uint8_t *ft = in + n - 12;
  uint64_t isz = ((uint64_t)ft[4] | (uint64_t)ft[5] << 8 | (uint64_t)ft[6] << 16 |
                  (uint64_t)ft[7] << 24) * 4 + 4;
  if (n < 24 + isz) return "bad .xz index size";
  const uint8_t *p = in + 12, *iend = ft - isz;
  unsigned chk = xzdec_checklen(in[7]);
  xzdec_lzma *s = malloc(sizeof *s);
  if (!s) return "out of memory";
  size_t pos = 0;
  const char *e = NULL;
  while (!e && p < iend) {
    if (*p == 0) { e = "bad .xz block header"; break; }
    const uint8_t *b = p, *h = p + 1, *he = p + ((size_t)*p + 1) * 4;
    if (he > iend) { e = "truncated .xz block header"; break; }
    unsigned fl = *h++;
    uint64_t v;
    if ((fl & 3) != 0 || (fl & 0x3c)) { e = "unsupported .xz filters"; break; }
    if (fl & 0x40) if (xzdec_varint(&h, he, &v)) { e = "bad .xz block header"; break; }
    if (fl & 0x80) if (xzdec_varint(&h, he, &v)) { e = "bad .xz block header"; break; }
    uint64_t id, ps;
    if (xzdec_varint(&h, he, &id) || xzdec_varint(&h, he, &ps) || id != 0x21 || ps != 1 ||
        h >= he || *h > 40) { e = "the .xz blocks are not plain LZMA2"; break; }
    p = he;
    e = xzdec_lzma2(s, &p, iend, out, outn, pos, &pos);
    if (e) break;
    p += (4 - (size_t)(p - b) % 4) % 4 + chk; /* block padding, then the check */
  }
  free(s);
  if (!e && pos != outn) e = "decoded size differs from the index";
  return e;
}

#endif
