# `mathri_secf_*`: binary32 `sec`

`secf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_secf_cr` | [-π/2, π/2] | 56.5 / 9.0<br>(56.6 / 9.0) | 169 / 169<br>(169 / 170) | 170 / 170<br>(170 / 170) | 170 / 170<br>(170 / 170) |
| | All (log-uniform) | 52.5 / 23.1<br>(52.7 / 22.9) | 173 / 172<br>(173 / 172) | 172 / 172<br>(173 / 172) | 176 / 177<br>(176 / 177) |
| `mathri_secf_cr_x4` | [-π/2, π/2] | 77.2 / 8.2<br>(77.2 / 8.2) | 180 / 46.0<br>(180 / 45.9) | 179 / 45.8<br>(179 / 46.2) | 180 / 45.7<br>(181 / 46.0) |
| | All (log-uniform) | 145 / 21.0<br>(146 / 21.0) | 244 / 61.8<br>(244 / 61.9) | 244 / 61.9<br>(244 / 61.9) | 245 / 61.7<br>(246 / 61.9) |
| `mathri_secf_cr_x8` | [-π/2, π/2] | 108 / 7.8<br>(108 / 7.9) | 225 / 26.4<br>(225 / 26.5) | 226 / 26.5<br>(221 / 26.4) | 235 / 27.8<br>(234 / 28.0) |
| | All (log-uniform) | 192 / 17.8<br>(191 / 17.8) | 311 / 37.4<br>(310 / 37.2) | 311 / 37.5<br>(311 / 37.4) | 320 / 38.5<br>(320 / 38.5) |
| `mathri_secf_cr_x16` | [-π/2, π/2] | 152 / 8.0<br>(152 / 8.1) | 288 / 17.4<br>(288 / 17.4) | 287 / 17.6<br>(287 / 17.5) | 299 / 17.9<br>(297 / 18.0) |
| | All (log-uniform) | 303 / 17.4<br>(296 / 16.5) | 425 / 25.9<br>(426 / 25.9) | 425 / 26.0<br>(425 / 26.1) | 436 / 26.5<br>(435 / 26.5) |
