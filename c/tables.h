/* Hand-written, not generated: mathri-emit leaves this file alone. */
#ifndef MATHRI_TABLES_H
#define MATHRI_TABLES_H

#include <stdint.h>

/* The tables, and the functions several files call: external, so that each is compiled once, but
   hidden from a shared library. A table's file includes this header alone; every other file
   includes internal.h, which includes it. */
#if defined(__ELF__) || defined(__APPLE__)
#define MATHRI_HIDDEN __attribute__((visibility("hidden")))
#else
#define MATHRI_HIDDEN
#endif

#endif
