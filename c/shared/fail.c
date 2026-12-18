/* Hand-written, not generated: mathri-emit leaves this file alone.

   mathri_fail, declared in prelude.h: the report of a program that cannot decide its result (IR
   `fail`). It aborts rather than exits: no atexit handler runs after a failure inside the library,
   and a debugger or a core dump gets the caller's stack. */
#include "../prelude.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>

MATHRI_HIDDEN void mathri_fail(const char *fn, int n, ...) {
  va_list ap;
  va_start(ap, n);
  fprintf(stderr, "mathri: %s(", fn);
  for (int i = 0; i < n; i++) fprintf(stderr, i ? ", %a" : "%a", va_arg(ap, double));
  va_end(ap);
  fprintf(stderr, ") cannot be rounded correctly: an input harder to round than its proof allows.\n"
    "Please report it to mathri@mearie.org.\n");
  abort();
}
