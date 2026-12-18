# Builds the mathri library, $(BUILD)/libmathri.a, from the C in this directory (not generated:
# mathri-emit leaves this file alone).
#
#   make -j                          # in c/, or `make -C c -j` from the root
#   make -j CFLAGS='-O2 -mfma'       # other compiler flags
#   make -j CC=clang BUILD=/tmp/mathri
#
# FMA is used when the target has it. The default CFLAGS add -march=native on x86, whose baseline
# (plain -O3) has no FMA and gets the FMA-free programs, several times slower; elsewhere (AArch64)
# FMA is always there. The flags the proofs rely on are added to any CFLAGS.

BUILD ?= build
X86 := $(shell $(CC) -dM -E -x c - </dev/null 2>/dev/null | grep -E '__(x86_64|i386)__')
CFLAGS ?= -O3 $(if $(X86),-march=native)
# -Wno-psabi: GCC's note on the calling convention of the wide vector types (internal.h);
# -fno-math-errno: __builtin_sqrt is then the instruction on every target, never a call of the
# library's sqrt (internal.h, mathri_sqrt)
MATHRI_CFLAGS := -std=c99 -ffp-contract=off -fno-math-errno -Wno-psabi

SRCS := impls.c $(wildcard impl/*.c shared/*.c table/*.c)
OBJS := $(SRCS:%.c=$(BUILD)/%.o)
HDRS := mathri.h internal.h tables.h $(wildcard inline/*.h)
LIB := $(BUILD)/libmathri.a

all: $(LIB)

$(LIB): $(OBJS)
	rm -f $@
	$(AR) rcs $@ $(OBJS)
	@echo "$@: MATHRI_FMA=$$($(CC) $(CFLAGS) $(MATHRI_CFLAGS) -dM -E internal.h | sed -n 's/^#define MATHRI_FMA //p')"

$(BUILD)/%.o: %.c $(HDRS)
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(MATHRI_CFLAGS) -c $< -o $@

clean:
	rm -rf $(BUILD)

.PHONY: all clean
