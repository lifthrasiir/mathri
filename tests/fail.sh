#!/bin/sh
# The printers on `fail` (tests/FailEmit.lean): the scalar and the 2-lane versions of a toy program
# must return on the inputs that do not fail, and report the public name with the failing
# arguments and abort on the others (SIGABRT, status 134 in sh; 3 from the Windows CRT).
set -e
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
lake env lean --run tests/FailEmit.lean "$d/fail.c"
cc -O2 -ffp-contract=off -I c -o "$d/fail" "$d/fail.c" c/shared/fail.c
check() {
  set +e
  "$d/fail" $1 >"$d/out" 2>"$d/err"
  code=$?
  set -e
  case $code in 134|3) aborted=1;; *) aborted=0;; esac
  if [ $aborted -ne 1 ] || ! grep -q "$2" "$d/err" || ! grep -q "$3" "$d/out"; then
    echo "fail.sh: $1: exit $code"; cat "$d/out" "$d/err"; exit 1
  fi
}
check "" "^mathri: mathri_toy_cr(0x1p+0, 0x1.8p+1) cannot be rounded" "^0x1.4p+2$"
check x2 "^mathri: mathri_toy_cr_x2(0x1p+0, 0x1p+2) cannot be rounded" "^0x1.4p+2 0x1.3p+0$"
grep -q "mathri@mearie.org" "$d/err"
echo "fail.sh: OK"
