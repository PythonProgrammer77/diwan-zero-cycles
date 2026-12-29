#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
echo "Temporary directory $tmp"
echo 'f9a0a107d7ea4a5c5862d5f6afccd26dd1694da2e84cb77013a0b89243bec439  paths6.txt.xz' | sha256sum -c -
xz -dc paths6.txt.xz >"$tmp/records"
echo "7baa9cf049b12cb20e4fec5d3c677113e509660dcfa55fe2a2be5238125f8354  $tmp/records" | sha256sum -c -
g++ -std=c++20 -O3 -fopenmp check6.cpp -o "$tmp/check"
export OMP_NUM_THREADS
OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
"$tmp/check" 6 "$tmp/records" >"$tmp/result"
cat "$tmp/result"
diff -u six-counts.txt "$tmp/result"
