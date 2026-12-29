#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
echo "Temporary directory $tmp"
echo '9195a2c8fb92894aac35ccf4bacc6fb221e921a5ce60e5ee661bc8d7b0094e8d  paths7.tar.xz' | sha256sum -c -
for name in sevseed4 sevseed3 sevseed2 d3cert;do
  tar -xJOf paths7.tar.xz "$name" >"$tmp/$name"
done
g++ -std=c++20 -O3 -fopenmp checkseed.cpp -o "$tmp/check"
g++ -std=c++20 -O3 -fopenmp checkd3.cpp -o "$tmp/extra"
export OMP_NUM_THREADS
OMP_NUM_THREADS=${OMP_NUM_THREADS:-3}
for rank in 4 3 2;do
  "$tmp/check" "$rank" "$tmp/sevseed$rank" >>"$tmp/out"
done
cat "$tmp/sevseed3" "$tmp/d3cert" >"$tmp/combined"
"$tmp/extra" 3 "$tmp/combined" >>"$tmp/out"
cat "$tmp/out"
diff -u seven-counts.txt "$tmp/out"
