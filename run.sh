#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
dest=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra direct.cpp -o "$dest/direct"
"$dest/direct" | tee "$dest/cpp.log"
python3 verify.py | tee "$dest/py.log"
sed 's/ largest graph .*//' "$dest/cpp.log" | diff -u "$dest/py.log" -
diff -u direct.txt "$dest/cpp.log"
echo "Both checks passed. Build and transcripts in $dest"
