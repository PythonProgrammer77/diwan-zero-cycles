#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
dest=$(mktemp -d)
python3 - "$dest" <<'PY'
from pathlib import Path
import base64, bz2, hashlib, sys
expected={
    0: "da04d119184c2b7779da875c3efd6262e8df898bea6d776a9fe3bacb6f44b7d8",
    1: "e8daa3900f53ba7d24e26130265137621909dab063965b7131bc1668926214c9",
    5: "f059ed1b71c79e6b59be1ea0f446ae2064fedf5a7d40d09bae895307bdd036e2",
}
for j,h in expected.items():
    data=bz2.decompress(base64.b64decode(Path(f'paths{j}.bz2.b64').read_bytes()))
    if hashlib.sha256(data).hexdigest()!=h:raise ValueError(j)
    (Path(sys.argv[1])/f'cert{j}').write_bytes(data)
PY
echo "Certificates and build in $dest"
g++ -std=c++20 -O3 -Wall -Wextra audit.cpp -o "$dest/audit"
{
    "$dest/audit" 4 "$dest/cert0"
    "$dest/audit" 22 "$dest/cert1"
    "$dest/audit" 5 "$dest/cert5"
} | tee "$dest/output"
diff -u checks.txt "$dest/output"
