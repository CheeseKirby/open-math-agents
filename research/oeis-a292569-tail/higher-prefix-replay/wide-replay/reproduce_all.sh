#!/usr/bin/env bash
set -euo pipefail
# Run in wide-replay/ in a clean checkout, from the public research branch.
g++ -std=c++20 -O3 A292569_cxx.cpp -lcrypto -o a292569_check
g++ -std=c++20 -O3 A292569_cxx_fast.cpp -lcrypto -o a292569_fast
node ../A292569_four_digits.cjs
node ../A292569_ten_distinct.cjs
node A292569_cover_checkpoint.cjs 5 0 3
./a292569_fast 5 4 9
node A292569_cover_checkpoint.cjs 6 0 0
./a292569_fast 6 1 5
mkdir -p late6
(cd late6; ../a292569_fast 6 6 9)
./a292569_fast 7 0 0
./a292569_fast 7 1 4
mkdir -p mid7 late7 last7
(cd mid7; ../a292569_fast 7 5 5)
(cd late7; ../a292569_fast 7 6 8)
(cd last7; ../a292569_fast 7 9 9)
./a292569_check 8 0 0
./a292569_fast 8 1 4
mkdir -p mid8 late8 last8
(cd mid8; ../a292569_fast 8 5 5)
(cd late8; ../a292569_fast 8 6 8)
(cd last8; ../a292569_fast 8 9 9)
node A292569_cover_checkpoint.cjs 9 0 5
mkdir -p late9
(cd late9; ../a292569_fast 9 6 9)
(cd ../../ten-digit-replay; node matchcert.cjs; node verifyclasses.cjs > verification-replayed.json)
python3 make_complete_manifest.py --replay-check
