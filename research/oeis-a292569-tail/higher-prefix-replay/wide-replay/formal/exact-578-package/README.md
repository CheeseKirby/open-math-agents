# A292569 H2: complete Lean verification for exact digit set {5,7,8}

[Download the verified source package](A292569-exact-578-lean.zip). It includes
all 27 slice modules (26 generated plus the independently checked 777 pilot),
the official-H2 assembly, pinned public dependencies, both generators,
metrics and reproduction instructions.

ZIP SHA-256: `dd978f12a1616dae9615e9211c3c3c1d2a9e889960198dcf1991b628445849bc`.

The archive contains 45 files. [SHA256SUMS](SHA256SUMS) lists the individual
hashes of its other 44 entries; its own hash is
`fb75899908354c40e12aff11c2f48ad5c381fe38f05c35dea6e81f777b60d12f`.
Unpack and run `sha256sum -c SHA256SUMS`, then follow the pinned
Lean instructions in the included README.

This proves the H2 slot for the 55,980 width-ten words whose digit set is
exactly `{5,7,8}`, covering 1,007,640 admissible original pivot/tail cases.
The result uses only standard Lean axioms. It does not settle the remaining
digit supports or claim a full solution. No upstream PR is created.
