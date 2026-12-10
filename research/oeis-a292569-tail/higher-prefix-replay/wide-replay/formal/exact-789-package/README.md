# A292569 H2: complete Lean verification for exact digit set {7,8,9}

[Download the verified source package](A292569-exact-789-lean.zip). It includes
all 27 kernel-checked slice modules and the actual-H2 assembly, along with the
pinned dependencies, both generators, metrics, and reproduction instructions.

ZIP SHA-256: `34d7bcc96363f63af09a3b2409ab58959b8da3d1781f05a2fd512a9c90f488b3`.

The archive contains 44 files. [SHA256SUMS](SHA256SUMS) lists the individual
hashes of its other 43 entries; its own hash is
`b497ddaee3b0753a647f8e246fb9de4980d8d3af9032fdda3b2fa02105c92c2b`.
Unpack the ZIP and run `sha256sum -c SHA256SUMS` before reading the
included README and running `bash reproduce.sh` in the pinned environment.

The result covers 55,980 width-ten words / 503,820 original H2 conditions
for this exact support only. No complete H2 result or new upstream PR is claimed.
