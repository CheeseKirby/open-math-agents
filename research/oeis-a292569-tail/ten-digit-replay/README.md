# Ten-digit pandigital input replay

This is an exhaustive computational check of the no-high-prefix case of OEIS A292569, not a Lean proof of that case or of the full conjecture. For each of 3,265,920 ten-digit pandigital inputs, it checks a ten-digit pandigital addend whose sum with the input contains all digits.

Reproduce with Node.js (no dependencies):

```sh
node matchcert.cjs
node verifyclasses.cjs
```

Alternatively, recover the committed certificate without searching:
```sh
node -e "const fs=require('fs'); fs.writeFileSync('maskclasses.u32le',Buffer.from(fs.readFileSync('maskclasses.u32le.base64.txt','utf8'),'base64'))"
node verifyclasses.cjs
```

The 123,576-byte certificate is sorted pairs of unsigned little-endian 32-bit integers. Each pair stores a carry-class key (incoming/outgoing flags indexed by input digit, appended most significant input digit) and a Lehmer rank for the permutation assigning each input digit an addend digit. The verifier enumerates all ten-digit pandigital inputs and rechecks the recovered sums directly, regardless of how the generator found the witnesses. SHA-256: `e98c13378fc86780ce06de3c21129f7747f9d5685e462e99d41185eb5498194c`. See the [formal carry reduction](https://github.com/lefttosolve2/open-math-agents/pull/245224) for the relationship to the higher-prefix branch.
