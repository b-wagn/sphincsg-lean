# SPHINCS-G: Lean 4 formalization

> [!WARNING]
> **Not audited** This repository is part of a research project and has not been formally audited. Use at your own risk.

Machine-checked security statements for the hardware-only SPHINCS-G signing strategy (a
SPHINCS+/SLH-DSA signer with message-independent preprocessing and bounded grinding), built on
[VCVio](https://github.com/Verified-zkEVM/VCVio) and its SLH-DSA formalization.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.34.0`, VCVio pinned in `lakefile.toml`.

## Layout

* `SphincsG/Model/` — the target security notion:
  `Syntax.lean` (weakly stateful hardware signature schemes, correctness),
  `Unforgeability.lean` (the forgery game with boot and sign-and-update oracles).
* `SphincsG/Scheme/` — the construction:
  `Params.lean` (SLH-DSA parameters plus `B`, `L`),
  `SlhDsa.lean` (the SLH-DSA pieces used: key generation, `HTSign`, `FORSSign`, FORS-HT verification),
  `SphincsG.lean` (boot, grind, sign-and-update; verification is SLH-DSA's, unchanged).
* `SphincsG/Statements/` — the main theorem and what it assumes:
  `Assumptions/PrfMsg.lean` (`PRF_msg` is a PRF),
  `Assumptions/ForsHtCoverage.lean` (coverage unforgeability of FORS + hypertree, the part shared with SPHINCS+),
  `Security.lean` (Theorem A; currently `sorry`).
* `SphincsG/Proof/` — the proof, from most to least exposed:
  `ITSR/` (ITSR with grind and reset, the novel notion, its instantiation and random-oracle bounds),
  `Decomposition.lean` (forgery advantage ≤ PRF + seed collision + ITSR-GRC + core). See its README.
* `docs/PLAN.md` — proof approach and proposed structure.

This directory is self-contained; the manuscript and reference material live outside it.
