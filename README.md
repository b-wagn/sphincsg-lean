# SPHINCS-G: Lean 4 formalization

> [!WARNING]
> **Not audited** This repository is part of a research project and has not been formally audited. Use at your own risk.

Machine-checked security statements for SPHINCS-G, a SPHINCS+/SLH-DSA signer with
message-independent preprocessing and bounded grinding, in its hardware-only and its
software-assisted variant. Built on [VCVio](https://github.com/Verified-zkEVM/VCVio) and its
SLH-DSA formalization.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.36.0`, VCVio pinned in `lakefile.toml` (a revision on the same
toolchain). The development has no `sorry`; `lake env lean tools/Axioms.lean` prints the axioms
of the main theorems (`propext`, `Classical.choice`, `Quot.sound` only).

### Independent kernel check (optional)

Lake 4.36 can re-check the whole development, Mathlib and VCVio included, with independent
kernels:

```
lake check             # export and replay through Lean's own kernel
lake check --paranoid  # in addition: leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron
```

Both run inside a `bubblewrap` sandbox (`bwrap` must be installed); without it, pass
`--inadvisably-no-sandbox`, and Lake marks the run as not trustworthy. The paranoid run takes
well over an hour on a laptop, and `nanoda` alone needs more than 20 GB of memory. The checkers
do not know this project: they replay every declaration the final environment depends on, so a
failure in one of them can also come from Lean core or Mathlib.

`tools/check.sh` runs the four other checkers without `lake check`: it exports the development
once with `leanexport` and replays the export through `leanchecker-paranoid`, `lean4lean`,
`con-leche` and `con-ron`, one after the other (a few hours, no sandbox).

## Layout

Both variants have the same four layers. `Model/`, `Scheme/` and `Statements/` never import
`Proof/`.

* `SphincsG/HW/` — the hardware-only scheme.
  * `Model/`: weakly stateful hardware signature schemes (`Syntax.lean`, with correctness) and
    the forgery game with boot and sign-and-update oracles (`Unforgeability.lean`).
  * `Scheme/`: SLH-DSA parameters plus `B`, `L` (`Params.lean`), the grind-seed space
    (`Core.lean`), the SLH-DSA pieces used (`SlhDsa.lean`), and the construction: boot, grind,
    sign-and-update; verification is SLH-DSA's, unchanged (`SphincsG.lean`).
  * `Statements/`: the assumptions (`PRF_msg` is a PRF; coverage unforgeability of FORS and the
    hypertree, the part shared with SPHINCS+), the closed-form random-oracle bound on ITSR-GRC
    (`RomTerm.lean`), the main theorem as a proposition (`Security.lean`), and the correctness
    bound as a proposition (`Correctness.lean`).
  * `Proof/`: ITSR with grind and reset (`ITSR/`, the novel notion, its instantiation and its
    random-oracle bounds), the decomposition `forgery ≤ PRF + seed collision + ITSR-GRC + FORS-HT`
    (`Decomposition.lean`), the query bounds of the reductions, the main theorem
    (`Main.lean`, `security`), and correctness (`Correctness.lean`: the correctness experiment
    succeeds exactly when no grind fails; `Correctness/`: the union bound on the abort
    probability, `Main.lean`, `correctness`). See `Proof/README.md`.
* `SphincsG/SW/` — the software-assisted scheme, which imports the hardware-only building blocks
  and does not modify them. Its signing protocol has four moves and uses a non-interactive
  argument of first hits with a random oracle of its own. See `SW/README.md` for the layout and
  the main theorems (`Proof/Main.lean`: `security`, for fixed scheme hash functions, and
  `itsrgrcsRomBound`, the random-oracle bound on ITSR-GRCS; `Proof/Correctness.lean`: the
  correctness experiment succeeds exactly when no honest interaction aborts, and with a complete
  argument system an interaction aborts only if the grind fails).
* `tools/` — `Axioms.lean` (axiom audit) and build helpers.

This directory is self-contained; the manuscript and reference material live outside it.
