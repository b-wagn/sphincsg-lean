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
toolchain). The development has no `sorry`. The build also runs the two checks in `tools/`:
`Axioms.lean` (the headline theorems, and every declaration of every module under `SphincsG`, use
only `propext`, `Classical.choice`, `Quot.sound`) and `StatementsCheck.lean` (the headline theorems
have the statements written there); a `sorry`, a `native_decide` or a new axiom anywhere in the
development fails the build.

## What to read

To review the results, read the five files of each variant and the `ITSR/` directory: `Model.lean`
(the syntax and the security game), `Scheme.lean` (the construction), `Assumptions.lean` (the
security notions of the building blocks), `Reductions.lean` (the reductions named by the theorems,
the query budgets and the bound terms) and `Statement.lean` (the headline theorems, stated in full
and proved in one line from `Proof/`). `ITSR/` holds the hash-function notions the schemes reduce
to, with their random-oracle bounds.

* ITSR-GRC (`SphincsG/ITSR/ITSRGRC/`): `Definition.lean` (the game, generic in the hash
  program; imports only VCVio), `ClosedForm.lean` (`itsrgrcBoundTight`), `Bound.lean`
  (`ITSRGRC.romBound`: in the random-oracle model of `H_msg` and `H^grind`, every adversary within
  the budget has advantage at most `itsrgrcBoundTight`).
* ITSR-GRCS (`SphincsG/ITSR/ITSRGRCS/`): `Definition.lean` (the game with the `Start` oracle
  revealing the seed), `ClosedForm.lean` (`itsrgrcsBound`), `Bound.lean` (`ITSRGRCS.romBound`).
* Hardware-only (`SphincsG/HW/Statement.lean`): `security` (Theorem A: the forgery advantage is at
  most `Adv^PRF_msg(B₁) + C(q_S,2)/|𝒪| + Adv^ITSR-GRC(B₂) + Adv^ForsHt(B₃)`, with the reductions'
  query bounds), `securityRom` (the corollary with the ITSR-GRC term replaced by the random-oracle
  bound `romTerm`) and `correctness` (the correctness experiment succeeds except with probability
  `Adv^PRF_msg(B) + correctnessBound(ℓ)`).
* Software-assisted (`SphincsG/SW/Statement.lean`): `security` (the decomposition for fixed
  scheme hash functions with the argument's oracle a random oracle, ending in the ITSR-GRCS term
  of `B₂`) and `correctness` (for fixed scheme hash functions and a complete argument system, the
  correctness experiment succeeds with exactly the probability of the hardware-only scheme's).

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

```
SphincsG/
  Core/        what every part shares: parameters (`Params.lean`), the grind-seed space and FORS
               instances (`Primitives.lean`), the hash oracles, the query predicates and the
               random-oracle runtime (`Oracles.lean`), the hash-only grind over a list of
               instances (`Grind.lean`); `Proof/`: generic simulation and lazy-ROM lemmas
  ITSR/        the hash-function notions: `Instantiation.lean` (the games at the SLH-DSA hashes,
               `hmsgProblem`, and the hash-query budgets);
               `ITSRGRC/`, `ITSRGRCS/`: `Definition.lean`, `ClosedForm.lean`, `Bound.lean`, `Proof/`
  HW/          the hardware-only scheme: `Model.lean`, `Scheme.lean`, `Assumptions.lean`,
               `Reductions.lean`, `Statement.lean`, `Proof/`
  SW/          the software-assisted scheme, same five files and `Proof/`
tools/         the two checks the build runs (`Axioms.lean`, `StatementsCheck.lean`), `check.sh`
```

Import discipline: `Definition.lean` of each notion imports only VCVio (ITSR-GRCS also the
ITSR-GRC definition); `Bound.lean` imports the definition, the closed form and `Proof/`. In each
variant `Model.lean`, `Scheme.lean`, `Assumptions.lean` and `Reductions.lean` never import `Proof/`;
`Statement.lean` imports `Proof/Main.lean` and nothing in `Proof/` is a statement. `SW/` imports
the hardware-only building blocks and does not modify them. Lean namespaces follow the directories:
`SphincsG` for `Core/`, `SphincsG.ITSR` (with `ITSRGRC`, `ITSRGRCS` and their `Proof`) for `ITSR/`,
`SphincsG.HW` and `SphincsG.SW` for the two schemes.

* `SphincsG/HW/`
  * `Model.lean`: weakly stateful hardware signature schemes, with correctness, and the forgery
    game with boot and sign-and-update oracles.
  * `Scheme.lean`: the SLH-DSA pieces used and the construction: boot, grind, sign-and-update;
    verification is SLH-DSA's, unchanged.
  * `Assumptions.lean`: `PRF_msg` is a PRF; coverage unforgeability of FORS and the hypertree
    (the part shared with SPHINCS+).
  * `Reductions.lean`: the reductions B₁, B₂, B₃ and B₄, the query budget, the random-oracle term
    `romTerm` and the correctness bound.
  * `Statement.lean`: `security`, `securityRom`, `correctness`.
  * `Proof/`: the decomposition `forgery ≤ PRF + seed collision + ITSR-GRC + FORS-HT`
    (`Decomposition.lean`), the query bounds of the reductions, the proofs of the headline
    theorems (`Main.lean`), and correctness (`Correctness.lean`: the correctness experiment
    succeeds exactly when no grind fails; `Correctness/`: the union bound on the abort
    probability). See `Proof/README.md`.
* `SphincsG/SW/`: the software-assisted scheme. Its signing protocol has four moves and uses a
  non-interactive argument of first hits with a random oracle of its own. See `SW/README.md`.
* `SphincsG/ITSR/ITSRGRC/Proof/`: two proofs of the random-oracle bound on ITSR-GRC: `Union/`
  (the hidden-key proof of the tight bound stated in `Bound.lean`, see its README) and `Rom/` with
  `RomBound.lean` (the first proof, of the weaker closed form `itsrgrcBound`; kept as a library,
  its modules are reused by `Union/` and by the ITSR-GRCS proof).
* `SphincsG/ITSR/ITSRGRCS/Proof/`: the proof of the ITSR-GRCS bound (eager game, ghost
  potential; `Replay.lean` relates the game's grind to the hash-only grind).

This directory is self-contained; the manuscript and reference material live outside it.
