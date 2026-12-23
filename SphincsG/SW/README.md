# Software-assisted SPHINCS-G (`SphincsG/SW/`)

Started 2026-10-29. Everything for the software-assisted variant lives under `SphincsG/SW/`
(namespace `SphincsG.SW`). The hardware-only development (`SphincsG/HW/{Model,Scheme,Statements,Proof}/`,
module names `SphincsG.HW.*`) is a finished result and is **not modified**; this tree only *imports*
its building blocks (`Prepared`, `HwState`, `boot`, `prepare`, `hgrind`, `seedPrf`, `verify`,
`keygen`, `forsSign`, the oracle specs and the ROM runtime).

There is **one** software-assisted scheme, `scheme core aSpec arg`. Its argument system `arg`
has a random oracle `aSpec` of its own, used only inside the argument system (`NIArg`).

**Main theorems** (`Statements/Security.lean`, stated in full there and proved in one line from
`Proof/Main.lean` and `Proof/ITSR/RomBound.lean`):

* `security`: for every *fixed* instantiation `f` of the
  scheme's hash functions (`T_ℓ`, `H_msg`, `H^grind`), with the argument's oracle a random oracle
  (`fixedArgRuntime core aSpec f`),

      Adv^forge(A) ≤ Adv^sound(S A) + Adv^PRF_msg(B₁ A) + C(q_S, 2)/|𝒪| + Adv^ITSR-GRCS(B₂ A)
                     + Adv^ForsHt(B₃ A)

  with the reductions' query bounds. The soundness term is ordinary soundness in the
  random-oracle model of the argument's oracle, for the language of first hits under `f`;
* `itsrgrcsRomBound`: the closed-form bound on ITSR-GRCS in the
  random-oracle model of the scheme's hash functions.

They are composed only heuristically (`forgeAdvantage_le_of_itsrgrcs_le`, hypothesis =
"ITSR-GRCS with the concrete hash is no easier than with a random one"). The module docstring of
`Proof/Main.lean` explains why Lean cannot combine them (the scheme's hash functions must be
fixed for the language of first hits to have a succinct argument) and how the query budgets are
to be read (evaluation counts). `Proof/Sanity.lean` checks that the soundness notion is
satisfiable.

## What to read

```
SW/                          (same layout as HW/: Model, Scheme, Statements, Proof)
  Model/Syntax.lean          WSSHS: 4-move signing protocol, honest interaction, correctness
  Model/Unforgeability.lean  FORGE game: oracles Boot / Sig₀ / Sig₁, pair freshness on predicted
                             pairs, QueryBound qB qS qF
  Scheme/Argument.lean       NIArg spec aSpec X Pf: prover over the ambient world and the
                             argument's oracle, verifier over the argument's oracle alone
  Scheme/Runtime.lean        `romRuntime core c` (lazy ROM from an initial cache), `HashFns`,
                             `fullCache`, `fixedRuntime core f`; `argRuntime core aSpec c` (scheme
                             hashes: lazy ROM from `c`; argument's oracle: lazy ROM from the empty
                             cache), `fixedArgRuntime core aSpec f`
  Scheme/SphincsGSW.lean     the scheme: grinding (`grindStep`, `grind`), `GrindStatement`,
                             `grindLang`, states (`HwStateSW` = prepared list + pending session,
                             `SwState`, `Session`), `Msg₃`; the algorithms in protocol order:
                             `hwBoot`, `swBoot`, `hwSign₀`, `swSign₀` (prover), `Hit`,
                             `locateAt` / `locateFirst`, `hwFinish` (second move after the gate),
                             `hwSign₁With locate` (verifier, then `hwFinish`), `hwSign₁`,
                             `hwSign₁Hybrid`, `swSign₁`; `scheme`, `hwSpecSW`
  Statements/Assumptions/ArgSoundness.lean   soundness / completeness of an NIArg (the language
                             is a program over the ambient world only)
  Statements/Assumptions/ItsrGrcs.lean       ITSR-GRCS game (namespace `SphincsG.ITSRGRCS`):
                             oracles Reset / Start / Finish, `Adversary`, `QueryBound`,
                             `experiment`, `advantage`
  Statements/Assumptions/ItsrGrcsHmsg.lean   the game on `hmsgProblem` + `HmsgQueryBound`,
                             `GrindQueryBound`; `itsrsOracleSpec`, `itsrsWorldSpec`
  Statements/Reductions.lean `ambientArgImpl`, `lazyVerify` (a reduction simulates the argument's
                             oracle by lazy sampling); B₁ `prfReductionSW` (+ `schemeOracleSeedSW`,
                             `prfWorldGameSW`, `prfArgImpl`, `withBootSW`)
  Statements/Reductions/{Itsr,ForsHt,Soundness}.lean   B₂ `itsrsReductionSW` (`itsrsTranslate`,
                             `itsrsFinish`), B₃ `forsHtReductionSW` (`fhsTranslate`, `fhsFinish`),
                             S `soundnessAdvSW` (`sndImpl`, `sndFinish`)
  Statements/ItsrgrcsBound.lean `itsrgrcsBound` (closed form)
  Statements/Terms.lean      `QueryBudgetSW`, `WithinBudgetSW`
  Statements/Security.lean   the headline theorems `security` (the decomposition at `fullCache f`,
                             ∀ f) and `itsrgrcsRomBound`
  Statements/Correctness.lean the headline theorem `correctness` (for fixed hash functions `f` and
                             an argument complete under `f`, the correctness experiment succeeds
                             with exactly the hardware-only scheme's probability)
  Proof/Main.lean            `decomposition` (from any initial cache `c`),
                             `forgeAdvantage_le_of_itsrgrcs_le`
  Proof/Sanity.lean          `recomputeGrind`: the soundness notion is satisfiable
  Proof/Correctness.lean     `correctnessExperiment_eq_abortFree`, `correct` (for every argument
                             system, under `argRuntime core aSpec c`), `interact_abort` (with a
                             complete argument an interaction aborts only if the grind fails, as
                             `SignAndUpdate` of the hardware-only scheme would)
  Proof/Correctness/Verifier.lean   the verifier accepts almost surely from any caches
                             (`proveVerify_accepts`), the grind's result is determined by its
                             cache (`grindFrom_agrees`)
  Proof/Correctness/Hardware.lean   with a complete argument system the abort probability equals
                             the hardware-only one, from any initial cache
                             (`abortProbability_eq_hw`, `correctnessExperiment_eq_hw`)
```

`Model/` and `Scheme/` never import `Proof/`; in `Statements/`, only the theorem files
`Security.lean` and `Correctness.lean` do. They
contain no other scheme, no other argument notion and no other statement.

## How the proof is organised (`Proof/`, see `Proof/PLAN.md` §12–§13)

```
  Proof/Internalize/         hop 0: the argument's oracle is moved into the forger
    Device.lean                `verdictArg` (a pure gate reading a verdict bit), `internalize A`
    Bridge.lean                `argRuntime` = `romRuntime` on the program carrying the table
    Simulation.lean            the forgery game of `scheme` with `A` is the forgery game of the
                               pure-gate scheme with `internalize A` (also for the game of `S`)
    Replay.lean, Soundness.lean  the soundness term transfers (a recorded accepting proof is
                               still accepted on the final table)
    Reductions.lean            B₁, B₂, B₃ of the statement are the pure-gate reductions applied
                               to `internalize A` (equalities of programs)
    QueryBounds.lean           query bounds of `internalize A` and of `S`
  Proof/Pure/                the decomposition for the pure-gate scheme, for an arbitrary pure
                             gate (the development of 2026-11-02/05, names suffixed `Pure`):
                             Argument, Scheme, ArgSoundness, Reductions*, Security, Games,
                             SoundnessHop, PrfHop, PrfIdeal, SeedSwitch, UnionBound, Faithful/,
                             QueryBounds/, Decomposition, Main (`decompositionPure`)
  Proof/ITSR/                the ITSR-GRCS random-oracle bound (`ITSR/Rom/`, `ITSR/RomBound.lean`)
  Proof/Rom.lean, Proof/GrindPure.lean   lazy-ROM facts; the grind as a pure function of `f`
```

The pure-gate scheme is an intermediate game of the proof, like the hybrid scheme or the joint
games: the second hardware move is gated by a pure predicate instead of the verifier, and the
world has no argument oracle. It is not part of any statement.

## Decisions encoded here (manuscript Section "Solution with Software-Assisted Grinding")

* Proof of first hit: the software sends `(ctr, π)`; the hardware verifies `π` and recomputes
  the hit with two hash evaluations. No "any hit" acceptance.
* Pair freshness with the pair predicted by the hardware at the *second* move. A started but
  unfinished session records nothing.
* One pending session inside the hardware state; `hwSign₀` returns `⊥` while a session is
  pending; a rejected `hwSign₁` returns `⊥` and leaves the session pending; a boot clears it.
* Protocol messages: `W`; `(ctr, π)`; `(R, σ_F, σ_HT^I, replacement entry)`. Boot message: the
  whole prepared list. The hardware keeps the full entries (so it can predict signatures).
* Seed derivation `W := PRF_msg(sk.prf, Opt, m)` with a fresh nonce, as in the hardware-only
  scheme (`seedPrf` reused; `hwSign₀With` takes the seed derivation as a parameter for the PRF
  hop).
* Query bounds `q_B`, `q_S`, `q_F` on the three oracles.
* The language of first hits is a *program* (`grindLang`) over the scheme's world, so what it
  means depends on the runtime that answers the scheme's hash queries.
* (2026-11-05) The decomposition is proved from an *arbitrary* initial cache of the scheme's hash
  oracles and *stated* for fixed instantiations `f` (the total cache of `f`): the language is
  then a fixed set of statements. A language defined by random scheme hashes has no sound and
  complete argument whose verifier does not query them, and a verifier that does needs about as
  many queries as the grind (in general: Barbara–Chiesa–Guan, TCC 2025). So the ROM bound on
  ITSR-GRCS is a separate theorem and the composition is a stated heuristic hypothesis.
* (2026-11-25) The argument system has its **own random oracle**: the prover queries the scheme's
  hash functions and the argument's oracle, the verifier only the argument's oracle, and the
  language cannot depend on the argument's oracle (all three by types; "queries" means oracle
  queries: under a fixed `f` a verifier could still evaluate `f` itself, which a succinct verifier
  does not). Soundness is soundness in the random-oracle model of the argument's oracle, with the
  scheme's hash functions fixed. Independence of the two oracles is a modelling assumption; a
  common reference string is not modelled.
* (2026-11-25) One scheme only. The earlier pure-verifier scheme and statement are no longer
  definitions of the development; the proof keeps a pure-gate scheme as an internal intermediate
  game (`Proof/Pure/`).
* The soundness hybrid keeps the verifier and changes how the hit is located: it signs the actual
  first hit found by local grinding, ignoring the submitted counter. It differs from the real
  hardware only on a soundness break, and it is what the ITSR-GRCS reduction simulates with
  `Finish` (which neither takes nor returns a counter).

## History

1. (2026-10-29) Model, scheme, ITSR-GRCS game and instantiation.
2. (2026-11-02) Decomposition for the pure-verifier scheme (soundness hop → PRF hop → nonce
   collision → union bound into ITSR-GRCS ∨ FORS-HT).
3. (2026-11-04) ROM bound on ITSR-GRCS (`itsrgrcs_rom_bound`).
4. (2026-11-05) Two runtimes: decomposition from an arbitrary initial cache, stated for fixed
   hash functions; heuristic composition; two adversarial reviews (`Proof/PLAN.md` §9–§11).
5. (2026-11-25) The argument system gets its own random oracle; single scheme, direct
   reductions, pure-gate development moved to `Proof/Pure/` (`Proof/PLAN.md` §12–§13); third
   adversarial review, no blocker (`Proof/PLAN.md` §14). Open: the
   correctness experiment (`Model/Syntax.lean` `signAll`) rolls back the pending session on a
   failed honest session (review §9 should-fix 2).
6. (2026-12-18) Toolchain v4.36.0 (for `lake check --paranoid`). Correctness
   (`Proof/Correctness.lean`): the correctness experiment succeeds exactly when no interaction
   aborts, for every argument system; with a complete argument system an interaction aborts only
   if the grind fails (support level).
7. (2026-12-21) `Statements/Correctness.lean` `correctness`: for fixed hash functions `f` and an
   argument system complete under `f` (`NIArg.Complete`, completeness error `0`), the correctness
   experiment succeeds with exactly the probability of the hardware-only scheme's on the same
   messages (`Proof/Correctness/Hardware.lean`, `correctnessExperiment_eq_hw`, proved from any
   initial cache: per message, the verifier accepts almost surely, the hardware's recomputation
   replays the software's grind from the grind's cache, and the prover's and the verifier's
   queries are a dead prefix for the rest of the experiment). The numeric hardware-only bound
   (`SphincsG.correctness`, random-oracle model) is read for `f` heuristically, as for security.
   A first version stated the equality in the random-oracle model, under completeness under
   `argRuntime core aSpec ∅`; an adversarial review (2026-12-21) pointed out that this is
   completeness under every instantiation of the hash functions, which no argument sound for a
   fixed instantiation satisfies (the verifier cannot query them), so that version was dropped.
   A positive completeness error is not covered.
