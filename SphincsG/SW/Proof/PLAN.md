# Plan: security proof of the software-assisted SPHINCS-G scheme

Started 2026-10-29. This is the single source of truth for the software-assisted proof. Every
sub-agent working on a file below must read this file first, then the named hardware-only (HW)
template, then the named software (SW) interface files, and must build its own module with the
scratchpad `lb.sh` before returning.

The HW development (`SphincsG/HW/`) is **frozen**: never edit it, only import and mirror it. The
SW model, scheme, argument notion, ITSR-GRCS game and instantiation already exist under
`SphincsG/SW/{Model,Scheme,ITSR}/` and are stable interfaces (do not change their signatures).

## 0. Shape of the theorem

For the software-assisted scheme `SphincsG.SW.scheme core arg` and an unforgeability adversary
`A` (the software) within a budget `q = (boot q_B, sig0 q_S, sig1 q_F, hmsg q_H, grind q_G,
thash q_T)`:

    Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^PRF_msg(B₁(A)) + C(q_S,2)/|𝒪|
                   + Adv^ITSR-GRCS(B₂(A)) + Adv^ForsHt(B₃(A))

with the ROM corollary replacing the ITSR-GRCS summand by the conjectured closed form
`F·LCov + C(q₂,2)/|𝒲| + q₂q_G/|𝒲|` (`F = q_H+1+Lq₂`). The decomposition is stated under the
random-oracle runtime (as in HW): B₁ must simulate the hashes itself, and the seed switch and
union bound both reason on the lazy cache, so an arbitrary runtime is out of reach.

## 1. The five hops (and the one new one)

Hardware-only has four hops (PRF, seed switch, union bound, ITSR ROM). Software-assisted adds the
**soundness hop** in front and splits recording to the *second* hardware move.

1. **Soundness hop** (NEW). Replace the real scheme (second move = `hwSign₁`, i.e. `arg.verify`
   then `locateAt` at the submitted counter) by the **hybrid** scheme (`hwSign₁Hybrid`, i.e.
   `arg.verify` then `locateFirst`, grinding from 0). The two differ only when `arg.verify`
   accepted a false statement, which is exactly a soundness break, charged to `Adv^sound(S(A))`.
   Everything after this hop uses the **hybrid** scheme.

   Design (option 2, chosen 2026-10-29): instrument the *real* handler with a **dead grind from
   0** whose result sets a bad flag `ctr ≠ firstHit` and is otherwise discarded. Because the
   grind's result is discarded, the real game's output distribution is unchanged
   (`evalDist_run'_dead_tail`/`_dead_head` of `HW/Proof/Infrastructure.lean` are the model; we
   need the analogue "a discarded `simulateQ`-run of a grind does not change the output
   distribution of the enclosing run"). With the dead grind in place, real-with-flag and hybrid
   run the *same* grind-from-0 and differ only on the flag, so they are identical-until-bad with
   the **same cache**; the bad event is simulated by `S(A)` which outputs
   `(⟨W,msg,pk,insts,ctr⟩, π)` of the first diverging second move.

2. **PRF hop**. Mirror `HW/Proof/{PrfHop,PrfIdeal}.lean`: `B₁` derives the seed `W` from its
   function oracle instead of `PRF_msg`; real world = FORGE of the hybrid keyed scheme, ideal
   world = forge marginal of the joint game `J`.

3. **Seed switch**. Mirror `HW/Proof/SeedSwitch.lean`: table world → fresh-seed world costs
   `C(q_S,2)/|𝒪|` (collision of the nonce `Opt`; `q_S` is the number of **first-move** queries,
   since the seed is drawn at `Sig₀`).

4. **Union bound**. Mirror `HW/Proof/UnionBound.lean`: in the fresh-seed joint game, forge ⇒
   ITSR-GRCS ∨ FORS-HT. Recording now happens at the **second** move; the invariant `Inv` ties
   the recorded transcript to the cache exactly as in HW.

5. **ITSR-GRCS ROM bound** (separate, later): the conjectured bound, via the first proof's
   potential (`HW/Proof/ITSR/Rom/`) with a pending-state potential. Out of scope for the
   decomposition; stated as the proposition `ItsrgrcsRomBound` (Statement/Security.lean) and
   taken as an explicit hypothesis by the corollary `forgeAdvantage_le_rom` (no `sorry`).

## 2. The arg survives as a pure gate

`arg` is carried through every reduction. `arg.verify` is a pure, oracle-free `Bool` function, so
it never costs a query and never appears in any query bound. In B₂, a `Sig₁` call invokes `Finish`
(which grinds and records) **iff** `arg.verify` accepts; a reject returns `⊥` and records nothing,
matching the hybrid. This is why the soundness hop is the only place `arg`'s soundness is used.

## 3. File tree and per-file spec

All under `SphincsG/SW/`. `(I)` = interface, written by the lead (shapes everything downstream).
`(P)` = proof file, delegated to a sub-agent against the named HW template.

```
Scheme/Argument.lean        (I, done) + Sanity: `recompute`, `pureLang`, soundAdvantage_recompute = 0, complete_recompute
Statements/Reductions.lean   (I, DONE: B₁) the hybrid scheme's oracle-seeded variant; B₁,B₂,B₃,S as programs; HW template: HW/Statements/Reductions.lean + HW/Statements/Reductions/Itsr.lean
Statements/Security.lean     (I, DONE) SecurityStatementSW as a Prop + the five-summand bound + reductions' query bounds; template: HW/Statements/Security.lean
Proof/Games.lean            (I, DONE) joint game J (hybrid scheme, seed from table, record at Sig₁, triple (forge,itsr,forsHt)); template: HW/Proof/Games.lean
Proof/Common.lean           (I)  small shared lemmas; template: HW/Proof/Common.lean
Proof/SoundnessHop.lean     (I/P, S done in Reductions/Soundness.lean) real ≤ hybrid + Adv^sound; the dead-grind identical-until-bad; NEW, no direct template (uses HW/Proof/ITSR/Union/Kernel.lean until-bad lemmas + dead-query lemmas)
Proof/PrfHop.lean           (P)  template: HW/Proof/PrfHop.lean
Proof/PrfIdeal.lean         (P)  template: HW/Proof/PrfIdeal.lean
Proof/SeedSwitch.lean       (P)  template: HW/Proof/SeedSwitch.lean
Proof/UnionBound.lean       (P)  template: HW/Proof/UnionBound.lean
Proof/Faithful/Itsr.lean    (P)  template: HW/Proof/Faithful/Itsr.lean (grindLoop ↔ grind; record at Sig₁)
Proof/Faithful/ForsHt.lean  (P)  template: HW/Proof/Faithful/ForsHt.lean
Proof/QueryBounds/Basic.lean       (P)  reuse HW/Proof/QueryBounds/Basic.lean generic lemmas; add SW predicates
Proof/QueryBounds/Reductions.lean  (P)  template: HW/Proof/QueryBounds/Reductions.lean (three oracles now)
Proof/Decomposition.lean    (I)  assemble hops 1–4; template: HW/Proof/Decomposition.lean
Proof/Main.lean             (I)  five-summand theorem + security : SecurityStatement; template: HW/Proof/Main.lean
```

## 4. Reductions design (pin; Statement/Reductions.lean follows this exactly)

All reductions are built from the **hybrid** scheme `schemeHyb core arg := { SW.scheme with hwSign₁ := hwSign₁Hybrid core arg }`.

* **Oracle-seeded hybrid scheme** `schemeOracleSeedSW arg`: `schemeHyb` with `hwSign₀` replaced by
  `hwSign₀With` whose seed comes from the PRF function oracle (`seedOracle` of HW reused verbatim).
* **B₁** `prfReductionSW arg adv`: run the SW `forgeExperiment` of `schemeOracleSeedSW arg`,
  simulate the hashes lazily (`prfSimImpl` reused), output the forge bit. HW analog: `prfReduction`.
* **Joint game handler** records, at `Sig₁`, into `Q` (predicted pair), `Qi` (ITSR transcript
  `(R,(pk.seed,pk.root,msg),digest)`), `ht`,`fs`. `Sig₀` only samples/derives `W` and sets the
  pending session; `Boot` resamples. The handler state `JStateSW` = `HwStateSW` (prep + pending) ×
  `Q × f × Qi × ht × fs`.
* **B₂** `itsrReductionSW arg adv` (ITSR-GRCS adversary, template HW `itsrReduction`):
  `main Prep₀` = gen keys; pre-sign `Prep₀` → initial prep (empty pending); simulate `hwSpec`:
  - `Boot` → `Reset` then pre-sign → new prep, clear pending;
  - `Sig₀(m)` → if pending, `⊥`; else `Start(m)` returns `W`, store pending `(m,W)`, return `W`;
  - `Sig₁(ctr,π)` → if no pending, `⊥`; else if `arg.verify ⟨W,m,pk,insts prep,ctr⟩ π` then
    `Finish()` → `none ⇒ ⊥` / `some (R,y,i,I') ⇒` `forsSign` the digest of `y`, `σ := ⟨R,σ_F,prep[i].htSig⟩`,
    refill slot `i` by `prepare I'`, clear pending, return `Msg₃`; else `⊥`.
  Output `(σ*.R,(pk.seed,pk.root,m*))`. `Finish` does the grind+record; `arg.verify` is a pure gate.
* **B₃** `forsHtReductionSW arg adv` (template HW `forsHtReduction`): no secret key;
  `Boot`→`fhBoot` (B `HtSign`); `Sig₀(m)`→ fresh `W` + store pending; `Sig₁(ctr,π)`→ if pending and
  `arg.verify` accepts, `grind` on the public oracles, on a hit `ForsSign` the digest, `σ_HT` from
  prep, refill via `HtSign`; output the FORS-HT part of `A`'s forgery (`fhBoot/fhSeed/fhPrepare`
  reused from HW).
* **S** `soundnessAdv arg adv` (`NIArg.SoundnessAdversary` for `grindLang`): runs the instrumented
  real FORGE; outputs `(⟨W,msg,pk,insts prep,ctr⟩, π)` of the first `Sig₁` where `arg.verify`
  accepted but `ctr` is not the first hit (the bad event of hop 1).

## 5. Query bookkeeping

`q_S` = `Sig₀` count (seeds, nonce collisions, `Start`/`Target`), `q_F` = `Sig₁` count (grinds,
`Finish`). B₁: `q_S` function queries. B₂: `q_B` resets, `q_S` starts, `q_F` finishes;
`H_msg`/`H^grind` forwarded one-to-one. B₃: `B·(q_B+1)+q_F` `HtSign`, `q_F` `ForsSign`, `q_T`
`thash` forwarded. S: no resource bound needed beyond "one run of A".

## 6. Delegation waves

* **Wave 0** (lead): Sanity example (done), Statement/Reductions.lean, Games.lean, Common.lean,
  Statement/Security.lean, SoundnessHop.lean. These define every shape downstream depends on.
* **Wave 1** (sub-agents, parallel, each against its HW template): PrfHop, PrfIdeal, SeedSwitch,
  Faithful/Itsr, Faithful/ForsHt, QueryBounds/{Basic,Reductions}.
* **Wave 2** (sub-agents): UnionBound (needs Games + Common invariant).
* **Wave 3** (lead): Decomposition, Main; stub `itsrgrcs_rom_bound` as a named `sorry`.

## 6b. Progress log (2026-10-29)

Wave 0 interfaces — ALL BUILDING GREEN:
* `Scheme/Argument.lean` + Sanity (`recompute`) — done.
* `Statements/Reductions.lean` — B₁ `prfReductionSW` (+ `schemeHyb`, `schemeOracleSeedSW`,
  `hwSpecSW`, `embedHwSW`, `prfWorldGameSW`).
* `Proof/Games.lean` — `JStateSW`, `jSeedSW`/`jSeedWSW`/`seedUpdSW` (+ 5 invariance simp lemmas),
  `jImplWithSW`, `jImplSW`/`jImplWSW`, `withBootSW`, `winBitsSW`, `jointExperimentSW`/`…WSW`.
  Records at the **second** move; `Sig₀` only samples seed + sets pending; miss keeps pending.
* `Statements/Reductions/Itsr.lean` — B₂ `itsrsReductionSW` (+ `itsrsTranslate`). `Sig₁` calls
  `Finish` directly after the `arg.verify` gate; on a miss `Finish` closes the game's session while
  B₂ keeps the session pending (as the hybrid), so a retry gets `⊥` from `Finish` with no hash
  query while the hybrid re-grinds the cached seed to the same miss. This is handled by the
  dead-marker joint game (`Faithful/DeadGame.lean`, `Faithful/Dead.lean`). Dead `Opt` in `Sig₀`.
* `Statements/Reductions/ForsHt.lean` — B₃ `forsHtReductionSW` (+ `fhsTranslate`), reusing HW
  `fhBoot`/`fhSeed`/`fhPrepare`; uses `withBootSW` for the initial boot.
* `Statements/Reductions/Soundness.lean` — S `soundnessAdvSW` (+ `sndImpl`): instrumented REAL second
  move with a dead `grindLang` setting the first-break flag; needs `[Nonempty Pf]`; real-pk
  fallback. This is the `arg` in `NIArg.SoundnessAdversary` for `grindLang`.
* `Statements/Security.lean` — `QueryBudgetSW` (6 fields), `WithinBudgetSW`,
  `SecurityStatementSW` (five-summand bound with `ITSRGRCS.advantage` kept as the assumption +
  the four reductions' query bounds).

Remaining Wave 0: `Proof/Common.lean` (small), `Proof/SoundnessHop.lean` (the identical-until-bad
proof; S itself is done). Then Waves 1–3 as below.

## 6c. Progress log (2026-11-02) — DECOMPOSITION COMPLETE

Everything below builds in the full `lake build`, warning-free, `sorry`-free, axioms
`propext`/`Classical.choice`/`Quot.sound` (checked for `security`, `forgeAdvantage_le_rom`,
`forgeAdvantage_le_sum`, `soundnessHop`). All modules are imported by the root `SphincsG.lean`.

* `Proof/Rom.lean` — generic lazy-ROM facts: `randomOracle_replay` (one cached query replays),
  `evalDist_randomOracle_dead`/`evalDist_run'_dead_prefix` (a discarded query/computation is
  invisible under the lazy random oracle; induction on the continuation with
  `evalDist_cacheQuery_uniform_run'`), `evalDist_simulateQ_run'_eq_of_step` (per-query
  distribution equality for every continuation lifts to simulations).
* `Proof/Replay.lean` — the SW grind replays on an extending cache (`grindStep_replay`,
  `grindFrom_replay`, `grind_replay`, `grindLang_replay`), the attempt at a hit's counter is
  cached (`grindFrom_hit_step`), and after `grindLang` accepts, `locateAt` and `locateFirst`
  return the same cached hit (`grindLang_true_locate`).
* `Proof/SoundnessHop.lean` — hop 1. `schemeWith locate` (real = `locateAt`, hybrid =
  `locateFirst`, both `rfl`); instrumented handler `instrImpl` (state `SndStateQ` = oracle state
  × first break); dead-grind removal `instrForge_eq` (via `instr_step` + the generic lemma);
  ROM-level normal forms `instr_sig1_rom`/`instr_sig1_rom_gate`; absorbing flag `KI_bad_mono`;
  identical-until-bad step `KI_step_untilBad` (uses `hwSign₁With_eq_of_true`); the Kernel lemma
  `probOutput_simulateQ_kernel_untilBad` with the identity kernel; `probOutput_true_bind_le_untilBad`;
  replay invariant `KInv` + `KI_preservesInv`; projection onto `sndImpl` (`instr_proj_step`);
  `flag_le_sound_inner`; outer integration `probOutput_true_bind_le_add`; **`soundnessHop`**.
* `Proof/PrfHop.lean`, `Proof/PrfIdeal.lean` (ports): `prfReal_eq_forgeAdvantageHyb`,
  `prfIdeal_eq_jointForge`.
* `Proof/SeedSwitch.lean` (port, `ss`-prefixed names): `seedSwitch` with `q.sig0`.
* `Proof/UnionBound.lean` (port, `ub`-prefixed names): `jointForge_le`.
* `Proof/Faithful/DeadGame.lean` — `jImplDSW`/`jointExperimentDSW` (dead-session marker: a miss
  sets it, a second move on a dead session is `⊥` without grinding, `Boot` clears it).
* `Proof/Faithful/Dead.lean` — `jointD_eq_jointW` (the marker is invisible): distribution-level
  kernel lemma `evalDist_simulateQ_run_eq_of_step_inv` with projection + invariant `DInv` ("on a
  dead session the pending seed's grind replays to a miss").
* `Proof/Faithful/Itsr.lean` (port, `fi`-prefixed): `itsrs_advantage_eq` against the dead-marker
  game, via VCVio's invariant-gated projection `map_run_simulateQ_eq_of_query_map_eq_inv'` with
  `fiInv` (dead ⇒ pending).
* `Proof/Decomposition.lean` — `forgeAdvantage_le_sum` (five summands).
* `Proof/Main.lean` — `security : SecurityStatementSW core arg`; `forgeAdvantage_le_rom` under the
  explicit hypothesis `ItsrgrcsRomBound core` (Statement/Security.lean: the conjectured closed
  form `itsrgrcsBound = F·LCov + C(q₂,2)/|𝒲| + q₂ q_G/|𝒲|`). No `sorry` stub was introduced.

**Open:** the ITSR-GRCS random-oracle bound itself (hop 5), i.e. a proof of `ItsrgrcsRomBound`.

## 7. Lean conventions (from HW LESSONS.md — obey)

`autoImplicit=false`; `omit [inst…] in` before a theorem to drop unused section instances; never add
`[DecidableEq core.W]`/`core.Opt` (comes from `GrindSeed`); a bare `none` in a state tuple needs a
type ascription (e.g. `(none : Session W X)`); build one module with scratchpad `lb.sh <Module>`;
read errors with the filtered output. Keep each file < ~900 lines, one concept each.

## 7. Hop 5: the ITSR-GRCS random-oracle bound (`ItsrgrcsRomBound`), started 2026-11-02

Goal: `theorem itsrgrcs_rom_bound : ItsrgrcsRomBound core` (the conjecture of
`Statement/Security.lean`, closed form `itsrgrcsBound` = `candCount · landingCover` +
`C(q₂,2)/|𝒲| + q₂ q_G/|𝒲|`), so that `forgeAdvantage_le_rom` becomes unconditional.

### 7.1 Why the hardware potential does not apply verbatim

In ITSR-GRCS the seed `W` is revealed at `Start`; the grind happens at `Finish`. Under the lazy
random oracle, grinding at `Finish` is a *replay* of whatever the adversary already queried, so
the game is equivalent to an **eager** game that grinds (hash-only) at `Start`, stores the first
hit, and only *commits* it (refill + record) at `Finish`; `Reset` discards it. The adversary thus
sees the hit's leaves before committing and may discard. With the hardware potential `Φ`
(`HW/Proof/ITSR/Rom/`) neither the "committed" nor the "uncommitted" view of an open session
works: committing reveals known leaves with probability 1 (not the landing weight `w`), and
discarding turns a recorded target back into a candidate (its own term reappears). The max of
the two views is not a supermartingale either (the leaf revelation is a martingale with no slack).

### 7.2 The ghost potential (manuscript, proof intuition of the conjecture)

"Account for an open session as if its first hit were already recorded, while still counting
that hit as a candidate." A discarded or pending hit is a **ghost**: its leaves count as revealed
for every *other* candidate on its instance forever (conservative), and it keeps its own
candidate term, computed with its own leaves excluded. Concretely, with `FState`/`Φ` pieces of
the hardware proof reused at *derived states*:

* real transcript `Q`, ghost list `G` (targets), all-view `Qall := Q ++ G`;
* main part: `candSumT`/`avgA` of the hardware proof at `sAll := ⟨Prep, Qall, cache, flag⟩`
  (candidates = entries not in `Qall`, so ghosts are not candidates and never appear in the
  landing subsets `S`; their leaves are in `revealed Qall`);
* ghost terms: for `t ∈ G`, `candT` at `s₋ₜ := ⟨Prep, Qall.erase t, cache, flag⟩` of `t`'s pair
  (a candidate there; its `σ` reads all other targets; `S` ranges over non-ghost candidates);
* a pending hit `(i, t)` of the open session is a ghost whose refill `I'` is not yet drawn: the
  potential of an open session with a hit is the **average over `I'`** of the potential at
  `Prep.set i I'` with `t` appended to `G` (so `Finish`, which samples `I'`, is a martingale step
  by definition; `Reset` is the hardware reset step applied to each `Prep.set i I'`);
* reserve (tightened to the conjecture's form): `bS (seeds + bG)/|𝒲| + C(bS, 2)/|𝒲|` with `bS`
  the remaining `Start` budget (`step_grind` arithmetic: `seeds' ≤ seeds + 1` paid by `bG`;
  `Start`: flag probability `seeds/|𝒲|`, then `seeds' ≤ seeds + 1` paid by the `C(bS,2)` drop).

Steps: hash/unif queries = hardware lemmas on `sAll` plus per-candidate lemmas for ghost terms
(`candT_cq_le`, `sum_candTx`, `candT_add_gCp` for a fresh `H_msg`; `candT_congr` otherwise);
`Reset` = `expect_Fterm_prepared` per term; `Start` = the hardware grinding loop bound with the
hit *not* committed in `Prep`/`Q` but averaged over `I'` (`hitVal`/`sum_hitVal` are exactly this
average) plus the new ghost's own term, paid by the hit attempt's unused `F`-unit
(`candT_cq_self_le`/`sum_instAx`); landings on a ghost are re-records
(`landing_rerecord_le`, ghost term drops to `0`). Final state: a winning output is either a
non-ghost candidate of `sAll` (hardware `one_le_Φ_of_wins`) or a ghost (its own term is `1`).
Initial potential = `Φ_init` of the hardware proof with the new reserve = `itsrgrcsBound`.

### 7.3 Files (all under `SW/Proof/ITSR/Rom/`; `(I)` lead, `(P)` delegated against the HW template)

```
Eager.lean      (I) eager game `eagerExperiment`; `evalDist (ITSRGRCS.experiment adv) = evalDist (eagerExperiment adv)`
                    via: lazy ≡ lazy + dead hash-only grind at Start (Rom.lean dead-prefix lemmas, per-step
                    distribution equality `evalDist_simulateQ_run'_eq_of_step`) ≡ eager (program equality with
                    projection + replay invariant, `evalDist_simulateQ_run_eq_of_step_inv` of Faithful/Dead.lean,
                    replay lemmas of Replay.lean for `grindFrom`)
Game.lean       (P) flagged ProbComp handler `KG` over `GState` (FState-like + ghosts + session), hash-only loop
                    `gLoop`, projection to the eager handler (`KF_proj` style), `advantage_eq`; template HW Rom/Game.lean
Potential.lean  (I) `sAll`, `sMinus`, `ghostSum`, `Core`, `Ψ` (flag/infinite/pending-average), reserve, `Ψ_mono`,
                    `one_le_Ψ_of_wins`, `Ψ_init`
Ghost.lean      (P) per-candidate step lemmas for ghost terms (fresh hmsg, other hash, hit, landing, reset)
Steps.lean      (P) unif / hash-other / grind / hmsg / reset / finish steps for `Ψ`; template HW Rom/Steps.lean + Fresh.lean
Start.lean      (P) `gLoop` bound and the `Start` step (known-seed flag from the reserve); template HW Rom/Loop.lean
Bound.lean      (I) `Ψ_init_expect ≤ itsrgrcsBound`, budgets (`Finish` costs 0), `itsrgrcs_rom_bound : ItsrgrcsRomBound core`
```
`Main.lean` then gets `forgeAdvantage_le_rom'` without the hypothesis.

## 7.4 Progress (2026-11-04) — hop 5 DONE: `itsrgrcs_rom_bound : ItsrgrcsRomBound core`

Built and green (full `lake build`, no `sorry`, axioms `propext`/`Classical.choice`/`Quot.sound`,
warning-free), all under `SW/Proof/ITSR/Rom/`; `Main.lean`'s `forgeAdvantage_le_rom` no longer
takes the hypothesis.

* **`Eager.lean`** — the eager game. `eagerExperiment` grinds (hash-only `SW.grind`) at `Start`
  and commits the stored hit at `Finish`. `experiment_eq_eager`: the ITSR-GRCS game and the eager
  game have the same output distribution under the ROM runtime (dead-grind invisibility, then a
  program projection with the replay invariant `EInv`).
* **`Game.lean`** / **`GameProj.lean`** — the flagged handler `KG` over `GState` (prepared list,
  real transcript, cache, known-seed flag, ghost list, open session with stored hit);
  `gLoop_run`, `KG_proj`, and `advantage_eq` (the supermartingale-ready form).
* **`Potential.lean`** — the ghost potential `pot`. `pot₀ b P Q G c` = HW `candSumT`/`avgA` at
  the all-view `mk P (Q ++ G) c` + the own terms of the **ghost pairs** (`ghostPairs Q G` =
  pairs of `G` not pairs of `Q`, each counted once; own term = HW `candT` at `Qminus`, the
  all-view minus every target of that pair) + the reserve `res` = `bS(seeds+bG)/|𝒲| +
  C(bS,2)/|𝒲|`. `pot₁` averages over the refill on a hit session; `pot` is `1` when flagged and
  `⊤` when the invariant `Good` (every target of `Q ++ G ++ stored hit` is cached with its
  digest) fails, so invariant-violating states need no step argument. Also: membership-only
  congruence of all pieces in the transcript (`candT_congr_mem`, …), `pot_mono`,
  `one_le_pot_of_wins` (a winning pair is a ghost pair with own term ≥ 1, or a candidate).
* **`Ghost.lean`** — per-candidate versions of the HW bounds at an arbitrary `FState`: Pascal
  step (`sum_pLeaf_candTx`, `sum_qInst_ghostB_le`), hit martingale (`sum_candT_gCh`), refill
  (`candT_set_le`, `sum_qInst_instA_set`, `sum_instAx_set_le`), landing (`candT_hl_le`,
  `instA_hl_le`, per-candidate increase `Dc`), `landing_main_ghost_le` (HW `landing_hit_le` with
  the recorded candidate's term kept: it becomes the ghost's term), `main_add_instA_le_innerB`
  (the HW slack pays a fresh hit's new ghost), `ghost_binomial`, `sum_landing_le`.
* **`Steps.lean`** — costs (`Finish` free), run shapes, `KG_flag`, `Good` preservation,
  `step_of_good` (reduces every step to unflagged good states), and the steps unif / hash-other /
  grind / hmsg / reset / finish via `pot₀_cacheQuery_other`, `pot₀_cacheQuery_grind_le`,
  `pot₀_hmsg_le`, `pot₀_reset_le`, `pot₀_finish_le` (committing only drops the ghost's own term).
* **`Hit.lean`** — inner potentials `potIn`/`Υ`/`DG`, and the potential after a stored hit:
  `pot₀_hit_le`/`sum_hitG_le` (fresh hit = HW `hitVal` + new ghost `instAx` + old ghosts `gCh`),
  `pot₀_landing_le` (by cases on whether the landing pair is already recorded).
* **`Start.lean`** — `gAfterR_le` (one attempt: fresh miss = HW `newCand_le` + ghost Pascal; fresh
  hit and landing via `Hit.lean`), `Υ_add_le` (binomial
  inequality incl. ghosts), `gLoop_bound`, `step_start` (known-seed prob. `seeds/|𝒲|` paid by the
  reserve, the loop's new known seed by the `C(bS,2)` drop; infinite-entries case via
  `gLoop_post_good`), `step_all`.
* **`Bound.lean`** — `pot_init`, `pot_init_expect ≤ itsrgrcsBound`, `extG_support_cache`,
  `extG_withinBudget` (budget `(qH+1, qG, q₁, q₂)`), **`itsrgrcs_rom_bound`**.

Design notes that mattered: ghost own terms must be summed over the *set* of ghost pairs not in
`Q` (a second ghost of the same pair, or a ghost of a real-target pair, adds nothing — otherwise a
landing on a ghost/real pair would add an unpaid term); the `Good` invariant with `⊤` avoids a
custom potential engine; `mk` is an `abbrev` so HW lemmas about `{s with …}` states rewrite at
derived states.

## 8. Layout change (2026-11-04)

The SW tree now mirrors `HW/`: `Model/`, `Scheme/`, `Statements/` (assumptions = the argument
system's soundness/completeness games `Assumptions/ArgSoundness.lean` and the ITSR-GRCS game,
reductions, `RomTerm`, `Security`; nothing in `Statements/` imports `Proof/`), `Proof/`
(the hops, `Faithful/`, `QueryBounds/`, `Decomposition`, `Main`, and `ITSR/Rom/` +
`ITSR/RomBound.lean` for hop 5). Old paths in the sections above: `ITSR/` → `Statements/Assumptions/`,
`Proof/Statement/` → `Statements/`, `Proof/Reductions/` → `Statements/Reductions/`,
`Proof/ItsrRom/` → `Proof/ITSR/Rom/` (`Bound.lean` → `Proof/ITSR/RomBound.lean`). Namespaces:
`Statements/` files live in `SphincsG.SW` (the ITSR-GRCS game in `SphincsG.ITSRGRCS`, its
instantiation in `SphincsG.SW.ITSR` to avoid clashing with the HW `HmsgQueryBound`), `Proof/` in
`SphincsG.SW.Proof`, hop 5 in `SphincsG.SW.Proof.ITSR`.
