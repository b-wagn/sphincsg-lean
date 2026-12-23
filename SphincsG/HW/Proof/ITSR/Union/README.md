# A second proof of the ITSR-GRC bound: the hidden-key game

> **Path note (2026-10-29).** The hardware-only development moved from `SphincsG/{Model,Scheme,Statements,Proof}/` to `SphincsG/HW/{Model,Scheme,Statements,Proof}/` (module names `SphincsG.HW.*`; Lean namespaces unchanged). Relative paths such as `Proof/ITSR/Union/` below are relative to `SphincsG/HW/`. The software-assisted variant lives in `SphincsG/SW/` (see its README).

This directory proves the random-oracle bound on ITSR-GRC used by the main theorem
(`itsrgrcBoundTight` in `SphincsG/HW/Statements/ItsrgrcBound.lean`, read as `romTerm` by the security
statement), in which the covering term is multiplied by
`(q_H + 1)(1 + L q₂ / (|Y| - (q_H + 1 + q₂)))` instead of by the number of candidates
`q_H + 1 + L q₂` of the first potential-method proof in `../Rom/` (`../RomBound.lean`), which is
kept as an independent result; its `Rom/` modules are reused here, `RomBound.lean` is not. The route is the potential method again, but on a
reformulated game in which the randomizers of failed grinding attempts stay hidden, so that a
failed attempt's digest can only become the forgery if the adversary guesses its randomizer.

Final theorem: `itsrgrc_rom_bound_tight` (`Bound.lean`), used by `SphincsG.Proof.Main.forgeAdvantage_le`.

## The chain

    Adv(A) = Pr[WinsB | KB]                                   Real.lean      advantage_eq_KB
           ≤ Pr[WinsB ∧ ¬bad | KS] + Pr[bad | KS]              Seedless.lean  winsB_le_seedless   (hop A)
           ≤ Pr[WinsH ∧ ¬bad | KH] + Pr[bad | KH]              Hop*.lean                          (hop B)
           ≤ E[ΦH(initH)]            + coins                  PotFinal.lean  winsH_le_ΦH_init, ΦH_init_expect
                                                              Coins.lean     bad_le_coins
           = itsrgrcBoundTight                                Bound.lean

* `KB` (`Real.lean`) is the real random-oracle handler of `../Rom/Game.lean` with bookkeeping
  (`Book`: the adversary's grind seeds, the targets' seeds, a target counter, a bad flag that is
  raised on a seed coincidence and never influences the simulation).
* **Hop A** (`Seedless.lean`): `KS` forgets the targets' seeds (their `H^grind` entries are
  stripped from the cache, `strip`); it is a deterministic kernel image of `KB` until the bad
  flag (`Kernel.lean`, `probEvent_le_kernel_untilBad'`).
* **Hop B** (`Hop*.lean`): the hidden-key game `KH` (`Game.lean`) replaces the cache entries of
  failed attempts by *hidden points* `HPt (M, y, key : Option Y)` whose keys are, per message, a
  uniform injection into the unused keys (`assignF`, `Injection.lean`). An uncached `H_msg`
  query exposes a hidden point with probability `1/(|Y| - c_M)` (`lookupH`); an attempt whose
  fresh randomizer is a hidden key is a hit on that point. The kernel `Res` (`HopRes.lean`)
  assigns the hidden keys and the target seeds; it commutes with every query (`Hop*.lean`).
* **The potential** (`Table*.lean`, `Pot*.lean`): the candidate terms of `../Rom/` on an abstract
  table (`Table.lean`: entries `Ent = (Y × M) ⊕ ℕ`, digests, recorded flags; `TableFresh`,
  `TableHit`, `TableWeighted` port the fresh-digest, hit and landing lemmas with per-entry
  weights `wsum`). A hidden point has weight `ew = b.hmsg · cY` with
  `cY = (|Y| - (visCnt + b.hmsg + b.target))⁻¹`, a visible entry weight `1`; the reserve for the
  future candidates is `resv = b.hmsg + L b.target · ew` (`Pot.lean`). The steps
  (`PotSteps.lean`: uniform, `T_ℓ`, `H^grind`, `Reset`, `H_msg`; `PotLoop.lean`: the grinding
  loop, with the attempt bound `attemptR_le`, the landing sum `sum_landing_le`, and
  `step_target`) show the potential is a supermartingale under the invariant `PInv`
  (`PotInv.lean`, preserved: `PotSupp.lean`). `PotFinal.lean` assembles `step_all`, the win
  lower bound, the closed-form initial potential and `winsH_le_ΦH_init`.
* **Coins** (`Coins.lean`): the bad probability of `KH` is at most
  `C(q₂,2)/|𝒲| + q_G q₂/(|𝒲| - q_G)` by a second (trivial) potential `Ψc` counting the pairs of
  seeds not yet both drawn.

## Status

All files compile sorry-free; build individually with
`lake build SphincsG.Proof.ITSR.Union.<File>` or via the root `SphincsG.lean`. `Static.lean`
(pre-sampled presences) is an unused leftover of an earlier plan.
