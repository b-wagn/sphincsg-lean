# Software-assisted SPHINCS-G (`SphincsG/SW/`)

Started 2026-10-29. Everything for the software-assisted variant lives under `SphincsG/SW/`
(namespace `SphincsG.SW`). The hardware-only development (`SphincsG/HW/{Model,Scheme,Statements,Proof}/`, moved there on
2026-10-29, module names `SphincsG.HW.*`) is a finished result and is **not modified**; this tree only *imports* its building
blocks (`Prepared`, `HwState`, `boot`, `prepare`, `hgrind`, `seedPrf`, `verify`, `keygen`,
`forsSign`, the oracle specs and the ROM runtime).

```
SW/
  Model/Syntax.lean          WSSHS: 4-move signing protocol, honest interaction, correctness
  Model/Unforgeability.lean  FORGE game: oracles Boot / Sig₀ / Sig₁, pair freshness on predicted
                             pairs, QueryBound qB qS qF
  Scheme/Argument.lean       NIArg: monadic `prove`, pure `verify`; `SoundnessAdversary`,
                             `soundExperiment`/`soundAdvantage` and `completenessFailure`/`Complete`,
                             all for a language given as a program `lang : X → m Bool` and a runtime
  Scheme/SphincsGSW.lean     the scheme: instance-list grinding (`grindStep`, `grind` with
                             counter), `GrindStatement`, `grindLang` (membership by grinding),
                             states (`HwStateSW` = prepared list + pending session, `SwState`,
                             `Session`), `Msg₃`, `Hit`, `locateAt` / `locateFirst`, algorithms,
                             `hwSign₁With locate arg` (`hwSign₁` = verifier + recompute at the
                             submitted counter; `hwSign₁Hybrid` = verifier + local grinding of the
                             first hit, the hybrid of the soundness hop), `scheme`
  ITSR/Sessions.lean         ITSR-GRCS game (namespace `SphincsG.ITSRGRCS`): reuses `ITSRGRC.Problem`,
                             `Prepared`, `Transcript`, `Hit`, `Wins`, `samplePrepared`, `grindLoop`;
                             oracles Reset / Start / Finish (`oracleSpec`, index `Unit ⊕ (X ⊕ Unit)`),
                             state `(Prep, Q, open)`, `Adversary`, `QueryBound q₁ q₂ q₃`,
                             `experiment`, `advantage`
  ITSR/Instantiation.lean    the game on `hmsgProblem` (shared with ITSR-GRC) + `HmsgQueryBound`,
                             `GrindQueryBound`
```

## Decisions encoded here (manuscript Section "Solution with Software-Assisted Grinding",
decided 2026-10-29)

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
* The language of first hits is a *program* (`grindLang`), so soundness and completeness of the
  argument are games parametrized by a runtime (standard model = fixed-function runtime, ROM =
  lazy random-oracle runtime). The verifier is pure (no hash queries to count); the prover is
  monadic since it must evaluate the hashes. The decomposition should be stated for an arbitrary
  runtime if the simulation lemmas allow it; only the final ROM corollary uses ROM soundness.
* The soundness hybrid keeps the verifier and changes how the hit is located: it signs the actual
  first hit found by local grinding, ignoring the submitted counter. It differs from the real
  hardware only on a soundness break, and it is what the ITSR-GRCS reduction simulates with
  `Finish` (which neither takes nor returns a counter).

## Planned next steps

1. (done 2026-10-29) ITSR-GRCS game and instantiation, `SW/ITSR/`.
2. Statement file: the security statement of the software-assisted scheme bundling the
   reductions (soundness adversary against `grindLang`, PRF_msg and FORS-HT reused from
   `HW/Statements/Assumptions/`, ITSR-GRCS adversary) and their query bounds.
3. (done 2026-11-02) Decomposition theorem for the software-assisted scheme (soundness hop →
   PRF hop → nonce collision → union bound into ITSR-GRCS ∨ FORS-HT): `Proof/Main.lean`,
   `security : SecurityStatementSW core arg`, and the random-oracle corollary
   `forgeAdvantage_le_rom` under the explicit hypothesis `ItsrgrcsRomBound`. See
   `Proof/PLAN.md` §6c for the file map (soundness hop, lazy-ROM dead-query and replay lemmas,
   dead-marker joint game).
4. ROM bound on ITSR-GRCS (the only open item, `ItsrgrcsRomBound`): conjectured `F·LCov + C(q₂,2)/|𝒲| + q₂ q_G/|𝒲|`,
   `F = q_H + 1 + L q₂`, via the first proof's potential (`HW/Proof/ITSR/Rom/`) with a pending-state
   potential; the hidden-key proof (`HW/Proof/ITSR/Union/`) does not apply since `W` is public.
