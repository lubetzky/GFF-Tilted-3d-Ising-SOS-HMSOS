-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Tactic

/-!
# The estimate-only pure-local cancellation statement

The bundled statement `GMT17PureLocalCancellationInput`, whose first conjunct (`L → ∞` convergence of
the finite-torus local values) asserts an unpublished construction step, is split into

* a construction statement `GMT20Parameters.PureLocalConstruction` (finite-volume
 limits exist on one `t`-interval, `‖z_J‖ < 1/2`, the vacuum part of every integration is
 eventually nonzero), and
* the estimate-only statement `GMT17PureLocalBetaEstimateInput` below.

`cancellation_of_construction_and_estimate` recovers the bundled Prop from the two. None of these
Props is a hypothesis of the main theorems.

Project closure: Mathlib, `Reference/GMT20FiniteModelParameters`, `Reference/GMT17TwoBlockGrassmann`,
`Reference/GMT17PureLocalBeta` (all Mathlib-only).

## `GMT17PureLocalBetaEstimateInput`

```lean
def GMT17PureLocalBetaEstimateInput: Prop :=
 ∀ (P: GMT20Parameters) (c0 : ℝ), 0 < c0 →
 ∃ ε C: ℝ, 0 < ε ∧ 0 < C ∧ ∀ t: ℝ, |t| < ε →
 ∀ j: ℕ, ‖P.pureLocalBeta c0 t (j + 1)‖ ≤
 C * t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ): ℝ) / 2)
```

* Text: exactly.
* Object: `GMT20Parameters.pureLocalBeta c0 t J` is the relativistic beta function of the
 pure-local recursion on the constant quartic history `t` (only local quartic endpoints, initial
 normalization one, scalar history recomputed on the prescribed history), defined in
 `GMT17PureLocalBeta`.
* Sources: GMT17 = A. Giuliani, V. Mastropietro, F. L. Toninelli, *Height fluctuations in
 interacting dimers*, 2017, arXiv:1406.7710, Proposition 9, Eq. (6.76); GMT20 = the same authors,
 *Non-integrable dimers: universal fluctuations of tilted height profiles*, 2020,
 arXiv:1904.07526, Eq. (6.96) (`θ = 1/2`). Behind them: BM05 = G. Benfatto, V. Mastropietro,
 *Ward identities and chiral anomaly in the Luttinger liquid*, 2005, arXiv:cond-mat/0409049,
 Theorem 3.1 and Eq. (3.3); BM04 = G. Benfatto, V. Mastropietro, *Ward identities and vanishing
 of the beta function for d = 1 interacting Fermi systems*, J. Stat. Phys. 115 (2004),
 Theorem 3.1. Manuscript: eq. (5.17) [`eq:reference-constant-history`].
* Quantifiers and constants: `∀ P c0, 0 < c0 → ∃ ε C, ∀ t, |t| < ε → ∀ j`; `ε, C` depend only
 on `(P, c0)`. The premise `0 < c0` is necessary.
* Disclosures:
 1. The absorbed shell is `f̃_h = f_h (1+z_h)/(1+z_h χ̄_h)` as in GMT17 (6.45) and BM04
 (2.32)–(2.38); the literal GMT20 (6.39) prints `f_h`.
 2. The finite-volume readout (four modes `q = (±π/L, ±π/L)`, centered differences) corrects a
 typo in BM05 (2.9) (the spatial `k` factor is missing there).
 3. Scale dictionary `h = -1-J` (GMT20 labeling: Lean inserts `tF` already at the first
 integration, which is GMT20's type-`λ` endpoint at its upper scale `0` integrated at `-1`,
 GMT20 §6.3 items (1)–(2)). The input bounds `J ≥ 1`, i.e. GMT20's `h ≤ -2`:
 `2^{-J/2} = √2 · 2^{h/2}`, so the constant absorbs `√2`. The first shell `J = 0` is not
 covered; the consumer's first step is proved internally
 (`RG.normalizedPureReferenceBeta_zero_le_of_shellControl`).
 4. `θ = 1/2` is the value of GMT17 Proposition 9 and GMT20 (6.96); BM05 (3.3) has an
 unspecified exponent.
* The limits inside `pureLocalBeta` are `limUnder`; their existence is NOT part of the input. It
 is the internal obligation `PureLocalConstruction`, and
 `cancellation_of_construction_and_estimate` uses both.

## `GMT20Parameters.PureLocalConstruction` (internal OBLIGATION, not an input)

```lean
def PureLocalConstruction: Prop :=
 ∃ ε : ℝ, 0 < ε ∧ ∀ t: ℝ, |t| < ε → ∀ J: ℕ,
 LocalValuesConverge c0 (P.pureLocalPotential c0 t J) ∧
 ‖P.pureLocalScalarRatio c0 t J‖ < 1 / 2 ∧
 ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0
```

* The first three clauses. The fourth clause, the identification of the limits
 with the source's infinite-volume jets, is the per-step jet identity `hjets` of
 `GMT17ReferenceDictionary.normalizedBetaGMT17IdentificationOn_of_jet_transport`; it is stated
 there because it needs the project's recursion.
* `pureLocalStepArgument c0 t J L` is, verbatim, the argument of `logNormalized` in
 `pureLocalStep` (`pureLocalPotential_succ` is `rfl`): the Gaussian integration of the
 exponential of the step-`J` endpoint `tF + R V^{(J)}(φ/√(1+z_J))`. Its scalar part is the
 vacuum factor that `logNormalized` divides by.
* Proved here: the clauses at `J = 0` (`pureLocalConstruction_clauses_zero`); the clauses at
 `J ≤ 1` are `pureLocalConstruction_clauses_through_one` (`GMT17PureLocalTaylorVacuumOne.lean`).
 The general step is not formalized (GMT20 App. B method: uniform-in-`L` analyticity of the finite-volume expansion and
 finite-size comparison of the two centered differences, `o(L⁻¹)` at the sampled momenta for the
 quadratic part, image-propagator estimate (B.9)).
-/

@[expose] public section

open Filter Topology

namespace TiltedIsing.Impl.Reference

open TwoBlock

/-- Statement (estimate only; not a hypothesis of the main theorems) of GMT17 Proposition 9, (6.76), at
`θ = 1/2` (GMT20 (6.96)), for every parameter record and every infrared radius `c0 > 0`, on the
defined pure-local functional `pureLocalBeta`, for the shells `J = j + 1 ≥ 1`. See the statement. -/
def GMT17PureLocalBetaEstimateInput : Prop :=
  ∀ (P : GMT20Parameters) (c0 : ℝ), 0 < c0 →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε →
      ∀ j : ℕ, ‖P.pureLocalBeta c0 t (j + 1)‖ ≤
        C * t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The exact argument of `logNormalized` in `pureLocalStep` at step `j` on the history `t`:
`∫ P_{g^{(h)}}(dξ) exp(tF + R V^{(h)}(φ/√(1+z_h)))(φ + ξ)`, `h = -j`. -/
noncomputable def pureLocalStepArgument (t : ℝ) (j : ℕ) (L : ℝ) : Alg (irDim c0 L) :=
  let r := limitLocalValues c0 (P.pureLocalPotential c0 t j)
  let z := P.scalarRatio r
  let RV := P.pureLocalPotential c0 t j L - localQuadratic c0 L r.nu r.grad -
    r.quartic • localQuartic c0 L
  let Vhat := (t : ℂ) • localQuartic c0 L + rescaleEven ((1 + z)⁻¹) RV
  partialWick (P.shellCovariance c0 L j z) (expTrunc (substitute Vhat))

/-- The recursion is `logNormalized` of the step argument. -/
theorem pureLocalPotential_succ (t : ℝ) (j : ℕ) (L : ℝ) :
    P.pureLocalPotential c0 t (j + 1) L = logNormalized (P.pureLocalStepArgument c0 t j L) :=
  rfl

/-- The construction obligation, finite-volume clauses: on one interval
`|t| < ε` and at every step `J`, the finite-volume local values converge as `L → ∞`, the scalar
ratio is below `1/2`, and the vacuum factor of the next integration is eventually nonzero. An
internal OBLIGATION (to be proved), not an input. -/
def PureLocalConstruction : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → ∀ J : ℕ,
    LocalValuesConverge c0 (P.pureLocalPotential c0 t J) ∧
    ‖P.pureLocalScalarRatio c0 t J‖ < 1 / 2 ∧
    ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0

/-- The per-`(P, c0)` estimate of the pure-local cancellation input. -/
def PureLocalBetaEstimate : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε →
    ∀ j : ℕ, ‖P.pureLocalBeta c0 t (j + 1)‖ ≤ C * t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)

/-- Construction and estimate give the withdrawn bundled Prop (thresholds: the minimum). -/
theorem cancellation_of_construction_and_estimate
    (hC : P.PureLocalConstruction c0) (hE : P.PureLocalBetaEstimate c0) :
    P.GMT17PureLocalCancellation c0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hC
  obtain ⟨ε₂, C, hε₂, hC₀, h₂⟩ := hE
  refine ⟨min ε₁ ε₂, C, lt_min hε₁ hε₂, hC₀, fun t ht => ⟨fun J => ?_, ?_⟩⟩
  · exact (h₁ t (lt_of_lt_of_le ht (min_le_left _ _)) J).1
  · exact h₂ t (lt_of_lt_of_le ht (min_le_right _ _))

/-- The finite-volume local values of the zero potential vanish. -/
theorem finiteLocalValues_zero' (L : ℝ) : finiteLocalValues c0 L 0 = ⟨0, 0, 0⟩ := by
  classical
  have h2 : ∀ n w, twoPointKernel c0 L 0 n w = 0 := by
    intro n w; unfold twoPointKernel pairCoeff; split_ifs <;> simp
  have h4 : quarticKernel c0 L 0 = 0 := by
    unfold quarticKernel; split_ifs <;> simp
  simp only [finiteLocalValues, h2, h4]
  congr 1
  · funext w; simp
  · funext w; simp

/-- The construction clauses at `J = 0`: the initial potential is zero, its local values converge
(to zero) and the initial scalar ratio is zero. -/
theorem pureLocalConstruction_clauses_zero (t : ℝ) :
    LocalValuesConverge c0 (P.pureLocalPotential c0 t 0) ∧ P.pureLocalScalarRatio c0 t 0 = 0 := by
  have h0 : P.pureLocalPotential c0 t 0 = fun _ => 0 := rfl
  have hfin (L : ℝ) : finiteLocalValues c0 L (P.pureLocalPotential c0 t 0 L) = ⟨0, 0, 0⟩ := by
    rw [h0]; exact finiteLocalValues_zero' c0 L
  refine ⟨⟨fun w => ⟨0, ?_⟩, fun w => ⟨0, ?_⟩, fun w => ⟨0, ?_⟩, ⟨0, ?_⟩⟩, ?_⟩
  · simp only [hfin]; exact tendsto_const_nhds
  · simp only [hfin]; exact tendsto_const_nhds
  · simp only [hfin]; exact tendsto_const_nhds
  · simp only [hfin]; exact tendsto_const_nhds
  · unfold pureLocalScalarRatio limitLocalValues scalarRatio
    simp only [hfin]
    have : limUnder atTop (fun _ : ℝ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
    simp [this]

end GMT20Parameters

/-- The withdrawn bundled candidate follows from the construction obligation (for every
`P` and `c0 > 0`) and the estimate-only input. -/
theorem cancellationInput_of_construction_and_estimate
    (hC : ∀ (P : GMT20Parameters) (c0 : ℝ), 0 < c0 → P.PureLocalConstruction c0)
    (hE : GMT17PureLocalBetaEstimateInput) : GMT17PureLocalCancellationInput :=
  fun P c0 hc0 => P.cancellation_of_construction_and_estimate c0 (hC P c0 hc0) (hE P c0 hc0)

end TiltedIsing.Impl.Reference
