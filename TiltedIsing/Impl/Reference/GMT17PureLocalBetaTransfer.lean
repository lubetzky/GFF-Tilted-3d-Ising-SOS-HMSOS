-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
public import TiltedIsing.Impl.Reference.GMT17PureLocalBetaEstimate
public import TiltedIsing.Impl.RG.CriticalFlowReferenceFirstStep
import Mathlib.Tactic

/-!
# Transfer of input (a) to the project's normalized reference beta

This is the conditional bridge from the input
`GMT17PureLocalCancellation` (GMT17 Proposition 9 at `θ = 1/2`, on the defined functional
`GMT20Parameters.pureLocalBeta`) to the bound `eq:reference-constant-history`
(eq. (5.17) [`eq:reference-constant-history`]) on the project's concrete functional
`TiltedIsing.Impl.RG.normalizedPureReferenceBeta`.

## Statement

```lean
theorem normalizedBeta_bound_of_gmt17Cancellation (D: AdaptedInfraredCutoffData)
 (P: GMT20Parameters) (c0 ρ : ℝ) (hρ : 0 < ρ)
 (hId: NormalizedBetaGMT17Identification D P c0 ρ)
 (hA: P.GMT17PureLocalCancellation c0):
 ∃ ε C: ℝ, 0 < ε ∧ 0 < C ∧ ∀ t: ℝ, |t| < ε → ∀ j: ℕ,
 |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j: ℝ) / 2)
```

* Source: eq. (5.17) [`eq:reference-constant-history`] (`|B̂_j^R(t,…,t)| ≤ C|t|² 2^{-θj}`, `θ = 1/2`, small real `t`);
 Lemma 5.23 [`lem:reference-localization-comparison`] (§5.7.1 [`sec:sharp-source-flow`]: "Use the same scalar cutoff profile and potential width in these
 coordinates. The change intertwines each Gaussian integration and the Taylor projections at zero.").

* Premises: `hA` is the input (a); `hId` is the INTERNAL identification of the
 project's recursion with the defined GMT17 functional, with the fixed coupling unit `ρ`. `hId` is NOT proved: it is the open internal obligation (change of variables
 `p = Aq`, Taylor-jet and scalar-recursion identities, reality, the lattice sampling identity
 `lem:all-order-reference-sampling`, and the half-cutoff shift). This is a conditional helper;
 it is not a source result.
* Constants: `ε = ε_a/ρ`, `C = ρ C_a`; uniform in `t` and `j`.
* `normalizedBeta_bound_of_gmt17CancellationInput` takes the stated form
 `GMT17PureLocalCancellationInput` and the premise `0 < c0`.

## Corrected identification 

```lean
def NormalizedBetaGMT17IdentificationOn (D: AdaptedInfraredCutoffData) (P: GMT20Parameters)
 (c0 ρ ε₀ : ℝ): Prop :=
 ∀ t: ℝ, |t| < ε₀ → ∀ j: ℕ,
 normalizedPureReferenceBeta D (fun _ => t) j = ρ⁻¹ * (P.pureLocalBeta c0 (ρ * t) j).re

theorem normalizedBeta_bound_of_gmt17Cancellation_of_identificationOn
 (D) (P) (c0 ρ ε₀ : ℝ) (hρ : 0 < ρ) (hε₀ : 0 < ε₀)
 (hId: NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀)
 (hA: P.GMT17PureLocalCancellation c0)
 (h0 : ∃ C₀, ∀ t, |t| < ε₀ → |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2):
 ∃ ε C, 0 < ε ∧ 0 < C ∧ ∀ t, |t| < ε → ∀ j: ℕ,
 |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * 2 ^ (-(j: ℝ) / 2)
```

* Scale dictionary (corrected): both functionals integrate `j + 1` shells. The project's shells
 `0, …, j` (shell `0` the matching shell, unabsorbed) are, after `p = A q` and `c0 = 2 d_*`,
 GMT's steps `0, …, j` (step `0` with `z = 0`): `criticalCanonicalShell_eq_gmt20AbsorbedShell`
 in `GMT17ReferenceDictionary`. Hence index `j` on both sides, in contrast to the `j + 1` form
 `NormalizedBetaGMT17Identification` (see its docstring).
* Range: `|t| < ε₀` only. For large `t` both sides are junk values, so the all-`t` form cannot
 be proved; the consumer uses only small `t`.
* Premise `h0`: input (a) bounds GMT steps `J ≥ 1` only (GMT17 (6.76) for `h < 0`), so the
 project's first step `j = 0` needs its own bound `|B̂_0(t)| ≤ C₀ t²` (one integration; an
 internal obligation, or an extension of input (a) to `J = 0`).
* `hId` is not proved. `GMT17ReferenceDictionary` reduces it, by an induction over the
 integrations carried out in Lean, to the per-step scalar and quartic jet identities
 (`normalizedPureReferenceBeta_eq_pureLocalBeta_of_jet_transport`). The paper does not use
 `pureLocalBeta`, an auxiliary recursion started from the zero potential with local quartic
 endpoints only: Lemma 5.23 [`lem:reference-localization-comparison`] bounds by `C|t|² 2^{-j/2}` the difference
 between `B̂_j^R(t,…,t)` and `Δ/4` times the full massless quartic increment of GMT17
 (6.49)–(6.53) at the constant history `4t/Δ`, with the full scalar ratios recomputed and the bare
 plaquette parameter fixed by GMT17 (6.50).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- An off-by-one variant of `NormalizedBetaGMT17IdentificationOn`. Two defects: (1) it compares the project's step `j` (`j + 1` integrations,
shells `0, …, j` of `criticalCanonicalReferencePairing`) with `pureLocalBeta (j + 1)` (`j + 2`
integrations, GMT steps `0, …, j + 1`), so the GMT side carries the nonlocal remainder of one
extra integration that the project's recursion, started from a zero irrelevant part, never has;
the index-aligned dictionary (as in the bridge
`normalizedPureReferenceBeta_eq_gmt20Beta_of_jet_transport`) is `j ↦ j` with `c0 = 2 d_*`
(`GMT17ReferenceDictionary.criticalCanonicalShell_eq_gmt20AbsorbedShell`); (2) it quantifies
over all real `t`, where both sides are junk values (`limUnder` of possibly divergent sequences,
`tsum` of possibly non-summable series), so it cannot be proved. Not an input. -/
def NormalizedBetaGMT17Identification (D : AdaptedInfraredCutoffData) (P : GMT20Parameters)
    (c0 ρ : ℝ) : Prop :=
  ∀ (t : ℝ) (j : ℕ),
    normalizedPureReferenceBeta D (fun _ => t) j = ρ⁻¹ * (P.pureLocalBeta c0 (ρ * t) (j + 1)).re

/-- The internal identification, CORRECTED form: the project's normalized
reference beta at step `j` on the constant history `t` is the GMT17 relativistic beta function
`pureLocalBeta (ρ t) j` of the defined reference model (same number `j + 1` of integrations),
in coupling units `ρ`, for every `|t| < ε₀`. An obligation, not an input. -/
def NormalizedBetaGMT17IdentificationOn (D : AdaptedInfraredCutoffData) (P : GMT20Parameters)
    (c0 ρ ε₀ : ℝ) : Prop :=
  ∀ t : ℝ, |t| < ε₀ → ∀ j : ℕ,
    normalizedPureReferenceBeta D (fun _ => t) j = ρ⁻¹ * (P.pureLocalBeta c0 (ρ * t) j).re

/-- Conditional transfer of input (a) to `eq:reference-constant-history` through the corrected
identification. Input (a) covers the GMT steps `J ≥ 1`; the first step `j = 0` is the named
premise `h0` (`|B̂_0(t)| ≤ C₀ t²`, one integration). A conditional helper, not a source result. -/
theorem normalizedBeta_bound_of_gmt17Cancellation_of_identificationOn
    (D : AdaptedInfraredCutoffData) (P : GMT20Parameters) (c0 ρ ε₀ : ℝ) (hρ : 0 < ρ)
    (hε₀ : 0 < ε₀) (hId : NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀)
    (hA : P.GMT17PureLocalCancellation c0)
    (h0 : ∃ C₀ : ℝ, ∀ t : ℝ, |t| < ε₀ →
      |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨εa, Ca, hεa, hCa, h⟩ := hA
  obtain ⟨C₀, hC₀⟩ := h0
  refine ⟨min ε₀ (εa / ρ), max (max C₀ 1) (Ca * ρ), lt_min hε₀ (div_pos hεa hρ),
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)), fun t ht j => ?_⟩
  have ht₀ : |t| < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
  have hρt : |ρ * t| < εa := by
    have ht' : |t| < εa / ρ := lt_of_lt_of_le ht (min_le_right _ _)
    rw [abs_mul, abs_of_pos hρ]
    rwa [lt_div_iff₀ hρ, mul_comm] at ht'
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  cases j with
  | zero =>
    have hpow : (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) = 1 := by simp
    rw [hpow, mul_one]
    exact (hC₀ t ht₀).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) ht2)
  | succ j =>
    have hb := (h (ρ * t) hρt).2 j
    rw [hId t ht₀ (j + 1), abs_mul, abs_inv, abs_of_pos hρ]
    have hre : |(P.pureLocalBeta c0 (ρ * t) (j + 1)).re| ≤
        ‖P.pureLocalBeta c0 (ρ * t) (j + 1)‖ := Complex.abs_re_le_norm _
    have hpos : 0 ≤ t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2) := by positivity
    calc ρ⁻¹ * |(P.pureLocalBeta c0 (ρ * t) (j + 1)).re|
        ≤ ρ⁻¹ * (Ca * (ρ * t) ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hre.trans hb) (inv_nonneg.mpr hρ.le)
      _ = (Ca * ρ) * (t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) := by
          field_simp
      _ ≤ max (max C₀ 1) (Ca * ρ) * (t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
      _ = _ := by ring

/-- The same transfer from the stated form of input (a), at an infrared radius `c0 > 0`. -/
theorem normalizedBeta_bound_of_gmt17CancellationInput_of_identificationOn
    (D : AdaptedInfraredCutoffData) (P : GMT20Parameters) (c0 ρ ε₀ : ℝ) (hc0 : 0 < c0)
    (hρ : 0 < ρ) (hε₀ : 0 < ε₀) (hId : NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀)
    (hA : GMT17PureLocalCancellationInput)
    (h0 : ∃ C₀ : ℝ, ∀ t : ℝ, |t| < ε₀ →
      |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) :=
  normalizedBeta_bound_of_gmt17Cancellation_of_identificationOn D P c0 ρ ε₀ hρ hε₀ hId
    (hA P c0 hc0) h0

/-- Conditional transfer of input (a) to `eq:reference-constant-history` (via
the off-by-one identification `NormalizedBetaGMT17Identification`). -/
theorem normalizedBeta_bound_of_gmt17Cancellation (D : AdaptedInfraredCutoffData)
    (P : GMT20Parameters) (c0 ρ : ℝ) (hρ : 0 < ρ)
    (hId : NormalizedBetaGMT17Identification D P c0 ρ)
    (hA : P.GMT17PureLocalCancellation c0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨ε, C, hε, hC, h⟩ := hA
  refine ⟨ε / ρ, C * ρ, div_pos hε hρ, mul_pos hC hρ, fun t ht j => ?_⟩
  have hρt : |ρ * t| < ε := by
    rw [abs_mul, abs_of_pos hρ]
    rwa [lt_div_iff₀ hρ, mul_comm] at ht
  have hb := (h (ρ * t) hρt).2 j
  rw [hId t j, abs_mul, abs_inv, abs_of_pos hρ]
  have hre : |(P.pureLocalBeta c0 (ρ * t) (j + 1)).re| ≤ ‖P.pureLocalBeta c0 (ρ * t) (j + 1)‖ :=
    Complex.abs_re_le_norm _
  have hpow : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hpos : 0 ≤ C * (ρ * t) ^ 2 := by positivity
  calc ρ⁻¹ * |(P.pureLocalBeta c0 (ρ * t) (j + 1)).re|
      ≤ ρ⁻¹ * (C * (ρ * t) ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hre.trans hb) (inv_nonneg.mpr hρ.le)
    _ ≤ ρ⁻¹ * (C * (ρ * t) ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hpos) (inv_nonneg.mpr hρ.le)
    _ = C * ρ * t ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
        field_simp

/-- The same conditional transfer from the stated form of input (a), at an infrared radius
`c0 > 0`. A conditional helper (premises `hId`, `hA`), not a source result. -/
theorem normalizedBeta_bound_of_gmt17CancellationInput (D : AdaptedInfraredCutoffData)
    (P : GMT20Parameters) (c0 ρ : ℝ) (hc0 : 0 < c0) (hρ : 0 < ρ)
    (hId : NormalizedBetaGMT17Identification D P c0 ρ)
    (hA : GMT17PureLocalCancellationInput) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) :=
  normalizedBeta_bound_of_gmt17Cancellation D P c0 ρ hρ hId (hA P c0 hc0)

/-! ### Transfers from the estimate-only input -/

/-- Conditional transfer of the per-`(P, c0)` estimate of the pure-local cancellation input to
`eq:reference-constant-history`, through the corrected identification and the first-step bound.
A conditional helper (premises `hId`, `hE`, `h0`), not a source result. -/
theorem normalizedBeta_bound_of_gmt17BetaEstimate_of_identificationOn
    (D : AdaptedInfraredCutoffData) (P : GMT20Parameters) (c0 ρ ε₀ : ℝ) (hρ : 0 < ρ)
    (hε₀ : 0 < ε₀) (hId : NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀)
    (hE : P.PureLocalBetaEstimate c0)
    (h0 : ∃ C₀ : ℝ, ∀ t : ℝ, |t| < ε₀ →
      |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨εa, Ca, hεa, hCa, h⟩ := hE
  obtain ⟨C₀, hC₀⟩ := h0
  refine ⟨min ε₀ (εa / ρ), max (max C₀ 1) (Ca * ρ), lt_min hε₀ (div_pos hεa hρ),
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)), fun t ht j => ?_⟩
  have ht₀ : |t| < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
  have hρt : |ρ * t| < εa := by
    have ht' : |t| < εa / ρ := lt_of_lt_of_le ht (min_le_right _ _)
    rw [abs_mul, abs_of_pos hρ]
    rwa [lt_div_iff₀ hρ, mul_comm] at ht'
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  cases j with
  | zero =>
    have hpow : (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) = 1 := by simp
    rw [hpow, mul_one]
    exact (hC₀ t ht₀).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) ht2)
  | succ j =>
    have hb := h (ρ * t) hρt j
    rw [hId t ht₀ (j + 1), abs_mul, abs_inv, abs_of_pos hρ]
    have hre : |(P.pureLocalBeta c0 (ρ * t) (j + 1)).re| ≤
        ‖P.pureLocalBeta c0 (ρ * t) (j + 1)‖ := Complex.abs_re_le_norm _
    have hpos : 0 ≤ t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2) := by positivity
    calc ρ⁻¹ * |(P.pureLocalBeta c0 (ρ * t) (j + 1)).re|
        ≤ ρ⁻¹ * (Ca * (ρ * t) ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hre.trans hb) (inv_nonneg.mpr hρ.le)
      _ = (Ca * ρ) * (t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) := by
          field_simp
      _ ≤ max (max C₀ 1) (Ca * ρ) * (t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
      _ = _ := by ring

/-- The identification on a smaller interval follows from the one on a larger interval. -/
theorem NormalizedBetaGMT17IdentificationOn.mono {D : AdaptedInfraredCutoffData}
    {P : GMT20Parameters} {c0 ρ ε₀ ε₁ : ℝ} (h : NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀)
    (hle : ε₁ ≤ ε₀) : NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₁ :=
  fun t ht => h t (lt_of_lt_of_le ht hle)

/-- `eq:reference-constant-history` (eq. (5.17) [`eq:reference-constant-history`]) from the estimate-only input,
the corrected identification (`hId`, open), and the primitive shell control of the
step-zero matching shell (`hS`, which discharges the first step through
`RG.normalizedPureReferenceBeta_zero_le_of_shellControl`). A conditional helper, not a source
result: `hId` and `hS` are internal obligations, `hE` is the candidate external input. -/
theorem normalizedBeta_bound_of_gmt17BetaEstimateInput_of_shellControl
    (D : AdaptedInfraredCutoffData) (P : GMT20Parameters) (c0 ρ ε₀ κ c₁ cΓ : ℝ) (hc0 : 0 < c0)
    (hρ : 0 < ρ) (hε₀ : 0 < ε₀) (hκ : 0 < κ)
    (hId : NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀)
    (hE : GMT17PureLocalBetaEstimateInput)
    (hS : Nonempty (JetKernelTreeShellControl
      (criticalCanonicalReferencePairing D (fun _ => 0) 0) κ (infraredScale D.shell 0) c₁ cΓ)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨ε₁, hε₁, C₀, -, h0⟩ := normalizedPureReferenceBeta_zero_le_of_shellControl D κ c₁ cΓ hκ hS
  exact normalizedBeta_bound_of_gmt17BetaEstimate_of_identificationOn D P c0 ρ (min ε₀ ε₁) hρ
    (lt_min hε₀ hε₁) (hId.mono (min_le_left _ _)) (hE P c0 hc0)
    ⟨C₀, fun t ht => h0 t (lt_of_lt_of_le ht (min_le_right _ _))⟩

end TiltedIsing.Impl.Reference

/-!
## Transfers from input 8 

```lean
theorem normalizedBeta_bound_of_gmt17BetaEstimateInput_of_shellControl
 (D: AdaptedInfraredCutoffData) (P: GMT20Parameters) (c0 ρ ε₀ κ c₁ cΓ : ℝ) (hc0 : 0 < c0)
 (hρ : 0 < ρ) (hε₀ : 0 < ε₀) (hκ : 0 < κ)
 (hId: NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀)
 (hE: GMT17PureLocalBetaEstimateInput)
 (hS: Nonempty (JetKernelTreeShellControl
 (criticalCanonicalReferencePairing D (fun _ => 0) 0) κ (infraredScale D.shell 0) c₁ cΓ)):
 ∃ ε C: ℝ, 0 < ε ∧ 0 < C ∧ ∀ t: ℝ, |t| < ε → ∀ j: ℕ,
 |normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * t ^ 2 * (2 : ℝ) ^ (-(j: ℝ) / 2)
```

* Source: `eq:reference-constant-history` (eq. (5.17) [`eq:reference-constant-history`]), quantifiers as there (`∃ C`, small
 real `t`, every `j`).
* Premises: `hE` the candidate external input (estimate only); `hId` the corrected
 identification (open; reduced in `GMT17ReferenceDictionary` to the per-step jet
 identities, which are the identification clause of the construction lemma); `hS` the
 step-zero shell control (open, primitive). A conditional helper, not a source result.
* `normalizedBeta_bound_of_gmt17BetaEstimate_of_identificationOn` is the same transfer with the
 per-`(P, c0)` estimate and a named first-step premise `h0`.
-/
