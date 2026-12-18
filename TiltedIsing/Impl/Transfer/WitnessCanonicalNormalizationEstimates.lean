-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InteractingWitnessTailPinned
public import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
import TiltedIsing.Impl.RG.TorusFirstStepActualBerezinLog
import Mathlib.Tactic

/-! # Canonical normalization and deleted determinant readouts -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Lozenge Dimers RG
open scoped Classical Topology

set_option backward.isDefEq.respectTransparency false in
/-- The zero-source value of the first-integrated functional is the original
unnormalized Berezin partition at the same torus and character.
This is the first-step identity used before the last-mode readout. -/
theorem firstIntegratedInsertionBerezin_one_eq_rgBerezin {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : IsUnitTwist y) :
    firstIntegratedInsertionBerezin D β ξ T hT C y 1 =
      rgBerezin D β hβ ξ hξ T hT C.weights y hy.1 (fun _ => 0) := by
  let X := torusFirstStepConvolutionInsertion D β ξ T hT C y (fun _ => 0)
  have hrestrict := torusFirstStep_normalizedFast_restrict (T := T) C y hy.1 hy.2.1 hy.2.2 X
  dsimp only at hrestrict
  have hG : (torusFirstTreesActualFastModeCovariance (T := T) C y).transpose =
      torusFirstTreesActualFastModeCovariance C y := by
    unfold torusFirstTreesActualFastModeCovariance
    exact Matrix.diagonal_transpose _
  rw [firstStepGaussianConvolutionPartial_mul_slow _ hG] at hrestrict
  rw [torusFirstStep_singularTwist_iteratedBerezin D β hβ ξ hξ T hT C y hy.1 hy.2.1 hy.2.2,
    firstIntegratedInsertionBerezin, mul_one]
  exact congrArg (fun z => ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y)
      (torusFirstStepConvolutionCutoff T C y)) * Grassmann.berezin _ z) hrestrict.symm

/-- The signed, twisted matching sum in the unit orientation-twist convention.
The amplitude is the completion, or the completion times a matching observable
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
noncomputable def witnessTwistedMatchingSum {T : RGTorusShape} (w : LiquidHoneycombWeights)
    (A : RGTorusPerfectEdgeMatching T → ℝ) (y : Fin 3 → ℂ) : ℂ :=
  ∑ P : RGTorusPerfectEdgeMatching T,
    (rgBerezinMatchingSign P * rgBerezinMatchingEdgeWeight w y P) * (A P : ℂ)

private theorem liquidEdgeWeightProduct_nonneg {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (P : RGTorusPerfectEdgeMatching T) :
    0 ≤ liquidEdgeWeightProduct w P := by
  unfold liquidEdgeWeightProduct
  exact Finset.prod_nonneg fun e _ => by
    split_ifs <;> first | exact w.c_pos.le | exact w.b_pos.le | exact w.a_pos.le

/-- Statement for `eq:twist-dominated-by-positive` (eq. (5.50) [`eq:twist-dominated-by-positive`]).
The twisted matching sum uses the amplitude `A` with nonnegative values
(the source uses the positive completion). The bound is uniform in the
unit twist and its right side is the positive canonical sum with that amplitude. -/
theorem witnessTwistedMatchingSum_norm_le {T : RGTorusShape} (w : LiquidHoneycombWeights)
    (A : RGTorusPerfectEdgeMatching T → ℝ) (hA : ∀ P, 0 ≤ A P)
    (y : Fin 3 → ℂ) (hy : IsUnitTwist y) :
    ‖witnessTwistedMatchingSum w A y‖ ≤ ∑ P, liquidEdgeWeightProduct w P * A P := by
  unfold witnessTwistedMatchingSum
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun P _ => ?_)
  have hs : ‖rgBerezinMatchingSign P‖ = 1 := by
    unfold rgBerezinMatchingSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign (rgBerezinMatchingPermutation P)) with h | h
    all_goals simp [h]
  rw [norm_mul, norm_mul, hs, one_mul, rgBerezinMatchingEdgeWeight_eq_liquid_mul, norm_mul,
    norm_twistProduct hy, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (liquidEdgeWeightProduct_nonneg w P), Real.norm_of_nonneg (hA P)]

private theorem witnessCanonicalMatchingSum_abs_le_of_twists {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (A : RGTorusPerfectEdgeMatching T → ℝ)
    (hrec : RgFourCharacterReconstruction T w)
    (U : ℝ) (hU : ∀ y, IsUnitTwist y → ‖witnessTwistedMatchingSum w A y‖ ≤ U) :
    |∑ P, liquidEdgeWeightProduct w P * A P| ≤ 4 * U := by
  obtain ⟨y, c, hy, hc, hrec⟩ := hrec
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [hrec A]
  change ‖∑ j, c j * witnessTwistedMatchingSum w A (y j)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 4, U := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hU (y j) (hy j))
    _ = 4 * U := by simp

/-- At one finite torus, positivity and four-character reconstruction
turn bounds on the twists into a two-sided bound on the canonical sum. -/
theorem canonicalNormalizationAt_of_twistEstimates
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ D.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights)
    (M c C : ℝ) :
    let A := fun P : RGTorusPerfectEdgeMatching T => rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) P.1
    RgFourCharacterReconstruction T w →
    (∃ y, IsUnitTwist y ∧ c * M ≤ ‖witnessTwistedMatchingSum w A y‖) →
    (∀ y, IsUnitTwist y → ‖witnessTwistedMatchingSum w A y‖ ≤ C * M) →
    let Z := ∑' P : RGTorusPerfectEdgeMatching T,
      interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P
    c * M ≤ Z ∧ Z ≤ (4 * C) * M := by
  intro A hrec hlow hup Z
  obtain ⟨y, hy, hgood⟩ := hlow
  dsimp only [Z]
  rw [tsum_fintype]
  simp only [interactingWitnessCanonicalWeight_eq, mul_comm (rgTorusPatternCompletion _ _)]
  refine ⟨hgood.trans (witnessTwistedMatchingSum_norm_le _ _
    (fun P => (D.torusWeight_positive β hβ ξ hξ T hT P).le) y hy), ?_⟩
  calc
    _ ≤ |∑ P, liquidEdgeWeightProduct w P *
        rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) P.1| := le_abs_self _
    _ ≤ 4 * (C * _) := witnessCanonicalMatchingSum_abs_le_of_twists _ _ hrec _ hup
    _ = _ := by ring

/-- The canonical normalization estimate of the proof of Theorem 5.39 [`thm:canonical-local-limit`] as a conditional
readout of the good-twist lower bound and the all-twist upper bound. The
normalization is the source's `exp(V_N (p_D + Re Δ))`. -/
theorem canonicalNormalizationBoundPinned_of_twistEstimates
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (htwist : ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
      ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K,
      let v := w.toLiquidHoneycombWeights
      let A := fun P : RGTorusPerfectEdgeMatching T => rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) P.1
      let M := rgDeletedDeterminantNormalization T (Dsp β ξ v) (Δ β ξ v)
      RgFourCharacterReconstruction T v ∧
        (∃ y, IsUnitTwist y ∧ c * M ≤ ‖witnessTwistedMatchingSum v A y‖) ∧
        (∀ y, IsUnitTwist y → ‖witnessTwistedMatchingSum v A y‖ ≤ C * M)) :
    CanonicalNormalizationBoundPinned D K Dsp Δ := by
  refine ⟨c, 4 * C, hc, by positivity, ?_⟩
  filter_upwards [htwist] with β htwist hβ
  obtain ⟨N, hN⟩ := htwist hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hNT w hw
  obtain ⟨hrec, hlow, hup⟩ := hN ξ hξ T hT hNT w hw
  exact canonicalNormalizationAt_of_twistEstimates D hβ hξ hT w.toLiquidHoneycombWeights _ c C hrec hlow hup

/-- Statement for the canonical matching-observable readout of
`lem:one-insertion-rg` (Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]).
`A` is the original matching observable and `F` the zero-source completion.
The four-character identity reconstructs its numerator from the inserted
twisted sums. Their common bound is `C * q * M` and the positive canonical
denominator is at least `c * M`. -/
theorem canonicalObservable_abs_le_of_insertionAndNormalization {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (F A : RGTorusPerfectEdgeMatching T → ℝ)
    (hrec : RgFourCharacterReconstruction T w)
    (c C q M : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hq : 0 ≤ q) (hM : 0 < M)
    (hden : c * M ≤ ∑ P, liquidEdgeWeightProduct w P * F P)
    (hIns : ∀ y, IsUnitTwist y →
      ‖witnessTwistedMatchingSum w (fun P => F P * A P) y‖ ≤ C * q * M) :
    |(∑ P, liquidEdgeWeightProduct w P * (F P * A P)) /
      ∑ P, liquidEdgeWeightProduct w P * F P| ≤ (4 * C / c) * q := by
  let Z : ℝ := ∑ P, liquidEdgeWeightProduct w P * F P
  have hZ : 0 < Z := (mul_pos hc hM).trans_le hden
  rw [abs_div, abs_of_pos hZ]
  apply (div_le_iff₀ hZ).2
  calc
    _ ≤ 4 * (C * q * M) := witnessCanonicalMatchingSum_abs_le_of_twists _ _ hrec _ hIns
    _ = (4 * C / c * q) * (c * M) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The final exponentiation in the proof of `eq:deleted-determinant-comparison`
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]), conditional on the centered-cell logarithmic error. -/
theorem deletedDeterminant_comparison_of_logQuadrature
    {Dt : ℂ} {N V : ℕ} {p A : ℝ} (hDt : Dt ≠ 0) (hN : 0 < N)
    (hquad : |Real.log ‖Dt‖ - V * p - 2 * Real.log N| ≤ A) :
    (Real.exp A)⁻¹ * ((N : ℝ)^2 * Real.exp (V * p)) ≤ ‖Dt‖ ∧
      ‖Dt‖ ≤ Real.exp A * ((N : ℝ)^2 * Real.exp (V * p)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hDt' : 0 < ‖Dt‖ := norm_pos_iff.mpr hDt
  have hbase : Real.exp (2 * Real.log N + V * p) = (N : ℝ)^2 * Real.exp (V * p) := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hNr, pow_two]
  constructor
  · calc
      _ = Real.exp (-A + (2 * Real.log N + V * p)) := by rw [Real.exp_add, Real.exp_neg, hbase]
      _ ≤ Real.exp (Real.log ‖Dt‖) := Real.exp_le_exp.mpr (by linarith [neg_le_of_abs_le hquad])
      _ = ‖Dt‖ := Real.exp_log hDt'
  · calc
      ‖Dt‖ = Real.exp (Real.log ‖Dt‖) := (Real.exp_log hDt').symm
      _ ≤ Real.exp (A + (2 * Real.log N + V * p)) := Real.exp_le_exp.mpr (by linarith [le_of_abs_le hquad])
      _ = _ := by rw [Real.exp_add, hbase]

end TiltedIsing.Impl.Transfer
