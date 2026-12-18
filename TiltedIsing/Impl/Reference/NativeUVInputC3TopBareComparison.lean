-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareStart
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarginalDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousNorm

/-! # Absolute transported norms from the empty-band comparison -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The absolute irrelevant norm is exactly its signed comparison with
the unit empty band at the same scale. -/
theorem nativeUVC3TopIrrelevantDifference_empty_eq
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (κ F : ℝ) (γ ζ : ℝ≥0∞) :
    referenceUV_uvIrrelevantJointMass γ ζ
      (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top ⟨1, by norm_num⟩ M h h κ F) =
    referenceUV_uvIrrelevantJointMass γ ζ (nativeUVC3TopSteinerInputMass L width hL hw top M h κ F) := by
  classical
  unfold referenceUV_uvIrrelevantJointMass
  apply congrArg (referenceUV_uvJointMass γ ζ)
  funext r q f
  by_cases hI : referenceUV_uvIrrelevantPair q f
  · simp only [ite_eq_left hI, nativeUVC3TopSteinerInputDifferenceMass, nativeUVC3TopSteinerInputMass]
    split_ifs with hf
    · apply congrArg (ENNReal.ofReal (F^f) * ·)
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro α _
      rw [nativeUVC3TopCoefficient_unit_emptyBand,
        referenceUV_torusCoefficient_emptyBand_zero_of_irrelevant hf.1 hI.2.1 hI.2.2 L hL _ hv,
        zero_sub, VectorMeasure.variation_neg]
    · rfl
  · simp only [ite_eq_right hI]

/-- At each scale the absolute norm costs the unchanged bare polynomial,
the irrelevant norm, and the three marginal differences from the bare
polynomial. -/
theorem nativeUVC3TopJointMass_le_bare_add_irrelevant_add_marginal
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (κ F : ℝ) (γ ζ : ℝ≥0∞) :
    let unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    let W := nativeUVC3TopSteinerInputMass L width hL hw top M h κ F
    let B := nativeUVC3TopSteinerInputMass L width hL hw unitTop h h κ F
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top unitTop M h h κ F
    referenceUV_uvJointMass γ ζ W ≤ referenceUV_uvJointMass γ ζ B +
      referenceUV_uvIrrelevantJointMass γ ζ W + referenceUV_uvDangerousJointMass γ ζ D := by
  classical
  intro unitTop W B D
  have H r q f : W r q f ≤ B r q f + D r q f := by
    unfold W B D nativeUVC3TopSteinerInputMass nativeUVC3TopSteinerInputDifferenceMass
    split_ifs with hf
    · rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul' le_rfl
      refine Finset.sum_le_sum fun χ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α _ => ?_
      let j : Fin f ⊕ Fin q := finSumFinEquiv.symm
        ⟨0, (by decide : 0 < 2).trans_le (hf.1.trans (Nat.le_add_right f q))⟩
      let a := nativeUVC3TopCoefficient L width hL hw top h M r χ α j
      let b := nativeUVC3TopCoefficient L width hL hw unitTop h h r χ α j
      let mass (ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :=
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂ν.variation
      change mass a ≤ mass b + mass (b-a)
      have he : a = b+(-(b-a)) := by abel
      conv_lhs => rw [he]
      exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
        (by rw [lintegral_add_measure, VectorMeasure.variation_neg])
    · simp
  have hsum : referenceUV_uvJointMass γ ζ W ≤ referenceUV_uvJointMass γ ζ B +
      referenceUV_uvJointMass γ ζ D := by
    unfold referenceUV_uvJointMass
    simp only [← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
      ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl (H r q f)
  rw [referenceUV_uvJointMass_eq_irrelevant_add_dangerous γ ζ D] at hsum
  unfold referenceUV_uvDangerousJointMass
  have hI : referenceUV_uvIrrelevantJointMass γ ζ D = referenceUV_uvIrrelevantJointMass γ ζ W :=
    nativeUVC3TopIrrelevantDifference_empty_eq L width hL hw hv top h M κ F γ ζ
  rw [hI, ← add_assoc] at hsum
  exact hsum

/-- The exact bare density costs one uniform constant in the one-source
series. All positive coupling orders are already the difference from
the empty band. -/
theorem nativeUVC3TopOneSourceSeries_le_bare_add_remainder :
    ∃ bare : ℝ≥0, ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
      (hv : Continuous (nativeUVTorusPotential L width hL hw))
      (top : NativeUVC3TopDilation) (h M : ℕ) (κ : ℝ) (γ : ℝ≥0∞),
      let a r := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
        nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr 0))
      let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top ⟨1, by norm_num⟩ h M h κ
      (∑' r, γ^r*a r) ≤ bare+(∑' r, γ^r*d r) := by
  obtain ⟨bare, hBare⟩ := referenceUV_torusCoefficient_bareSource_summedNorm_uniform
  refine ⟨bare, ?_⟩
  intro L width _ hL hw hv top h M κ γ a d
  let unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have h0 (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
      nativeUVC3TopCoefficient L width hL hw top h M 0 χ α (.inr 0) =
        referenceUV_torusCoefficient (r := 0) L hL (nativeUVTorusPotential L width hL hw) χ α h h 0 (.inr 0) :=
    (nativeUVC3TopCoefficient_freeOneSource_eq L width hL hw top unitTop h M h χ α (.inr 0)).trans
      (nativeUVC3TopCoefficient_unit_emptyBand L width hL hw h 0 χ α (.inr 0))
  have ha0 : a 0 ≤ (bare : ℝ≥0∞) := by
    unfold a nativeUVC3TopOneSourceMass
    simp_rw [h0]
    exact hBare L hL κ (nativeUVTorusPotential L width hL hw) h h 0 (.inr 0)
  have he r : d (r+1) = a (r+1) := by
    unfold d a nativeUVC3TopOneSourceDifferenceOrderMass
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    dsimp only
    rw [nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
      (by omega : 2 ≤ (r+1)+1) L width hL hw hv, sub_zero]
  have hd0 : d 0 = 0 :=
    nativeUVC3TopOneSourceDifferenceOrderMass_zero L width hL hw top unitTop h M h κ
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' (f := fun r => γ^r*d r) ENNReal.summable]
  simp_rw [hd0, mul_zero, zero_add, pow_zero, one_mul, he]
  exact add_le_add ha0 le_rfl

/-- At one scale, the absolute nonconstant norm is controlled by the
bare budget and the actual irrelevant and smoothed scalar norms.
The polynomial in the coupling radius uses the same bare budget
for both appearances of the one-source quadratic. -/
theorem nativeUVC3TopJointMass_le_of_irrelevant_and_smoothedMass :
    ∃ bare : ℝ≥0, ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width),
      1 ≤ L → ∀ (top : NativeUVC3TopDilation) (h M : ℕ), h ≤ M+1 →
      ∀ (hv : Continuous (nativeUVTorusPotential L width hL hw)),
      (∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z) →
      ∀ (C : ℝ), 0 ≤ C → (∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C) →
      ∀ (κ ε ρ : ℝ), 0 ≤ κ → 0 < ε → 0 < ρ → ∀ (γ I₀ Y E Base : ℝ≥0∞),
      let v := nativeUVTorusPotential L width hL hw
      let unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      let τ := referenceUV_uvNormScale h
      let ζ := referenceUV_sourceFugacity ρ h
      let F := referenceUV_fermionFugacity ε h
      let W := nativeUVC3TopSteinerInputMass L width hL hw top M h κ F
      let B := nativeUVC3TopSteinerInputMass L width hL hw unitTop h h κ F
      let y := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top unitTop h M h κ
      let R := 2*γ*((1024*ENNReal.ofReal C)*(ENNReal.ofReal (ρ^3/ε^2))⁻¹*I₀+128*bare*Y)
      let Q := γ*((4*ENNReal.ofReal C*(ENNReal.ofReal ρ ^ 2)⁻¹)*I₀ +
        ENNReal.ofReal (ε⁻¹^4)*(256*E*(R*(bare+R)+bare*R)))
      (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
        ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E →
      τ*referenceUV_uvIrrelevantJointMass γ ζ W ≤ I₀ →
      (∑' r, γ^r*y r) ≤ Y → γ*128*Y ≤ 1/2 → τ*referenceUV_uvJointMass γ ζ B ≤ Base →
      τ*referenceUV_uvJointMass γ ζ W ≤ Base+I₀+Q+ENNReal.ofReal (ρ*ε⁻¹^2)*R := by
  obtain ⟨bare₁, hbare₁⟩ := nativeUVC3TopOneSourceSeries_le_bare_add_remainder
  obtain ⟨bare₂, hbare₂⟩ := nativeUVC3TopOneSourceRemainder_le_of_traceMass
  obtain ⟨bare₃, hbare₃⟩ := referenceUV_torusCoefficient_bareSource_summedNorm_uniform
  let bare := max bare₁ (max bare₂ bare₃)
  have hb₁ : (bare₁ : ℝ≥0∞) ≤ (bare : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hb₂ : (bare₂ : ℝ≥0∞) ≤ (bare : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hb₃ : (bare₃ : ℝ≥0∞) ≤ (bare : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨bare, ?_⟩
  intro L width _ hL hw hside top h M hh hv hev C hC hbound κ ε ρ hκ hε hρ γ I₀ Y E Base
    v unitTop τ ζ F W B y R Q hE hI hY hsmall hBase
  let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top unitTop h M h κ
  let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top unitTop M h h κ F
  let trace := nativeUVC3TopThreeSourceDifferenceOrderMass L width hL hw top unitTop h M h κ
  let I := τ*referenceUV_uvIrrelevantJointMass γ ζ D
  let u := ENNReal.ofReal (ρ^3/ε^2)
  have hu : u ≠ 0 := by unfold u; positivity
  have hut : u ≠ ⊤ := by unfold u; finiteness
  have hτ : τ ≤ 1 := by
    unfold τ referenceUV_uvNormScale
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hD : I ≤ I₀ := by
    change τ*referenceUV_uvIrrelevantJointMass γ ζ D ≤ _
    exact (mul_le_mul' (le_refl τ)
      (nativeUVC3TopIrrelevantDifference_empty_eq L width hL hw hv top h M κ F γ ζ).le).trans hI
  have hT : (∑' r, γ^r*trace r) ≤ u⁻¹*I₀ := by
    have he : u*(u⁻¹*I₀) = I₀ := by
      rw [← mul_assoc, mul_comm u u⁻¹, ENNReal.inv_mul_cancel hu hut, one_mul]
    have H := nativeUVC3TopThreeSourceDifferenceSeries_le_of_irrelevantMass L width hL hw
      top unitTop h M h κ ε ρ hε hρ γ (u⁻¹*I₀) (hD.trans_eq he.symm)
    exact H.trans (mul_le_of_le_one_left' hτ)
  have hR : (∑' r, γ^r*d r) ≤ R := by
    have H := hbare₂ L width hL hw top h M hh hv hev C hC hbound κ hκ γ (u⁻¹*I₀) Y hT hY hsmall
    refine H.trans ((mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul'
      (mul_le_mul' le_rfl hb₂) le_rfl))).trans_eq ?_)
    unfold R u
    ring
  let a (t : NativeUVC3TopDilation) (cut r : ℕ) := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
    nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw t h cut r χ α (.inr 0))
  have hMark : (∑' r, γ^r*a top M r) ≤ bare+R :=
    (hbare₁ L width hL hw hv top h M κ γ).trans (add_le_add hb₁ hR)
  have ha0 : a unitTop h 0 ≤ (bare₃ : ℝ≥0∞) := by
    unfold a unitTop nativeUVC3TopOneSourceMass
    simp_rw [nativeUVC3TopCoefficient_unit_emptyBand]
    exact hbare₃ L hL κ v h h 0 (.inr 0)
  have haz (r : ℕ) : a unitTop h (r+1) = 0 := by
    unfold a unitTop nativeUVC3TopOneSourceMass
    simp only [nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
      (by omega : 2 ≤ (r+1)+1) L width hL hw hv h,
      VectorMeasure.variation_zero, lintegral_zero_measure, Finset.sum_const_zero]
  have hBare : (∑' r, γ^r*a unitTop h r) ≤ (bare : ℝ≥0∞) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simpa only [haz, pow_zero, one_mul, mul_zero, tsum_zero, add_zero] using ha0.trans hb₃
  have hQ : τ*(∑' r, γ^r*D r 0 2)+τ*(∑' r, γ^r*D r 0 4) ≤ Q := by
    have H := nativeUVC3TopOrdinaryMarginalDifference_le_of_markedMass L width hL hw hside
      top unitTop h M h hh (Nat.le_succ h) hv C hC hbound κ ε ρ hκ hε hρ γ
      (bare+R) bare R E hMark hBare hR hE
    exact H.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hD) le_rfl))
  have hS : τ*(∑' r, γ^r*ζ*D r 1 2) ≤ ENNReal.ofReal (ρ*ε⁻¹^2)*R :=
    (nativeUVC3TopOneSource_normalizedDifference_eq L width hL hw hv top unitTop h M h κ ε ρ
      hε hρ γ).le.trans (mul_le_mul' le_rfl hR)
  have H := nativeUVC3TopJointMass_le_bare_add_irrelevant_add_marginal L width hL hw hv top h M κ F γ ζ
  have H' := mul_le_mul' (le_refl τ) H
  change τ*referenceUV_uvJointMass γ ζ W ≤ τ*(referenceUV_uvJointMass γ ζ B +
    referenceUV_uvIrrelevantJointMass γ ζ W + referenceUV_uvDangerousJointMass γ ζ D) at H'
  rw [mul_add, mul_add, referenceUV_uvDangerousJointMass, mul_add, mul_add] at H'
  exact (H'.trans (add_le_add (add_le_add hBase hI) (add_le_add hQ hS))).trans_eq (by ac_rfl)

end TiltedIsing.Impl.Reference
