-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTraceMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousDifferenceNorm
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import Mathlib.Tactic

/-! # The three normalized marginal cutoff differences on the C.3 band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The one-source term in the normalized cutoff norm is the
source-anchored difference times the constant degree fugacity. -/
theorem nativeUVC3TopOneSource_normalizedDifference_eq
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ : ℝ≥0∞) :
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let F := referenceUV_fermionFugacity ε h
    let K := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ F
    let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    τ * (∑' r, γ^r*ζ*K r 1 2) = ENNReal.ofReal (ρ*ε⁻¹^2) * (∑' r, γ^r*d r) := by
  classical
  intro τ ζ F K d
  have hK r : K r 1 2 = ENNReal.ofReal (F^2)*d r := by
    unfold K d nativeUVC3TopSteinerInputDifferenceMass nativeUVC3TopOneSourceDifferenceOrderMass
    rw [dif_pos (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    apply congrArg (ENNReal.ofReal (F^2) * ·)
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    have hpin : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (2+1)) : Fin 2 ⊕ Fin 1) = .inl 0 := by
      decide
    dsimp only
    rw [hpin]
    unfold nativeUVC3TopOneSourceMass
    rw [← VectorMeasure.variation_neg, neg_sub]
    haveI markedNonempty : Nonempty (Fin (r+1)) := ⟨0⟩
    exact nativeUVC3TopCoefficient_difference_steinerMass_reanchor (r := r) L width hL hw
      top top' h M M' hv κ (by decide : Even 2) χ α (.inl 0) (.inr 0)
  obtain ⟨_, _, H⟩ := referenceUV_normalized_danger_factors (h : ℤ) ε ρ hε hρ
  change τ*ζ*ENNReal.ofReal (F^2) = ENNReal.ofReal (ρ*ε⁻¹^2) at H
  simp_rw [hK, show ∀ r, γ^r*ζ*(ENNReal.ofReal (F^2)*d r) =
    (ζ*ENNReal.ofReal (F^2))*(γ^r*d r) by intro r; ac_rfl]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← mul_assoc, H]

/-- The two source-free terms of the normalized cutoff norm follow
from the two-source trace and the signed one-source difference. -/
theorem nativeUVC3TopOrdinaryMarginalDifference_le_of_markedMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ A A' B E : ℝ≥0∞) :
    let v := nativeUVTorusPotential L width hL hw
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    let a (t : NativeUVC3TopDilation) (n r : ℕ) := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 0))
    let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let F := referenceUV_fermionFugacity ε h
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ F
    let I := τ * referenceUV_uvIrrelevantJointMass γ ζ D
    (∑' r, γ^r*a top M r) ≤ A → (∑' r, γ^r*a top' M' r) ≤ A' →
    (∑' r, γ^r*d r) ≤ B → e ≤ E →
    τ * (∑' r, γ^r*D r 0 2) + τ * (∑' r, γ^r*D r 0 4) ≤
      γ * ((4 * ENNReal.ofReal C * (ENNReal.ofReal ρ ^ 2)⁻¹) * I +
        ENNReal.ofReal (ε⁻¹^4) * (256*E*(B*A+A'*B))) := by
  intro v e a d τ ζ F D I hA hA' hB hE
  let c := 2*ENNReal.ofReal C
  let q₂ := τ*(∑' r, γ^r*D r 0 2)
  let q₄ := τ*(∑' r, γ^r*D r 0 4)
  let Qi := (ENNReal.ofReal ρ ^ 2)⁻¹
  have hζ : ζ ≠ 0 := by unfold ζ referenceUV_sourceFugacity; positivity
  have hζt : ζ ≠ ⊤ := by unfold ζ referenceUV_sourceFugacity; finiteness
  have hρζ : ENNReal.ofReal ρ ≤ ζ := by
    unfold ζ referenceUV_sourceFugacity
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_right hρ.le (one_le_zpow₀ (by norm_num) (Int.natCast_nonneg h))
  have hi : (ζ^2)⁻¹ ≤ Qi := ENNReal.inv_le_inv.mpr (pow_le_pow_left' hρζ 2)
  have hq₂ : q₂ ≤ γ*(c*Qi*I) := by
    have H := nativeUVC3TopQuadratic_normalizedDifference_le L width hL hw hside
      top top' h M M' hh hh' C hC hbound κ ε ρ hκ hρ γ
    change q₂ ≤ ((ζ^2)⁻¹*(c*γ))*I at H
    exact (H.trans (mul_le_mul' (mul_le_mul' hi le_rfl) le_rfl)).trans_eq (by ring)
  have hq₄ : q₄ ≤ γ*(c*Qi*I+ENNReal.ofReal (ε⁻¹^4)*(256*E*(B*A+A'*B))) := by
    have H := nativeUVC3TopQuartic_normalizedDifference_le_of_markedMass L width hL hw hside
      top top' h M M' hh hh' hv C hC hbound κ ε ρ hκ γ A A' B hA hA' hB
    change ζ^2*q₄ ≤ γ*(c*I + (τ*ζ^2*ENNReal.ofReal (F^4))*(256*e*(B*A+A'*B))) at H
    let z := ζ^2
    have hz : z⁻¹*z = 1 := ENNReal.inv_mul_cancel (pow_ne_zero _ hζ) (ENNReal.pow_ne_top hζt)
    have H' := mul_le_mul' (le_refl z⁻¹) H
    change z⁻¹*(z*q₄) ≤
      z⁻¹*(γ*(c*I + (τ*z*ENNReal.ofReal (F^4))*(256*e*(B*A+A'*B)))) at H'
    have he : z⁻¹*(γ*(c*I + (τ*z*ENNReal.ofReal (F^4))*(256*e*(B*A+A'*B)))) =
        γ*(c*z⁻¹*I+(z⁻¹*z)*(τ*ENNReal.ofReal (F^4))*(256*e*(B*A+A'*B))) := by ring
    rw [← mul_assoc, hz, one_mul, he, hz, one_mul] at H'
    obtain ⟨_, hF, _⟩ := referenceUV_normalized_danger_factors (h : ℤ) ε ρ hε hρ
    change τ*ENNReal.ofReal (F^4) = ENNReal.ofReal (ε⁻¹^4) at hF
    rw [hF] at H'
    exact H'.trans (mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' (mul_le_mul' le_rfl hi) le_rfl)
      (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hE) le_rfl))))
  refine (add_le_add hq₂ hq₄).trans_eq ?_
  unfold c Qi
  ring

/-- All three normalized marginal differences cost one coupling factor
times the irrelevant difference and the smoothed scalar difference. -/
theorem nativeUVC3TopMarginalDifference_le_of_scalarMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ A A' Y B E : ℝ≥0∞) (hγ : γ ≤ 1) :
    let v := nativeUVTorusPotential L width hL hw
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    let a (t : NativeUVC3TopDilation) (n r : ℕ) := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 0))
    let y := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top ⟨1, by norm_num⟩ h M h κ
    let δy := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let F := referenceUV_fermionFugacity ε h
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ F
    let I := τ * referenceUV_uvIrrelevantJointMass γ ζ D
    let R := 2*(1024*ENNReal.ofReal C*(ENNReal.ofReal (ρ^3/ε^2))⁻¹+128*A')
    let K := 4*ENNReal.ofReal C*(ENNReal.ofReal ρ ^ 2)⁻¹ +
      ENNReal.ofReal (ε⁻¹^4)*(256*E*(R*A+A'*R)) + ENNReal.ofReal (ρ*ε⁻¹^2)*R
    (∑' r, γ^r*a top M r) ≤ A → (∑' r, γ^r*a top' M' r) ≤ A' →
    (∑' r, γ^r*y r) ≤ Y → (∑' r, γ^r*δy r) ≤ B → γ*128*Y ≤ 1/2 → e ≤ E →
    τ * referenceUV_uvDangerousJointMass γ ζ D ≤ γ*K*(I+B) := by
  intro v e a y δy τ ζ F D I R K hA hA' hY hB hsmall hE
  let Z := I+B
  let u := ENNReal.ofReal (ρ^3/ε^2)
  let T := nativeUVC3TopThreeSourceDifferenceOrderMass L width hL hw top top' h M M' κ
  let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top top' h M M' κ
  have hu : u ≠ 0 := by unfold u; positivity
  have hut : u ≠ ⊤ := by unfold u; finiteness
  have hτ : τ ≤ 1 := by
    unfold τ referenceUV_uvNormScale
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hT : (∑' r, γ^r*T r) ≤ u⁻¹*I := by
    have he : u*(u⁻¹*I) = I := by rw [← mul_assoc, mul_comm u u⁻¹, ENNReal.inv_mul_cancel hu hut, one_mul]
    have H := nativeUVC3TopThreeSourceDifferenceSeries_le_of_irrelevantMass L width hL hw
      top top' h M M' κ ε ρ hε hρ γ (u⁻¹*I) (he.ge)
    exact H.trans (mul_le_of_le_one_left' hτ)
  have hmark : (∑' r, γ^r*d r) ≤ γ*R*Z := by
    have H := nativeUVC3TopOneSourceDifferenceSeries_le_of_traceMass L width hL hw
      top top' h M M' hh hh' hv hev C hC hbound κ hκ γ (u⁻¹*I) Y A' B hT hA' hY hB hsmall
    have hIZ : I ≤ Z := le_add_right le_rfl
    have hBZ : B ≤ Z := le_add_left le_rfl
    refine H.trans ((mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl hIZ))
      (mul_le_mul' le_rfl hBZ))).trans_eq ?_)
    unfold R u
    ring
  have hmark' : (∑' r, γ^r*d r) ≤ R*Z :=
    hmark.trans (mul_le_mul' (mul_le_of_le_one_left' hγ) le_rfl)
  let S := 4*ENNReal.ofReal C*(ENNReal.ofReal ρ ^ 2)⁻¹
  let Q := ENNReal.ofReal (ε⁻¹^4)*(256*E*((R*Z)*A+A'*(R*Z)))
  let F₀ := ENNReal.ofReal (ρ*ε⁻¹^2)
  calc
    _ ≤ γ*(S*I+Q) + F₀*(γ*R*Z) := by
      have hq₂ : τ*(∑' r, γ^r*D r 0 2) + τ*(∑' r, γ^r*D r 0 4) ≤ γ*(S*I+Q) := by
        exact nativeUVC3TopOrdinaryMarginalDifference_le_of_markedMass L width hL hw hside
          top top' h M M' hh hh' hv C hC hbound κ ε ρ hκ hε hρ γ A A' (R*Z) E hA hA' hmark' hE
      have hq₃ := (nativeUVC3TopOneSource_normalizedDifference_eq L width hL hw hv
        top top' h M M' κ ε ρ hε hρ γ).le.trans (mul_le_mul' (le_refl F₀) hmark)
      unfold referenceUV_uvDangerousJointMass
      rw [mul_add, mul_add]
      exact add_le_add hq₂ hq₃
    _ ≤ γ*(S*Z+Q) + F₀*(γ*R*Z) := by
      exact add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (le_add_right le_rfl)) le_rfl)) le_rfl
    _ = _ := by unfold K S Q F₀ Z; ring

end TiltedIsing.Impl.Reference
