-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareStart
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVTorusPotentialBudgets

/-! # Dimensionless start of the compact-width C.3 ultraviolet expansion -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem bareStartMass_eq_zero
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (M : ℕ) (κ A : ℝ) (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (r q f : ℕ) (hs : (r,q,f) ≠ (0,1,2)) (hc : (r,q,f) ≠ (1,0,4)) :
    nativeUVC3TopSteinerInputMass L width hL hw ⟨1, by norm_num⟩ M M κ A r q f = 0 := by
  classical
  unfold nativeUVC3TopSteinerInputMass
  split_ifs with hf
  swap
  · rfl
  let v := nativeUVTorusPotential L width hL hw
  have hz (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
      nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ M M r χ α j = 0 := by
    by_cases hlarge : 4*r+2*q < f
    · exact nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt hlarge
        L width hL hw _ M M χ α j
    rw [nativeUVC3TopCoefficient_unit_emptyBand]
    by_cases hmany : 2 ≤ r+q
    · exact referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices hmany L hL v hv χ α M M j
    have hone : r+q = 1 := by omega
    apply referenceUV_torusCoefficient_emptyBand_zero_of_singleVertex_degree_lt hone _ L hL v hv
    have hs' : ¬(r = 0 ∧ q = 1 ∧ f = 2) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact hs rfl
    have hc' : ¬(r = 1 ∧ q = 0 ∧ f = 4) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact hc rfl
    omega
  simp only [hz, VectorMeasure.variation_zero, lintegral_zero_measure, Finset.sum_const_zero, mul_zero]

private theorem bareStart_fugacity_factors (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 ≤ ρ) (M : ℕ) :
    let s := referenceUV_uvNormScale (M : ℤ)
    let z := referenceUV_sourceFugacity ρ (M : ℤ)
    let a := referenceUV_fermionFugacity ε (M : ℤ)
    s*z*ENNReal.ofReal (a^2) = ENNReal.ofReal (ρ/ε^2) ∧
      s*ENNReal.ofReal (a^4) = ENNReal.ofReal (1/ε^4) := by
  intro s z a
  let p : ℝ := (2 : ℝ)^(M : ℤ)
  have hp : 0 < p := by dsimp [p]; positivity
  have ha : a^2 = p/ε^2 := by
    unfold a referenceUV_fermionFugacity
    rw [div_pow, Real.sq_sqrt hp.le]
  have hs : s = ENNReal.ofReal (p^2)⁻¹ := by
    unfold s referenceUV_uvNormScale p
    rw [show -2*(M : ℤ) = -((M : ℤ)*2) by ring, zpow_neg, zpow_mul]
    norm_num
  have hz : z = ENNReal.ofReal (ρ*p) := rfl
  have hp' : 0 ≤ (p^2)⁻¹ := by positivity
  constructor
  · rw [hs, hz, ha, ← ENNReal.ofReal_mul hp', ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · rw [hs, show a^4 = (a^2)^2 by ring, ha, ← ENNReal.ofReal_mul hp']
    congr 1
    field_simp

/-- The literal bare nonconstant action preceding the transported partial
top has only its density and interaction masses. Their dimensionless costs
are uniform in the Gaussian width, the period, and the endpoint scale
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopBareStart_normalizedMass_le
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ Cs Cq : ℝ≥0∞, Cs ≠ ⊤ ∧ Cq ≠ ⊤ ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
        ∀ (M : ℕ) (ε ρ : ℝ), 0 < ε → 0 ≤ ρ → ∀ γ : ℝ≥0∞,
          referenceUV_uvNormScale (M : ℤ) *
            referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ (M : ℤ))
              (nativeUVC3TopSteinerInputMass L width hL (hpos hw) ⟨1, by norm_num⟩ M M
                κ (referenceUV_fermionFugacity ε (M : ℤ))) ≤
            ENNReal.ofReal (ρ/ε^2)*Cs + γ*ENNReal.ofReal (1/ε^4)*Cq := by
  classical
  obtain ⟨Cs,Cq,hbare⟩ := nativeUVC3TopBareStart_budgets
  obtain ⟨_,V,_,_,_,_,hcompact⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ
  refine ⟨Cs,(Cq : ℝ≥0∞)*ENNReal.ofReal V,ENNReal.coe_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,?_⟩
  intro width hw L _ hL hL₁ M ε ρ hε hρ γ
  let v := nativeUVTorusPotential L width hL (hpos hw)
  have hv := hcompact width hw L hL hL₁
  let a := referenceUV_fermionFugacity ε (M : ℤ)
  let s := referenceUV_uvNormScale (M : ℤ)
  let z := referenceUV_sourceFugacity ρ (M : ℤ)
  let W := nativeUVC3TopSteinerInputMass L width hL (hpos hw) ⟨1, by norm_num⟩ M M κ a
  obtain ⟨hsource,hquartic⟩ := hbare L width hL (hpos hw) κ hκ M hv.continuous hv.even
  have hs : W 0 1 2 ≤ ENNReal.ofReal (a^2)*Cs := by
    have hs' := hsource (finSumFinEquiv.symm ⟨0, by decide⟩)
    unfold W nativeUVC3TopSteinerInputMass
    rw [dif_pos (by decide : 2 ≤ 2 ∧ Even 2)]
    exact mul_le_mul' le_rfl hs'
  have hq : W 1 0 4 ≤ ENNReal.ofReal (a^4)*((Cq : ℝ≥0∞)*ENNReal.ofReal V) := by
    have hq' := hquartic (finSumFinEquiv.symm ⟨0, by decide⟩)
    rw [referenceUV_torusPotentialEdgeBudget_eq L κ v hv.continuous hv.even] at hq'
    unfold W nativeUVC3TopSteinerInputMass
    rw [dif_pos (by decide : 2 ≤ 4 ∧ Even 4)]
    exact mul_le_mul' le_rfl (hq'.trans (mul_le_mul' le_rfl hv.variation))
  have mass_zero (r q f : ℕ) (hs : (r,q,f) ≠ (0,1,2)) (hq : (r,q,f) ≠ (1,0,4)) :
      W r q f = 0 :=
    bareStartMass_eq_zero L width hL (hpos hw) M κ a hv.continuous r q f hs hq
  have hrow0 : (∑' (q : ℕ), ∑' (f : ℕ), γ^0*z^q*W 0 q f) = z*W 0 1 2 := by
    rw [tsum_eq_single 1, tsum_eq_single 2, pow_zero, one_mul, pow_one]
    · intro f hf
      rw [mass_zero 0 1 f (by simpa using hf) (by simp), mul_zero]
    · intro q hq
      have hz (f : ℕ) : W 0 q f = 0 :=
        mass_zero 0 q f (by simp [hq]) (by simp)
      simp [hz]
  have hrow1 : (∑' (q : ℕ), ∑' (f : ℕ), γ^1*z^q*W 1 q f) = γ*W 1 0 4 := by
    rw [tsum_eq_single 0, tsum_eq_single 4, pow_zero, mul_one, pow_one]
    · intro f hf
      rw [mass_zero 1 0 f (by simp) (by simpa using hf), mul_zero]
    · intro q hq
      have hz (f : ℕ) : W 1 q f = 0 :=
        mass_zero 1 q f (by simp) (by simp [hq])
      simp [hz]
  have hsum : referenceUV_uvJointMass γ z W = z*W 0 1 2 + γ*W 1 0 4 := by
    unfold referenceUV_uvJointMass
    rw [tsum_eq_sum (s := {0,1}), Finset.sum_pair (by decide), hrow0, hrow1]
    intro r hr
    have hr₀ : r ≠ 0 := fun he => hr (he ▸ by simp)
    have hr₁ : r ≠ 1 := fun he => hr (he ▸ by simp)
    have hz (q f : ℕ) : W r q f = 0 := mass_zero r q f (by simp [hr₀]) (by simp [hr₁])
    simp [hz]
  change s * referenceUV_uvJointMass γ z W ≤ _
  rw [hsum, mul_add]
  refine (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hs))
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hq))).trans_eq ?_
  obtain ⟨hfirst,hsecond⟩ := bareStart_fugacity_factors ε ρ hε hρ M
  rw [show s*(z*(ENNReal.ofReal (a^2)*Cs)) = (s*z*ENNReal.ofReal (a^2))*Cs by ac_rfl,
    show s*(γ*(ENNReal.ofReal (a^4)*((Cq : ℝ≥0∞)*ENNReal.ofReal V))) =
      γ*(s*ENNReal.ofReal (a^4))*((Cq : ℝ≥0∞)*ENNReal.ofReal V) by ac_rfl,
    hfirst, hsecond]

end TiltedIsing.Impl.Reference
