-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopSeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertex
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import Mathlib.Tactic

/-! # Uniform starting bounds at the actual transported C.3 upper cutoff -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem partialTop_splitJointMass (γ ζ : ℝ≥0∞) (W : ℕ → ℕ → ℕ → ℝ≥0∞)
    (hz : ∀ f, W 0 0 f = 0) :
    referenceUV_uvJointMass γ ζ W =
      referenceUV_uvJointMass γ ζ (fun r q f => if r+q = 1 then W r q f else 0) +
      referenceUV_uvJointMass γ ζ (fun r q f => if 2 ≤ r+q then W r q f else 0) := by
  unfold referenceUV_uvJointMass
  simp_rw [← ENNReal.tsum_add, ← mul_add]
  apply tsum_congr
  intro r
  apply tsum_congr
  intro q
  apply tsum_congr
  intro f
  congr 1
  by_cases hone : r+q = 1
  · have htwo : ¬ 2 ≤ r+q := by omega
    simp only [ite_eq_left hone, ite_eq_right htwo, add_zero]
  · by_cases htwo : 2 ≤ r+q
    · simp [hone, htwo]
    · have hr : r = 0 := by omega
      have hq : q = 0 := by omega
      simp [hr, hq, hz]

private theorem partialTop_fugacity (ε : ℝ) (M : ℕ) :
    referenceUV_fermionFugacity ε (M : ℤ) = ε⁻¹ * Real.sqrt ((2 : ℝ)^M) := by
  unfold referenceUV_fermionFugacity
  rw [zpow_natCast, div_eq_inv_mul]

/-- The transported partial top has a uniform positive-degree starting
budget consisting of the two literal one-vertex costs and a quadratic
geometric bound for the connected terms. The four-source starting
budget carries its own engineering factor. All bounds are uniform
over the compact width interval and every admissible top dilation. -/
theorem nativeUVC3Top_boundaries_le_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (κ : ℝ) (hκ : 0 < κ)
    (hκf : κ ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (hκt : κ ≤ (nativeUVC3TopShellEdgeMass_le true).choose) :
    ∃ C V : ℝ, 0 < C ∧ 0 ≤ V ∧
      ∃ Cs Cq : ℝ≥0∞, Cs ≠ ⊤ ∧ Cq ≠ ⊤ ∧
      ∀ (ε γ ρ : ℝ), 0 < ε → 0 ≤ γ → 0 ≤ ρ →
        let B := ε⁻¹+4*Real.sqrt 1700
        let B₀ := 4*Real.sqrt 1700
        let D := max 1 (C/1700)
        let x := ENNReal.ofReal (γ*(D*V*B^4))
        let y := ENNReal.ofReal (ρ*(2*D*B^2))
        x ≤ 1/2 → y ≤ 1/2 →
        ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
          1 ≤ L → ∀ (top : NativeUVC3TopDilation) (M : ℕ),
          (referenceUV_uvNormScale (M : ℤ) *
            referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ (M : ℤ))
              (nativeUVC3TopSteinerInputMass L width hL (hpos hw) top M M κ
                (referenceUV_fermionFugacity ε (M : ℤ))) ≤
              ENNReal.ofReal (ρ/ε^2)*Cs + ENNReal.ofReal γ*ENNReal.ofReal (1/ε^4)*Cq +
                4*(x^2+x*y+y^2)) ∧
          (∀ j : Fin 4, referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) (fun r χ α =>
                nativeUVC3TopCoefficient L width hL (hpos hw) top M M r χ α (.inr j)) ≤
              referenceUV_uvNormScale (M : ℤ)*(2*(ENNReal.ofReal (2*D*B₀^2))^4)) := by
  classical
  obtain ⟨Cf,_,hCf,hf⟩ := (nativeUVC3TopShellEdgeMass_le false).choose_spec
  obtain ⟨Ct,_,hCt,ht⟩ := (nativeUVC3TopShellEdgeMass_le true).choose_spec
  let C := max Cf Ct
  have hC : 0 < C := hCf.trans_le (le_max_left _ _)
  obtain ⟨_,V,_,_,hV,_,hpot⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  obtain ⟨Cs,Cq,hCs,hCq,hbare⟩ := nativeUVC3TopBareStart_normalizedMass_le K hK hpos κ hκ.le
  refine ⟨C,V,hC,hV,Cs,Cq,hCs,hCq,?_⟩
  intro ε γ ρ hε hγ hρ B B₀ D x y hx hy width hw L _ hL hside top M
  let t : ℝ := 2^M
  have hline (ω : Bool) :
      (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal (C*t⁻¹) := by
    have hb {a : ℝ} (ha : a ≤ C) :
        ENNReal.ofReal (a * ((2 : ℝ)^(M+1))⁻¹) ≤ ENNReal.ofReal (C*t⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀
        (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ M))) hC.le
    cases ω
    · exact (hf L hL top M κ hside hκf).trans (hb (le_max_left _ _))
    · exact (ht L hL top M κ hside hκt).trans (hb (le_max_right _ _))
  have hp := hpot width hw L hL hside
  constructor
  · let W := nativeUVC3TopSteinerInputMass L width hL (hpos hw) top M M κ
          (referenceUV_fermionFugacity ε (M : ℤ))
    let ζ := referenceUV_sourceFugacity ρ (M : ℤ)
    let G := ENNReal.ofReal γ
    let σ := referenceUV_uvNormScale (M : ℤ)
    have hz (f : ℕ) : W 0 0 f = 0 := by
      unfold W nativeUVC3TopSteinerInputMass
      split_ifs with hf
      swap
      · rfl
      simp only [nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt
        (by omega : 4*0+2*0 < f) L width hL (hpos hw) top M M, VectorMeasure.variation_zero,
        lintegral_zero_measure, Finset.sum_const_zero, mul_zero]
    have hmulti := nativeUVC3Top_connectedJointMass_le L width hL hside (hpos hw) top M
      κ C ε⁻¹ V γ ρ hκ.le hC.le (by positivity) hV hγ hρ
      hp.continuous hp.even hp.variation hline hx hy
    change σ*referenceUV_uvJointMass G ζ W ≤ _
    rw [partialTop_splitJointMass G ζ W hz, mul_add]
    apply add_le_add
    · unfold W
      rw [nativeUVC3Top_singleVertexJointMass_eq_bare L width hL (hpos hw) hp.continuous]
      exact hbare width hw L hL hside M ε ρ hε hρ G
    · simpa only [W,G,ζ,σ,partialTop_fugacity] using hmulti
  · intro j
    have hx₀ : ENNReal.ofReal (γ*(D*V*B₀^4)) ≤ 1/2 := by
      refine le_trans ?_ hx
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by dsimp [B₀,B]; exact le_add_of_nonneg_left (by positivity) : B₀ ≤ B) 4) (by dsimp [D]; positivity)) hγ)
    exact nativeUVC3Top_fourSourceSeries_le L width hL hside (hpos hw) top M j κ C V γ
      hκ.le hC.le hV hγ hp.continuous hp.even hp.variation hline hx₀

end TiltedIsing.Impl.Reference
