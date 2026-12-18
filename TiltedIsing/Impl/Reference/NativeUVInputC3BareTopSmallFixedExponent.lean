-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopBoundaryFixedExponent
import Mathlib.Tactic

/-! # Choice of positive fugacities for the compact-width partial top -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem partialTop_chooseRadii
    (a b s u d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (hu : 0 ≤ u) (hd : 0 < d) :
    ∃ η > 0, ∀ γ ρ : ℝ, 0 ≤ γ → γ ≤ η → 0 ≤ ρ → ρ ≤ η →
      ENNReal.ofReal (γ*a) ≤ 1/2 ∧ ENNReal.ofReal (ρ*b) ≤ 1/2 ∧
      ENNReal.ofReal (ρ*s+γ*u+4*((γ*a)^2+(γ*a)*(ρ*b)+(ρ*b)^2)) ≤ ENNReal.ofReal d := by
  let P (z : ℝ) := z*s+z*u+4*((z*a)^2+(z*a)*(z*b)+(z*b)^2)+z*a+z*b
  have hcont : Continuous P := by unfold P; fun_prop
  have hzero : P 0 = 0 := by simp [P]
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt : ContinuousAt P 0)
    (min d (1/2)) (lt_min hd (by norm_num))
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro γ ρ hγ hγη hρ hρη
  let z := δ/2
  have hz : 0 ≤ z := (half_pos hδ).le
  have hp : P z < min d (1/2) := by
    have he : dist z 0 < δ := by
      rw [dist_zero_right, Real.norm_of_nonneg hz]
      dsimp [z]
      linarith
    have hp := hsmall he
    rw [hzero, dist_zero_right, Real.norm_of_nonneg (by unfold P; positivity)] at hp
    exact hp
  have hγa : γ*a ≤ z*a := mul_le_mul_of_nonneg_right hγη ha
  have hρb : ρ*b ≤ z*b := mul_le_mul_of_nonneg_right hρη hb
  have hn : 0 ≤ z*s+z*u+4*((z*a)^2+(z*a)*(z*b)+(z*b)^2) := by positivity
  have h₁ : γ*a ≤ P z := hγa.trans (by unfold P; linarith [hn, mul_nonneg hz hb])
  have h₂ : ρ*b ≤ P z := hρb.trans (by unfold P; linarith [hn, mul_nonneg hz ha])
  have h₃ : ρ*s+γ*u+4*((γ*a)^2+(γ*a)*(ρ*b)+(ρ*b)^2) ≤ P z := by
    calc
      _ ≤ z*s+z*u+4*((z*a)^2+(z*a)*(z*b)+(z*b)^2) := by
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hρη hs) (mul_le_mul_of_nonneg_right hγη hu))
          (mul_le_mul_of_nonneg_left (add_le_add
            (add_le_add (pow_le_pow_left₀ (by positivity) hγa _)
              (mul_le_mul hγa hρb (by positivity) (by positivity)))
            (pow_le_pow_left₀ (by positivity) hρb _)) (by norm_num))
      _ ≤ P z := by unfold P; linarith [mul_nonneg hz ha, mul_nonneg hz hb]
  have hh : ENNReal.ofReal (1/2) = 1/2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
    norm_num
  exact ⟨(ENNReal.ofReal_le_ofReal (h₁.trans (hp.le.trans (min_le_right _ _)))).trans_eq hh,
    (ENNReal.ofReal_le_ofReal (h₂.trans (hp.le.trans (min_le_right _ _)))).trans_eq hh,
    ENNReal.ofReal_le_ofReal (h₃.trans (hp.le.trans (min_le_left _ _)))⟩

/-- For any prescribed degree weight and positive starting budget,
sufficiently small source and coupling fugacities make the exact
transported start fit that budget. The four-source cap is chosen before
the width, period, dilation and scale. -/
theorem nativeUVC3Top_smallBoundaries_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (κ : ℝ) (hκ : 0 < κ)
    (hf : κ ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (ht : κ ≤ (nativeUVC3TopShellEdgeMass_le true).choose) :
    ∃ K₄ : ℝ≥0∞, K₄ ≠ ⊤ ∧
      ∀ ε d : ℝ, 0 < ε → 0 < d → ∃ η > 0,
        ∀ γ ρ : ℝ, 0 ≤ γ → γ ≤ η → 0 ≤ ρ → ρ ≤ η →
        ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
          1 ≤ L → ∀ (top : NativeUVC3TopDilation) (M : ℕ),
          (referenceUV_uvNormScale (M : ℤ) *
            referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ (M : ℤ))
              (nativeUVC3TopSteinerInputMass L width hL (hpos hw) top M M κ
                (referenceUV_fermionFugacity ε (M : ℤ))) ≤ ENNReal.ofReal d) ∧
          (∀ j : Fin 4, referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) (fun r χ α =>
                nativeUVC3TopCoefficient L width hL (hpos hw) top M M r χ α (.inr j)) ≤
              referenceUV_uvNormScale (M : ℤ)*K₄) := by
  obtain ⟨C,V,hC,hV,Cs,Cq,hCs,hCq,H⟩ := nativeUVC3Top_boundaries_le_on_compact_of_exponent K hK hpos κ hκ hf ht
  let D := max 1 (C/1700)
  let B₀ := 4*Real.sqrt 1700
  let K₄ := 2*(ENNReal.ofReal (2*D*B₀^2))^4
  have hK₄ : K₄ ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  refine ⟨K₄,hK₄,?_⟩
  intro ε d hε hd
  let B := ε⁻¹+B₀
  let a := D*V*B^4
  let b := 2*D*B^2
  let s := Cs.toReal/ε^2
  let u := Cq.toReal/ε^4
  have ha : 0 ≤ a := by unfold a D B B₀; positivity
  have hb : 0 ≤ b := by unfold b D B B₀; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨η,hη,hsmall⟩ := partialTop_chooseRadii a b s u d ha hb hs hu hd
  refine ⟨η,hη,?_⟩
  intro γ ρ hγ hγη hρ hρη width hw L _ hL hside top M
  obtain ⟨hx,hy,hbudget⟩ := hsmall γ ρ hγ hγη hρ hρη
  obtain ⟨hposDegree,hfour⟩ := H ε γ ρ hε hγ hρ hx hy width hw L hL hside top M
  refine ⟨hposDegree.trans ?_, hfour⟩
  have hS : ENNReal.ofReal (ρ*s) = ENNReal.ofReal (ρ/ε^2)*Cs := by
    rw [show ρ*s = (ρ/ε^2)*Cs.toReal by unfold s; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hCs]
  have hQ : ENNReal.ofReal (γ*u) = ENNReal.ofReal γ*ENNReal.ofReal (1/ε^4)*Cq := by
    rw [show γ*u = (γ*(1/ε^4))*Cq.toReal by unfold u; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hγ, ENNReal.ofReal_toReal hCq]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    hS, hQ, ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity : 0 ≤ γ*a),
    ENNReal.ofReal_pow (by positivity : 0 ≤ ρ*b), ENNReal.ofReal_mul (by positivity : 0 ≤ γ*a)] at hbudget
  have hfour : ENNReal.ofReal 4 = 4 := by norm_num
  simpa only [hfour] using hbudget

end TiltedIsing.Impl.Reference
