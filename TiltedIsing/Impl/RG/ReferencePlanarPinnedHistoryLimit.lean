-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTestedIncrementLimit
public import TiltedIsing.Impl.RG.ReferencePlanarTorusHistoryMass
import TiltedIsing.Impl.RG.ReferencePlanarTestedHistoryMass
import Mathlib.Tactic

/-! # Pointwise planar limit of the normalized torus history readout -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem exp_sqrt_side_tendsto_zero
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    Tendsto (fun k => Real.exp (-c * √(s * L k))) atTop (𝓝 0) := by
  have h := Real.tendsto_sqrt_atTop.comp (hL.const_mul_atTop hs)
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop hc)).congr
    (fun k => by simp only [Function.comp_apply, neg_mul])

private theorem marked_side_product_tendsto_zero
    {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (s c a b : ℝ) (hs : 0 < s) (hc : 0 < c) :
    Tendsto (fun k => ∑ l : I, ∏ i : I, if i = l then
      ENNReal.ofReal (a * Real.exp (-c * √(s * L k))) else ENNReal.ofReal b) atTop (𝓝 0) := by
  have hm := ENNReal.tendsto_ofReal ((exp_sqrt_side_tendsto_zero L hL s c hs hc).const_mul a)
  simp only [mul_zero, ENNReal.ofReal_zero] at hm
  have hp (l : I) : Tendsto (fun k => ∏ i : I, if i = l then
      ENNReal.ofReal (a * Real.exp (-c * √(s * L k))) else ENNReal.ofReal b) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_finsetProd_of_ne_top (a := fun i : I =>
      if i = l then 0 else ENNReal.ofReal b) Finset.univ
      (f := fun i k => if i = l then ENNReal.ofReal (a * Real.exp (-c * √(s * L k)))
        else ENNReal.ofReal b)
      (fun i _ => by
        by_cases hi : i = l
        · simpa only [if_pos hi] using hm
        · simpa only [if_neg hi] using (tendsto_const_nhds (f := atTop (α := ℕ))
            (x := ENNReal.ofReal b)))
      (fun i _ => by by_cases hi : i = l <;> simp [hi])
    have hzero : (∏ i : I, if i = l then (0 : ℝ≥0∞) else ENNReal.ofReal b) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (if_pos rfl)
    rwa [hzero] at h
  have hsum := tendsto_finsetSum Finset.univ (fun l _ => hp l)
  rwa [Finset.sum_const_zero] at hsum

set_option backward.isDefEq.respectTransparency false in
/-- For each fixed set of incoming positions, the pinned torus history
converges to the actual planar BBF history tested on a fixed signed chart.
The torus side eventually lies above the stopping scale for the fixed shell. -/
theorem referencePlanar_torusHistory_pinned_tendsto
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (M : ℕ) (h : ℤ) (hh : h ≤ M) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (hOwner : ∀ i, a.owner i = (pick i).1)
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (L₀ : ℝ) [Fact (0 < L₀)] (L : ℕ → ℝ) [hPos : ∀ k, Fact (0 < L k)]
    (hL : Tendsto L atTop atTop)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K)
    (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (root : Fin (r+1)) :
    let I := {i : Fin (r+1) // i ≠ root}
    let G y := referenceUV_liftSign (referenceUV_wrapImages L₀ j y) * F (referenceUV_wrapReanchor L₀ j y)
    let ZT (k : ℕ) (z : I → ReferenceUVSquareTorus (L k)) (i : Fin (r+1)) :=
      referenceUV_squareCellLift (L k) (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let ZP (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    Tendsto (fun k => ∫ z, referencePlanar_torusHistoryTest a e u H.1.val H.2.val (L k) (hPos k).out
      M (h-1) 1 χ ψ f g pick src j G (fun i l => pos i l + ZT k z i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus (L k))))) atTop
      (𝓝 (∫ z, referencePlanar_planarHistoryTest a e u H.1.val H.2.val L₀ h χ ψ f g pick src j F
        (fun i l => pos i l + ZP z i) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))) := by
  classical
  intro I G ZT ZP
  let P (k : ℕ) := ∫ z, referencePlanar_planarHistoryTest a e u H.1.val H.2.val (L k) h χ ψ f g
    pick src j G (fun i l => pos i l + ZP z i) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  let T (k : ℕ) := ∫ z, referencePlanar_torusHistoryTest a e u H.1.val H.2.val (L k) (hPos k).out M
    (h-1) 1 χ ψ f g pick src j G (fun i l => pos i l + ZT k z i)
    ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus (L k))))
  have hP := referencePlanar_planarHistoryTest_doubleWrap_tendsto a e u H h χ ψ f g pick hOwner
    src j L₀ L hL F hF K hFb pos root
  change Tendsto P atTop _ at hP
  suffices hdiff : Tendsto (fun k => T k - P k) atTop (𝓝 0) by
    simpa only [zero_add, sub_add_cancel] using hdiff.add hP
  have hG : Measurable G :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable L₀ j)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable L₀ j))
  have hsign (A : (Fin n ⊕ Fin q') → ℤ × ℤ) : ‖referenceUV_liftSign A‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm A)
  have hGb (x : (Fin n ⊕ Fin q') → ℝ × ℝ) : ‖G x‖ ≤ K := by
    dsimp only [G]
    rw [norm_mul, hsign, one_mul]
    exact hFb _
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    _, _, hc₁, _, _, _, _, hc₂, _, _, hc₃, hκ₀, hmass⟩ :=
    referencePlanar_testedShellHistory_mass_le_of_weight 1 zero_lt_one
  let s := (2 : ℝ)^h
  have hs : 0 < s := by unfold s; positivity
  let v (i : Fin (q+q+n)) := pos (pick i).1 (.inl (pick i).2)
  let out := Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i)) (fun i => pos (src i).1 (.inr (src i).2))
  let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
  let m := q - H.1.val.toList.length
  let blocks := ∑ x, √(s * Metric.diam (Set.range (fun i => v ((a.words x).get i))))
  let ρ := ENNReal.ofReal ((4 / 5 : ℝ)^m)
  let E₁ k := ENNReal.ofReal (A * (B*s)^m) *
    (∑ l : I, ∏ i : I, if i = l then
      ENNReal.ofReal ((C₁ * (2 : ℝ)^(-h)) * Real.exp (-c₁ * √(s * L k)))
      else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h)))
  let E₂ k := ENNReal.ofReal A *
    (ENNReal.ofReal ((C₂*s)^m * (K₂ * Real.exp (-c₂ * √(s*(L k/4))) *
      Real.exp (c₂*blocks))) * ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)))
  let E₃ k := ENNReal.ofReal (K * (B₃*s)^m * A) *
    ∑ l : I, ∏ i : I, if i = l then
      ENNReal.ofReal ((C₃ * (2 : ℝ)^(-h)) * Real.exp (-c₃ * √(s * (L k/2))))
      else ENNReal.ofReal (C₃ * (2 : ℝ)^(-h))
  have hdecay (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
      Tendsto (fun k => Real.exp (-c * √(s * (L k / b)))) atTop (𝓝 0) := by
    have hscale (k : ℕ) : (s / b) * L k = s * (L k / b) := by ring
    simpa only [hscale] using exp_sqrt_side_tendsto_zero L hL (s / b) c (div_pos hs hb) hc
  have hedge₁ : Tendsto E₁ atTop (𝓝 0) := by
    simpa only [E₁, mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (A * (B*s)^m))
        (marked_side_product_tendsto_zero (I := I) L hL s c₁
          (C₁ * (2 : ℝ)^(-h)) (B₁ * (2 : ℝ)^(-h)) hs hc₁) (Or.inr ENNReal.ofReal_ne_top)
  have hedge₂ : Tendsto E₂ atTop (𝓝 0) := by
    have hl := (((hdecay 4 c₂ (by norm_num) hc₂).const_mul K₂).mul_const
      (Real.exp (c₂*blocks))).const_mul ((C₂*s)^m)
    simp only [mul_zero, zero_mul] at hl
    have hl' := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hl)
      (b := ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h))) (Or.inr
        (ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)))
    have h₂ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) hl' (Or.inr ENNReal.ofReal_ne_top)
    simp only [ENNReal.ofReal_zero, zero_mul, mul_zero] at h₂
    exact h₂
  have hedge₃ : Tendsto E₃ atTop (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (K * (B₃*s)^m * A))
      (marked_side_product_tendsto_zero (I := I) L hL (s/2) c₃
        (C₃ * (2 : ℝ)^(-h)) (C₃ * (2 : ℝ)^(-h)) (by positivity) hc₃) (Or.inr ENNReal.ofReal_ne_top)
    have hscale (k : ℕ) : (s / 2) * L k = s * (L k / 2) := by ring
    simp only [hscale, mul_zero] at hl
    exact hl
  have hlim : Tendsto (fun k => ENNReal.ofReal K * (E₁ k + E₂ k) + E₃ k) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (hedge₁.add hedge₂)
        (Or.inr ENNReal.ofReal_ne_top)).add hedge₃)
  have hscaled : Tendsto (fun k => ρ * ‖T k - P k‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (1/s)] with k hk₁ hk₂
    have hstop : 1 ≤ L k * s := (div_le_iff₀ hs).mp hk₂
    have hcmp := hmass (L k) (hPos k).out M h hk₁ hh hstop 0 le_rfl hκ₀.le
      (degree := m) a ha hn e u H χ ψ v j out (fun i => (src i).1) G hG root 0 K hK le_rfl
    have hb := hcmp (fun z => by
      rw [norm_mul, hsign, one_mul]
      apply (hGb _).trans
      refine le_mul_of_one_le_right hK ?_
      refine Finset.one_le_prod₀ fun _ _ => ?_
      simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
      exact one_le_pow₀ (le_add_of_nonneg_right dist_nonneg))
    have hsplit' (Z : Fin (r+1) → ℝ × ℝ) :
        (fun i => out i + Z (Sum.elim
          (fun i : Fin n => (pick (Fin.natAdd (q+q) i)).1) (fun i : Fin q' => (src i).1) i)) =
          Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i) + Z (pick (Fin.natAdd (q+q) i)).1)
            (fun i : Fin q' => pos (src i).1 (.inr (src i).2) + Z (src i).1) := by
      funext i
      cases i <;> rfl
    have hZP (z : I → ℝ × ℝ) (i : Fin (r+1)) :
        (if hi : i ≠ root then z ⟨i, hi⟩ else referenceUV_squareCellLift (L k) 0) = ZP z i := by
      rw [referenceUV_squareCellLift_zero]
    dsimp only at hb
    simp only [GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex, hOwner] at hb
    have hsplitT (z : I → ReferenceUVSquareTorus (L k)) := hsplit' (ZT k z)
    have hsplitP (z : I → ℝ × ℝ) := hsplit'
      (fun i => if hi : i ≠ root then z ⟨i, hi⟩ else referenceUV_squareCellLift (L k) 0)
    simp only [ZT] at hsplitT
    simp_rw [hsplitT, hsplitP] at hb
    simp_rw [hZP] at hb
    simpa only [T, P, ρ, E₁, E₂, E₃, referencePlanar_torusHistoryTest,
      referencePlanar_planarHistoryTest, ZT, v] using hb
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  have hρp : ρ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hρf : ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hi : ρ⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hρp
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hρp hρf, one_mul, mul_zero] using
    ENNReal.Tendsto.const_mul (a := ρ⁻¹) hscaled (Or.inr hi)

end TiltedIsing.Impl.RG
