-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerScaledPatchRow
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPinnedRows
import Mathlib.Tactic

/-! # Pinned scaled Taylor sampler defects -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The scaled pointwise sampler defect can be summed with a pin in either
an original support or the sampled output. The input activity includes the
patch diameter and displacement-moment factors. -/
theorem TaylorReplacement.sum_pinned_scaled_defect_le
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∃ B : ℝ, 0 < B ∧
      ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ,
        1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ {I : Type} [Fintype I] (support : I → Finset (Fin N × Fin N))
        (anchor : I → Fin N × Fin N), (∀ i, anchor i ∈ support i) →
        ∀ (activity : I → ℝ), (∀ i, 0 ≤ activity i) → ∀ δ : ℝ,
        (∀ g, (∑ i ∈ Finset.univ.filter (fun i => g ∈ support i), activity i) ≤ δ) →
        ∀ (y : I → ℝ × ℝ) (X : I → Set (AddCircle (L / (2 : ℝ)^k) ×
          AddCircle (L / (2 : ℝ)^k))) (R : I → TaylorReplacement)
          (plus : I → Bool) (r : I → ℕ),
        (∀ i, Bornology.IsBounded (X i)) →
        (∀ i, taylorTorusPoint (L / (2 : ℝ)^k)
          (samplePoint (L / (2 : ℝ)^k) N (anchor i)) ∈ X i) →
        (∀ i, taylorTorusPoint (L / (2 : ℝ)^k) (y i) ∈ X i) →
        (∀ i, r i ≤ 2) → ∀ g,
        let ℓ := L / (2 : ℝ)^k
        let x := fun i => samplePoint ℓ N (anchor i)
        let d := fun i => nearestTaylorDisplacement ℓ (y i - x i)
        (∑ i, ∑ j, if g ∈ support i ∨ j = g then
          activity i * (Real.exp (κ * Real.sqrt (Metric.diam (X i))))⁻¹ *
          (‖d i‖ / 2)^r i * Real.exp (κ * Real.sqrt
            (Metric.diam (insert (taylorTorusPoint ℓ (samplePoint ℓ N j)) (X i)) / 2)) *
          ‖(R i).row c0 L N k (plus i) ((2 : ℝ)^k • x i) ((2 : ℝ)^k • d i) j -
            (((ℓ / N)^2 : ℝ) : ℂ) * (R i).signedPlanarAverage c0 ℓ
              (if plus i then x i - samplePoint ℓ N j else samplePoint ℓ N j - x i)
              (if plus i then d i else -d i)‖ else 0) ≤ δ * (B / ℓ^2) := by
  classical
  obtain ⟨κmax, hmax, hp⟩ := TaylorReplacement.norm_scaled_oriented_patchRow_defect_le c0 hc
  refine ⟨κmax, hmax, ?_⟩
  intro κ hκ
  obtain ⟨K, hK, hp⟩ := hp κ hκ
  obtain ⟨C, hC, hpin⟩ := sum_pinned_taylorAnchorKernel_le (a := κ / 32)
    (by linarith [hκ.1]) hH
  refine ⟨K * C, by positivity, ?_⟩
  intro L hL N hN k hℓ hm I _ support anchor ha activity hact δ hinput y X R plus r hX hx hy hr g
  dsimp only
  let ℓ := L / (2 : ℝ)^k
  have hℓpos : 0 < ℓ := by positivity
  let cost (i : I) (j : Fin N × Fin N) :=
    activity i * (Real.exp (κ * Real.sqrt (Metric.diam (X i))))⁻¹ *
    (‖nearestTaylorDisplacement ℓ (y i - samplePoint ℓ N (anchor i))‖ / 2)^r i *
    Real.exp (κ * Real.sqrt (Metric.diam (insert (taylorTorusPoint ℓ (samplePoint ℓ N j)) (X i)) / 2)) *
    ‖(R i).row c0 L N k (plus i) ((2 : ℝ)^k • samplePoint ℓ N (anchor i))
      ((2 : ℝ)^k • nearestTaylorDisplacement ℓ (y i - samplePoint ℓ N (anchor i))) j -
      (((ℓ / N)^2 : ℝ) : ℂ) * (R i).signedPlanarAverage c0 ℓ
        (if plus i then samplePoint ℓ N (anchor i) - samplePoint ℓ N j else samplePoint ℓ N j - samplePoint ℓ N (anchor i))
        (if plus i then nearestTaylorDisplacement ℓ (y i - samplePoint ℓ N (anchor i)) else -nearestTaylorDisplacement ℓ (y i - samplePoint ℓ N (anchor i)))‖
  have hpoint (i : I) (j : Fin N × Fin N) : cost i j ≤
      (activity i * (K / ℓ^2)) * taylorAnchorKernel (κ / 32) ℓ N (samplePoint ℓ N (anchor i)) j := by
    have hh := hp hL hN k hℓ (samplePoint ℓ N (anchor i)) (y i) j (X i) (hX i) (hx i) (hy i) (R i) (plus i) (r i) (hr i)
    dsimp only at hh
    have he : Real.exp (-(κ / 16) * Real.sqrt
        (dist (taylorTorusPoint ℓ (samplePoint ℓ N (anchor i))) (taylorTorusPoint ℓ (samplePoint ℓ N j)) / 2)) ≤
        Real.exp (-(κ / 32) * Real.sqrt (quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N (anchor i)))) := by
      rw [dist_taylorTorusPoint hℓpos]
      apply Real.exp_le_exp.mpr
      have hz : 0 ≤ quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N (anchor i)) := by
        unfold quotientRadius
        exact (circDist_nonneg _ _).trans (le_max_left ..)
      have hs : Real.sqrt (quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N (anchor i))) ≤
          2 * Real.sqrt (quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N (anchor i)) / 2) := by
        have h1 := Real.sq_sqrt hz
        have h2 := Real.sq_sqrt (show 0 ≤ quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N (anchor i)) / 2 by positivity)
        nlinarith [Real.sqrt_nonneg (quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N (anchor i))), Real.sqrt_nonneg (quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N (anchor i)) / 2)]
      nlinarith [hκ.1]
    have hrpow : (1 / 2 : ℝ)^r i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hexp : Real.exp (κ * Real.sqrt (Metric.diam (X i))) ≠ 0 := ne_of_gt (Real.exp_pos _)
    unfold cost taylorAnchorKernel
    have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (hact i) (inv_nonneg.mpr (Real.exp_pos (κ * Real.sqrt (Metric.diam (X i)))).le))
    have hm : 0 ≤ activity i * (ℓ / N)^2 * (K / ℓ^2) :=
      mul_nonneg (mul_nonneg (hact i) (sq_nonneg (ℓ / N))) (div_nonneg hK.le (sq_nonneg ℓ))
    calc
      _ ≤ (activity i * (ℓ / N)^2 * (K / ℓ^2)) * (1 / 2 : ℝ)^r i *
          Real.exp (-(κ / 16) * Real.sqrt (dist (taylorTorusPoint ℓ (samplePoint ℓ N (anchor i))) (taylorTorusPoint ℓ (samplePoint ℓ N j)) / 2)) := by
        convert hh' using 1 <;> dsimp only [ℓ] <;> field_simp <;> ring
      _ ≤ (activity i * (ℓ / N)^2 * (K / ℓ^2)) *
          Real.exp (-(κ / 16) * Real.sqrt (dist (taylorTorusPoint ℓ (samplePoint ℓ N (anchor i))) (taylorTorusPoint ℓ (samplePoint ℓ N j)) / 2)) := by
        nlinarith [mul_nonneg hm (Real.exp_pos (-(κ / 16) * Real.sqrt (dist (taylorTorusPoint ℓ (samplePoint ℓ N (anchor i))) (taylorTorusPoint ℓ (samplePoint ℓ N j)) / 2))).le,
          mul_nonneg (mul_nonneg hm (Real.exp_pos (-(κ / 16) * Real.sqrt (dist (taylorTorusPoint ℓ (samplePoint ℓ N (anchor i))) (taylorTorusPoint ℓ (samplePoint ℓ N j)) / 2))).le) (sub_nonneg.mpr hrpow)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left he hm
        convert h using 1 <;> ring

  have hδ : 0 ≤ δ := (Finset.sum_nonneg fun i _ => hact i).trans (hinput g)
  have hsum := hpin hℓpos hN hm support anchor ha (fun i => activity i * (K / ℓ^2))
    (fun i => mul_nonneg (hact i) (by positivity)) cost (δ * (K / ℓ^2))
    (fun z => by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hinput z) (by positivity)) hpoint g
  change (∑ i, ∑ j, if g ∈ support i ∨ j = g then cost i j else 0) ≤ _
  calc
    _ ≤ (δ * (K / ℓ^2)) * C := hsum
    _ = δ * (K * C / ℓ^2) := by ring

end TiltedIsing.Impl.Reference.GMT20Parameters
