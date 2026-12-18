-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Compatible patch and activity pressure parameters -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

/-- The section Gram vectors can be traded against one another so that
their two endpoint prices fit the patch-pressure margins. -/
theorem uvPrincipalPatch_uTrade_scale
    {b₀ e₀ e₁ η : ℝ} (hb₀ : 0 ≤ b₀) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (hmargin : 4*b₀ < η)
    (hproduct : 3*e₀*e₁ ≤ (η/2-b₀)*(η/4-b₀)) :
    ∃ scale : ℝ, 0 < scale ∧ 3*e₀*scale ≤ η/2-b₀ ∧ e₁/scale ≤ η/4-b₀ := by
  let A : ℝ := η/2-b₀
  let C : ℝ := η/4-b₀
  have hA : 0 < A := by dsimp [A]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  by_cases he₁0 : e₁ = 0
  · by_cases he₀0 : e₀ = 0
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · simp [he₀0, A]
        linarith
      · simp [he₁0, C]
        linarith
    · have he₀pos : 0 < e₀ := lt_of_le_of_ne he₀ (Ne.symm he₀0)
      let scale : ℝ := A/(3*e₀)
      have hscale : 0 < scale := by dsimp [scale]; positivity
      refine ⟨scale, hscale, ?_, ?_⟩
      · dsimp [scale]
        change 3*e₀*(A/(3*e₀)) ≤ A
        calc
          3*e₀*(A/(3*e₀)) = A := by field_simp
          _ ≤ A := le_rfl
      · simp [he₁0, C]
        linarith
  · have he₁pos : 0 < e₁ := lt_of_le_of_ne he₁ (Ne.symm he₁0)
    let scale : ℝ := e₁/C
    have hscale : 0 < scale := by dsimp [scale]; positivity
    refine ⟨scale, hscale, ?_, ?_⟩
    · have hdiv : (3*e₀*e₁)/C ≤ A := (div_le_iff₀ hC).2 (by
        simpa [A, C] using hproduct)
      calc
        3*e₀*scale = (3*e₀*e₁)/C := by dsimp [scale]; ring
        _ ≤ A := hdiv
    · dsimp [scale]
      have heq : e₁/(e₁/C) = C := by field_simp [ne_of_gt he₁pos, ne_of_gt hC]
      rw [heq]

/-- A single η can satisfy both the rowwise patch price and the rooted
activity reserve. The lower threshold is chosen before the activity
cap; the strict gap leaves a positive margin for the u-trade. -/
theorem uvPrincipalPatch_activityEta_of_pressureGap
    {b₀ e₀ e₁ s₀ v rate : ℝ}
    (hb₀ : 0 ≤ b₀) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (hs₀ : 0 ≤ s₀) (hv : 0 < v)
    (hgap : 4*b₀ + Real.sqrt (24*e₀*e₁) < rate - (8*s₀*Real.exp 4 + 2*v)) :
    ∃ η : ℝ, 0 < η ∧ 4*b₀ < η ∧
      η + 8*s₀*Real.exp 4 + 2*v ≤ rate ∧
      3*e₀*e₁ ≤ (η/2-b₀)*(η/4-b₀) := by
  let lower := 4*b₀ + Real.sqrt (24*e₀*e₁)
  let upper := rate - (8*s₀*Real.exp 4 + 2*v)
  let η := (lower+upper)/2
  have hlow : lower < η := by dsimp [η]; linarith
  have hupp : η < upper := by dsimp [η]; linarith
  have hp : 0 ≤ e₀*e₁ := mul_nonneg he₀ he₁
  have hroot : 0 ≤ Real.sqrt (24*e₀*e₁) := Real.sqrt_nonneg _
  have hδ : Real.sqrt (24*e₀*e₁) ≤ η-4*b₀ := by
    dsimp [lower, η] at hlow ⊢
    linarith
  have hsq : (Real.sqrt (24*e₀*e₁))^2 = 24*(e₀*e₁) := by
    rw [Real.sq_sqrt (by nlinarith [hp])]
    ring
  have hδsq : 24*(e₀*e₁) ≤ (η-4*b₀)^2 := by
    have hdelta : 0 ≤ η-4*b₀ := le_trans hroot hδ
    have hmul := mul_le_mul hδ hδ hroot hdelta
    nlinarith [hmul, hsq]
  have hlowerUpper : lower < upper := by
    dsimp [lower, upper]
    exact hgap
  have hlower : 4*b₀ ≤ lower := by dsimp [lower]; nlinarith [hroot]
  have hmargin : 4*b₀ < η := by
    dsimp [η]
    linarith [hlow, hlower]
  have hreserve : η + 8*s₀*Real.exp 4 + 2*v ≤ rate := by
    dsimp [upper] at hupp
    linarith
  have hA : η/2-b₀ ≥ (η-4*b₀)/2 := by linarith
  have hC : η/4-b₀ = (η-4*b₀)/4 := by ring
  have hprod : 3*e₀*e₁ ≤ (η/2-b₀)*(η/4-b₀) := by
    have hdelta : 0 ≤ η-4*b₀ := by linarith
    have hbase : 3*(e₀*e₁) ≤ ((η-4*b₀)/2)*((η-4*b₀)/4) := by
      nlinarith [hδsq]
    rw [hC]
    calc
      3*e₀*e₁ = 3*(e₀*e₁) := by ring
      _ ≤ ((η-4*b₀)/2)*((η-4*b₀)/4) := hbase
      _ ≤ (η/2-b₀)*((η-4*b₀)/4) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
  refine ⟨η, ?_, hmargin, hreserve, hprod⟩
  linarith

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
