-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumCovarianceParent

import Mathlib.Tactic

/-! # Endpoint leg prices of the fresh scalar line mark -/

public section

open TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

/-- Divide the actual paired line difference by the endpoint jet and
sine prices. The quotients still have both pivot bounds with one
activity factor, also when an endpoint price vanishes. -/
theorem packet9_relativePairedParentRow_removeLegCosts
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ κWide c₁ cΓ M d θ : ℝ}
    (hκ : κ ≤ θ * κWide) (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M d)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root})
    (α β : Option (Fin 2)) (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let l := jetKernelOneStepRelativeOccurrence a pivot y b
    let m := jetKernelOneStepRelativeOccurrence a pivot y w
    let p := item5CenteredLegCost (M * s) s α l.1
    let q := item5CenteredLegCost (M * s) s β m.1
    let activity := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
    let row t :=
      let E := jetKernelOneStepParentEndpoints a h root pivot y v t
      ‖sineWickCovariance (Y.toPrimitive.paired j).value α β E.1 E.2 -
        sineWickCovariance (X.toPrimitive.paired j).value α β E.1 E.2‖ *
        jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2)
    let row' t := row t / (p * q)
    (∀ t, 0 ≤ row' t ∧ row t = (p * q) * row' t) ∧
      (Summable row' ∧ (∑' t, row' t) ≤ activity * (c₁ / s)) ∧
      ∀ t, row' t ≤ activity * ((cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) := by
  intro s b w l m p q activity row row'
  obtain ⟨⟨hsum, htotal⟩, hpoint⟩ :=
    packet9_relativePairedParentRow_mixedBounds X Y j hκ hWide hθ hθ' h₁ hΓ hM hd hX hXY
      a h root pivot y v α β haxes
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hc (a : Option (Fin 2)) (l : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s a l := by
    cases a <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hpq : 0 ≤ p * q := mul_nonneg (hc α l.1) (hc β m.1)
  have hactivity : 0 ≤ activity := by unfold activity; positivity
  have hrow (t : Pt) : 0 ≤ row t := by
    dsimp only [row, jetKernelOneStepLineWeight]
    positivity
  let P := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
  have hbound (t : Pt) : row t ≤ (activity * P) * (p * q) := by
    refine (hpoint t).trans_eq ?_
    change activity * (((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ) = _
    rw [mul_assoc (cΓ * s), mul_assoc (c₁ / s), Real.mul_rpow (by positivity) hpq,
      Real.mul_rpow (by positivity) hpq, mul_mul_mul_comm,
      ← Real.rpow_add_of_nonneg hpq (sub_nonneg.mpr hθ') hθ, sub_add_cancel, Real.rpow_one]
    exact (mul_assoc _ _ _).symm
  by_cases hz : p * q = 0
  · have hzero (t : Pt) : row t = 0 :=
      le_antisymm (by simpa only [hz, mul_zero] using hbound t) (hrow t)
    have hzero' (t : Pt) : row' t = 0 := by simp [row', hz]
    refine ⟨fun t => by simp [hzero t, hzero' t], ⟨hsum.div_const _, ?_⟩, fun t => ?_⟩
    · simp only [hzero', tsum_zero]
      positivity
    · rw [hzero']
      positivity
  · have hpos := lt_of_le_of_ne hpq (Ne.symm hz)
    refine ⟨fun t => ⟨div_nonneg (hrow t) hpq, ?_⟩, ⟨hsum.div_const _, ?_⟩, ?_⟩
    · dsimp only [row']
      rw [mul_comm (p * q), div_mul_cancel₀ _ hz]
    · dsimp only [row']
      rw [tsum_div_const, div_le_iff₀ hpos, mul_assoc activity, ← mul_assoc (c₁ / s)]
      exact htotal
    · intro t
      exact (div_le_iff₀ hpos).mpr (hbound t)

end TiltedIsing.Impl.RG.Weak51
end
