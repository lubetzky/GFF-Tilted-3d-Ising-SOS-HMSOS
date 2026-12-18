-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftRotation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftCharge

/-! # Cancellation of the auxiliary field and measure rotation phases -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The phase from rotating the auxiliary test word cancels the
pushforward phase of the actual ordinary seed coefficient. Charged
words contribute the zero measure. -/
theorem finiteWindowLift_ordinary_plane_quarterTurn_cancelFieldPhase
    {f : ℕ} (w : Window) (hL : 1 ≤ w.L) (r : ℕ)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    (∏ i, if (β i).2 then 1 else if (β i).1 then Complex.I else -Complex.I) •
      ((lift w (r+1) Fin.elim0 β o).plane).map (fun x i => (-(x i).2,(x i).1)) =
      (lift w (r+1) Fin.elim0 β o).plane := by
  classical
  let charge (χ : Bool) (i : Fin f) : ℤ :=
    if (β i).1 = χ then (if (β i).2 then 1 else -1) else 0
  by_cases hNeutral : ∀ χ, (∑ i, charge χ i) = 0
  · rw [finiteWindowLift_ordinary_plane_quarterTurn w hL r β o, smul_smul,
      ← Finset.prod_mul_distrib]
    have hLeg (i : Fin f) :
        (if (β i).2 then 1 else if (β i).1 then Complex.I else -Complex.I) *
          (if (β i).2 then (if (β i).1 then -Complex.I else Complex.I) else 1) =
          Complex.I ^ (charge false i - charge true i) := by
      rcases hb : β i with ⟨b, p⟩
      have hI : Complex.I⁻¹ = -Complex.I := by
        apply inv_eq_of_mul_eq_one_right
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      cases b <;> cases p <;> simp [charge, hb, hI]
    simp_rw [hLeg]
    have hProd (s : Finset (Fin f)) :
        (∏ i ∈ s, Complex.I ^ (charge false i - charge true i)) =
          Complex.I ^ (∑ i ∈ s, (charge false i - charge true i)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ Complex.I_ne_zero]
    rw [hProd, Finset.sum_sub_distrib, hNeutral false, hNeutral true, sub_self, zpow_zero, one_smul]
  · push Not at hNeutral
    obtain ⟨χ, hχ⟩ := hNeutral
    letI : Nonempty (Fin (r+1+0)) := ⟨⟨0, by omega⟩⟩
    rw [finiteWindowLift_plane_eq_zero_of_chiralityCharge w Fin.elim0 β o χ hχ,
      VectorMeasure.map_zero, smul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
