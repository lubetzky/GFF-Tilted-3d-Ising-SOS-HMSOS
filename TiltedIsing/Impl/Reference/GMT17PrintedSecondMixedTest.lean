-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedSelection
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentAnchorEquiv
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectedParentCoordinates
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import all TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
import Mathlib.Tactic

/-! # The signed translation cancellation after the conserving probe -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem continuous_parentOrderedSymbol {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (v : PlaneSlot degree → PlaneField)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (c : Fin (2 * (d + 1)) → Fin 4) :
    Continuous (parentOrderedSymbol C v e c) := by
  unfold parentOrderedSymbol
  dsimp only
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_fieldSymbol (c i) (v (e i))).comp (continuous_apply i))

private theorem norm_parentOrderedSymbol_point_eq_at_zero {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (v : PlaneSlot degree → Leg)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) :
    ‖parentOrderedSymbol C (fun b => planeFieldAt (v b)) e c k‖ =
      ‖parentOrderedSymbol C (fun b => planeFieldAt (v b)) e c 0‖ := by
  unfold parentOrderedSymbol
  dsimp only
  split_ifs
  · rfl
  · simp only [norm_mul, norm_prod, fieldSymbol_point, apply_ite,
      norm_positionCharacter, norm_zero]

/-- Integrating over the conserving probe preserves the zero translation
sum of the mixed child. The probe supplies the slow-mode guards wherever
its density product is nonzero. -/
theorem secondMixedChild_parentOrderedTest_hasSum_zero {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (r : Fin (s + 1)) (hr : degree r = 0)
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : PlaneSlot degree → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (q : Probe 2 (2 * (d + 1))) :
    HasSum (fun x : Position => torusPairing q (fun k =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        parentOrderedSymbol (dressedLine 1 z)
          (fun b => planeFieldAt (secondParentMoveMixedChild r hr u v x b)) e q.color k)) 0 := by
  let F (x : Position) (k : Fin (2 * (d + 1)) → Momentum) :=
    (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) * parentOrderedSymbol (dressedLine 1 z)
      (fun b => planeFieldAt (secondParentMoveMixedChild r hr u v x b)) e q.color k
  have hF (k : Fin (2 * (d + 1)) → Momentum)
      (hk : ∀ j, (e j).1 = r → k j ∈ allowedModes 2) :
      HasSum (fun x => F x k) 0 :=
    secondMixedChild_parentOrderedSymbol_hasSum_zero r hr z hD hZ hz u v hcolor e q.color k hk
  have h0 : (0 : Momentum) ∈ allowedModes 2 := by
    exact zero_mem_allowedModes 2
  have hn (x : Position) (k : Fin (2 * (d + 1)) → Momentum) : ‖F x k‖ = ‖F x 0‖ := by
    unfold F
    simp only [norm_mul, norm_parentOrderedSymbol_point_eq_at_zero]
  have hC (x : Position) : Continuous (F x) :=
    continuous_const.mul (continuous_parentOrderedSymbol _ _ _ _)
  have H := torusPairing_hasSum_of_norm_bound q F hC
    (hF 0 (fun _ _ => h0)).summable.norm (fun x k => (hn x k).le)
  have hs : torusPairing q (fun k => ∑' x, F x k) = 0 := by
    unfold torusPairing
    suffices h : ∀ p : FreeMomenta (2 * d + 1),
        (∑' x : Position, F x (torusConservingMomenta q.color p)) *
          ∏ j, (q.packet j).density (torusConservingMomenta q.color p j) = 0 by
      apply mul_eq_zero_of_right
      calc
        _ = ∫ _ : FreeMomenta (2 * d + 1), (0 : ℂ) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h)
        _ = 0 := MeasureTheory.integral_zero _ _
    intro p
    let k := torusConservingMomenta q.color p
    by_cases hp : ∀ j, (q.packet j).density (k j) ≠ 0
    · have hk (j : Fin (2 * (d + 1))) : k j ∈ allowedModes 2 :=
        (q.packet j).supported (hp j)
      change (∑' x, F x k) * _ = 0
      rw [(hF k (fun j _ => hk j)).tsum_eq, zero_mul]
    · push_neg at hp
      obtain ⟨j, hj⟩ := hp
      change (∑' x, F x k) * (∏ i, (q.packet i).density (k i)) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
  exact hs ▸ H

end TiltedIsing.Impl.Reference.GMT17Printed
