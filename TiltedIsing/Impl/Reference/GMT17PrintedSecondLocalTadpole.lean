-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.Tactic

/-! # The local quartic reinsertion has no same-site fast contraction -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Two Majorana fields at the same physical site have zero shell
covariance. Off-diagonal colors are excluded by (6.43), p. 53.
Equal colors have zero covariance by skew symmetry. -/
theorem dressedLine_sameSite_eq_zero (j : ℕ) {z : ℝ} (hz : ‖(z : ℂ)‖ < 1)
    (x : Position) (c e : Fin 4) :
    dressedLine j z (x, c) (x, e) = 0 := by
  by_cases he : c = e
  · subst e
    have h := planeCovariance_skew_of_norm_lt_one j hz (x, c) (x, c)
    unfold dressedLine
    linear_combination h / 2
  · simp [dressedLine, planeCovariance, he]

private theorem planePfaffian_zero_of_nonempty_list {α : Type*} (r : ℕ) {l : List α}
    (h : l ≠ []) : planePfaffian (fun _ _ : α => 0) r l = 0 := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a l =>
    cases r <;> simp [planePfaffian]

/-- A fast word with all fields at one site vanishes in the signed
connected Pfaffian. The statement includes any partition mask and any
nonempty fast complement. -/
theorem sameSite_connectedPfaffian_eq_zero (j : ℕ) {z : ℝ} (hz : ‖(z : ℂ)‖ < 1)
    {s : ℕ} {α : Type*} (vertex : α → Fin s) (fast : List α) (hf : fast ≠ [])
    (x : Position) (c : α → Fin 4) :
    planeGroupedConnectedPfaffian (dressedLine j z) vertex fast
      (fun i => planeFieldAt (x, c i)) = 0 := by
  classical
  unfold planeGroupedConnectedPfaffian
  refine Finset.sum_eq_zero fun P _ => ?_
  have hpf : planePfaffian (fun b e =>
      if P.part (vertex b) = P.part (vertex e) then
        planeFieldCovariance (dressedLine j z) (planeFieldAt (x, c b)) (planeFieldAt (x, c e))
      else 0) fast.length fast = 0 := by
    refine (planePfaffian_congr_on _ _ (D := fun _ _ => 0) fun b _ e _ => ?_).trans
      (planePfaffian_zero_of_nonempty_list _ hf)
    simp only [planeFieldCovariance_at, dressedLine_sameSite_eq_zero j hz, ite_self]
  rw [hpf, mul_zero]

private theorem localWord_unaryFast_zeroWeights (j : ℕ) {z : ℝ} (hz : ‖(z : ℂ)‖ < 1)
    (w : ℝ) (x : Position) :
    (contractFastChildren j z (s := 0) (fun _ => localWord w x)).ZeroWeights := by
  classical
  intro N hN
  unfold contractFastChildren at hN
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hN
  have hM : (fun i : Fin 1 => (localWord w x).get (k i)) =
      fun _ => ⟨1, ⟨(w : ℂ), fun i => planeFieldAt (x, i)⟩⟩ := by
    funext i
    exact List.mem_singleton.mp (List.get_mem _ _)
  rw [hM, contractFastWords] at hk
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hk
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hd
  dsimp only at he
  split at he
  · cases he
  · rename_i hf
    obtain rfl := Option.some.inj he
    let D : PlaneWickDatum 1 d.val := ⟨fun _ => 1, e, fun _ => (0, 0)⟩
    have hfast : planeInternalSlots D ≠ [] := fun hn => hf (by simp [D, hn])
    have hpf := sameSite_connectedPfaffian_eq_zero j hz Sigma.fst (planeInternalSlots D)
      hfast x Sigma.snd
    change ((1 : ℕ).factorial : ℂ)⁻¹ * planeExternalSign D *
      planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst (planeInternalSlots D)
        (fun b => planeFieldAt (x, b.2)) * (∏ _ : Fin 1, (w : ℂ)) = 0
    rw [hpf, mul_zero, zero_mul]

/-- The isolated (6.47) endpoint contributes exactly its all-slow
part at every external degree and color. Its contraction cannot feed
the outgoing quadratic or change the constant quartic. -/
theorem localWord_unary_symbol_eq_carry (j : ℕ) {z : ℝ} (hz : ‖(z : ℂ)‖ < 1)
    (w : ℝ) (x : Position) (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4)
    (p : Fin (2 * (d + 1)) → Momentum) :
    (contractChildren j z (s := 0) (fun _ => localWord w x)).symbol d c p =
      (localWord w x).symbol d c p := by
  rw [contractChildren, ite_eq_left rfl]
  unfold TreeWords.symbol
  rw [List.map_append, List.sum_append]
  exact add_eq_left.mpr ((localWord_unaryFast_zeroWeights j hz w x).symbol_eq_zero d c p)

end TiltedIsing.Impl.Reference.GMT17Printed
