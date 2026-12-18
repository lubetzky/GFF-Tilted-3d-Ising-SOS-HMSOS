-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFastResponse
import Mathlib.Tactic

/-! # The complete fast response at each unary printed placement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem weightedResponse_sum_degrees (P : TreeWords) (B : ℕ)
    (hB : ∀ M ∈ P, M.1 < B)
    (A : ℕ → ℂ) (R : (m : ℕ) → (Fin (2 * (m + 1)) → PlaneField) → ℂ) :
    (P.map fun M => A M.1 * M.2.weight * R M.1 M.2.field).sum =
      ∑ m ∈ Finset.range B, A m * P.response m (R m) := by
  classical
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    let f (j : ℕ) : ℂ := if h : M.1 = j then M.2.weight * R j (h ▸ M.2.field) else 0
    have hr (m : ℕ) : TreeWords.response (M :: P) m (R m) =
        f m + TreeWords.response P m (R m) := by
      simp only [TreeWords.response, List.map_cons, List.sum_cons, f]
    simp only [List.map_cons, List.sum_cons, hr, mul_add, Finset.sum_add_distrib]
    rw [ih (fun M' h => hB M' (List.mem_cons_of_mem _ h))]
    congr 1
    rw [Finset.sum_eq_single_of_mem M.1 (Finset.mem_range.mpr (hB M List.mem_cons_self))]
    · simp [f, mul_assoc]
    · intro m _ hm
      simp [f, Ne.symm hm]

/-- The unary fast part of (6.58), pp. 58–59, at every printed top tree and
its original endpoint placement. The only all-slow top term is the unary
bare carry. Every other input is the signed, ordered inherited top term
with its first retained site's phase restored in the original coordinates. -/
theorem secondTreeFast_unary_symbol_eq_placedExpansion (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    {s d : ℕ} (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let τ : ShellTree 0 := ⟨s, endpoints⟩
    let H : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let B := τ.valenceCap 0
    let R (m : ℕ) := secondUnaryFastResponse z m c k
    let t := topPlacementEquiv endpoints p
    (secondTreeFastWords a H (.inl τ) 0 p).symbol d c k =
      (if s = 0 then rescaleEven z (endpoints 0).degree * (endpoints 0).activity a *
        R (endpoints 0).degree (fun i => bareFieldAt ((endpoints 0).sites i)) else 0) +
      ∑ m ∈ Finset.range B, rescaleEven z m *
        ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
          ∑ color : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
            let u : TopCanonicalPlacement m := ⟨τ, e, color, t⟩
            let word := (topContourPlacementDatum endpoints u.2).1.val
            let x := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
            topPlacedCoefficient a u * (∏ i, fermiPhase (word i).2 x) *
              R m (fun i => planeFieldAt (translateResolvedWord word x i)) := by
  classical
  intro τ H B R t
  let P := ShellTree.words a 0 (H ∘ Fin.castSucc) τ 0 p
  let Pfast := topFastChildWords a endpoints p
  let f (M : WeightedWord) := rescaleEven z M.1 * M.2.weight * R M.1 M.2.field
  have hPrefix : H ∘ Fin.castSucc = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have hP : P = (if s = 0 then (endpoints 0).words a 0 else []) ++ Pfast := by
    unfold P
    rw [hPrefix]
    exact topChild_words_eq_carry_append_fast a (bareCoordinate a) endpoints p
  change (contractFastChildren 1 z (s := 0) (fun _ => P.flatMap (prepareWord z))).symbol d c k = _
  rw [secondUnaryFast_symbol_eq_unprojected z hz]
  change (P.map f).sum = _
  rw [hP, List.map_append, List.sum_append]
  congr 1
  · split_ifs <;> simp [BareEndpoint.words, f]
  · have hB (M : WeightedWord) (hM : M ∈ Pfast) : M.1 < B := by
      have h := τ.words_mem_valence_le a 0 (H ∘ Fin.castSucc) 0 p M
        (show M ∈ P by rw [hP]; exact List.mem_append_right _ hM)
      exact Nat.lt_of_succ_le h
    have hResp := weightedResponse_sum_degrees Pfast B hB (rescaleEven z)
      (fun m => R m)
    change _ = _ at hResp
    rw [hResp]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (rescaleEven z m * ·)
      (secondUnaryFast_topChild_response_eq_endpointCoords a z hz endpoints p c k)

end TiltedIsing.Impl.Reference.GMT17Printed
