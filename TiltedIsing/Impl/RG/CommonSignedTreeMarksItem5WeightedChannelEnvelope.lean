-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchEnvelope
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Tagged child products under a weighted Wick channel -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Env

/-- Integrate a weighted complete channel at each relative child request,
then sum the child envelopes. The cap of the current channel includes
its current line weights. Every tagged summand uses the same channel
and draws its interaction activity from its designated child. -/
theorem taggedWeightedChannel_of_pointwise {P V X : Type*} [Fintype V] {I : V → Type*}
    (child tagged : (i : V) → P → I i → ENNReal) (cap tagCap : V → ENNReal) (q : ENNReal)
    (hchild : ∀ i, Env (child i) (cap i))
    (htag : ∀ i, Env (tagged i) (q * tagCap i))
    (channel : ((i : V) → I i) → X → ENNReal) (C : ENNReal)
    (hC : ∀ y, (∑' x, channel y x) ≤ C)
    (anchorAt : P → ((i : V) → I i) → X → V → P)
    (out : P → (((i : V) → I i) × X) → ENNReal)
    (hout : ∀ u y x, out u (y, x) ≤ channel y x * ∑ k,
      ∏ i, (if i = k then tagged i else child i) (anchorAt u y x i) (y i)) :
    Env out (q * (C * ∑ k, tagCap k * ∏ i ∈ Finset.univ.erase k, cap i)) := by
  choose B hB hcap using hchild
  choose BT hBT htagCap using htag
  let A (k i : V) : I i → ENNReal := if i = k then BT i else B i
  let N (k : V) := Function.update cap k (q * tagCap k)
  let majorant (y : (i : V) → I i) := ∑ k, ∏ i, A k i (y i)
  have hA (k i : V) : (∑' v, A k i v) ≤ N k i := by
    by_cases hi : i = k
    · subst i
      simpa only [A, N, ite_eq_left rfl, Function.update_self] using htagCap k
    · simpa only [A, N, ite_eq_right hi, Function.update_of_ne hi] using hcap i
  have hN (k : V) : (∏ i, N k i) = q * (tagCap k * ∏ i ∈ Finset.univ.erase k, cap i) := by
    dsimp only [N]
    rw [Finset.prod_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase, mul_assoc]
  refine ⟨fun p => channel p.1 p.2 * majorant p.1, ?_, ?_⟩
  · rintro u ⟨y, x⟩
    refine (hout u y x).trans (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _)
    apply Finset.prod_le_prod
    intro i _
    by_cases hi : i = k
    · simpa only [A, ite_eq_left hi] using hBT i (anchorAt u y x i) (y i)
    · simpa only [A, ite_eq_right hi] using hB i (anchorAt u y x i) (y i)
  · rw [ENNReal.tsum_prod (f := fun y x => channel y x * majorant y)]
    simp_rw [ENNReal.tsum_mul_right]
    refine (ENNReal.tsum_le_tsum fun y => mul_le_mul_left (hC y) _).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hs : (∑' y, majorant y) ≤ ∑ k, ∏ i, N k i := by
      rw [show (∑' y, majorant y) = ∑ k, ∑' y : (i : V) → I i, ∏ i, A k i (y i) from
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_le_sum fun k _ => tsum_childProduct_le (A k) (N k) (hA k)
    refine (mul_le_mul_right hs C).trans_eq ?_
    simp_rw [hN, ← Finset.mul_sum]
    rw [mul_left_comm]

/-- With the marked child carrying the full source order, the tag is
either on that child or on one of the ordinary siblings. The second
term charges only the other siblings their ordinary activity. -/
theorem fullOrderTagCap {r : ℕ} (marked : Fin (r + 2)) (E ET δ : ENNReal) :
    (∑ k, (if k = marked then ET else 1) *
      ∏ i ∈ Finset.univ.erase k, if i = marked then E else δ) =
      ET * δ ^ (r + 1) + (↑(r + 1) : ENNReal) * (E * δ ^ r) := by
  let f (k : Fin (r + 2)) :=
    (if k = marked then ET else 1) * ∏ i ∈ Finset.univ.erase k, if i = marked then E else δ
  change ∑ k, f k = _
  have hcard (k : Fin (r + 2)) : (Finset.univ.erase k).card = r + 1 := by simp
  have hm : f marked = ET * δ ^ (r + 1) := by
    unfold f
    rw [ite_eq_left rfl]
    have he : (∏ i ∈ Finset.univ.erase marked, if i = marked then E else δ) =
        ∏ _i ∈ Finset.univ.erase marked, δ :=
      Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    rw [he, Finset.prod_const, hcard]
  have hs (k : Fin (r + 2)) (hk : k ∈ Finset.univ.erase marked) :
      f k = E * δ ^ r := by
    have hne := (Finset.mem_erase.mp hk).1
    have hmem : marked ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have htwo : ((Finset.univ.erase k).erase marked).card = r := by
      rw [Finset.card_erase_of_mem hmem, hcard]
      simp
    let A (i : Fin (r + 2)) := if i = marked then E else δ
    change (if k = marked then ET else 1) * (∏ i ∈ Finset.univ.erase k, A i) = _
    rw [ite_eq_right hne, one_mul, ← Finset.prod_erase_mul _ A hmem, mul_comm]
    have he : (∏ i ∈ (Finset.univ.erase k).erase marked, A i) =
        ∏ _i ∈ (Finset.univ.erase k).erase marked, δ :=
      Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    rw [he, Finset.prod_const, htwo]
    simp only [A, ite_true]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ marked), hm,
    Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, hcard, add_comm]

end TiltedIsing.Impl.RG.Packet3.Env
