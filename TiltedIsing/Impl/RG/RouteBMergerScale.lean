-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumInheritedCount

import Mathlib.Tactic

/-! # Scale weights under source subword mergers -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The root contains source slot zero, leaving one pinned line per
other sourced child. -/
private theorem sourced_card_eq_pins_add_one {r m : ℕ}
    (owner : Fin (m + 1) → Fin (r + 1)) :
    (Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)).card =
      (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card + 1 := by
  let T := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
  let P := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)
  let e : {i : Fin (r + 1) // i ≠ owner 0} ↪ Fin (r + 1) := Function.Embedding.subtype _
  have he : P.map e = T.erase (owner 0) := by
    ext i
    simp only [P, T, e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.property, hl⟩
    · rintro ⟨hi, hi'⟩
      exact ⟨⟨i, hi⟩, hi', rfl⟩
  have hroot : owner 0 ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_range_self 0⟩
  have hs := congrArg Finset.card he
  rw [Finset.card_map, Finset.card_erase_of_mem hroot] at hs
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨_, hroot⟩
  change T.card = P.card + 1
  omega

/-- The restart factor of an incoming child has exponent
proportional to its source order minus one. After the merger
the additional pinned lines restore the same exponent at the
merged order, and leave a depth gain for each nonroot source. -/
theorem packet9_merger_sourceScale_eq {r m : ℕ}
    (owner : Fin (m + 1) → Fin (r + 1)) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (θ σ : ℝ) (l : ℕ) :
    let active := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let n i := (item5AllocationSlots owner i).length
    let s := s₀ / (2 : ℝ) ^ l
    s ^ (-(2 * θ * (p : ℝ))) *
      (∏ i ∈ active, s₀ ^ (-(2 * θ * ((n i : ℝ) - 1))) * (2 : ℝ) ^ (-σ * (l : ℝ))) =
    s₀ ^ (-(2 * θ * (m : ℝ))) * (2 : ℝ) ^ (-σ * (l : ℝ)) *
      (2 : ℝ) ^ (-(σ - 2 * θ) * (p : ℝ) * (l : ℝ)) := by
  intro active p n s
  have hcard : active.card = p + 1 := sourced_card_eq_pins_add_one owner
  have hzero i (hi : i ∉ Set.range owner) : n i = 0 := by
    apply List.length_eq_zero_iff.mpr
    exact List.eq_nil_iff_forall_not_mem.mpr fun a _ => hi ⟨a.val, a.property⟩
  have hn : (∑ i ∈ active, n i) = m + 1 := by
    rw [show (∑ i ∈ active, n i) = ∑ i, n i from Finset.sum_subset
      (Finset.filter_subset _ _) (fun i _ h => hzero i (by simpa [active] using h))]
    exact Item5BranchPlacementLabel.allocationLength_sum (m + 1) (r + 1) owner
  have hsum : (∑ i ∈ active, ((n i : ℝ) - 1)) = (m : ℝ) - p := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hn, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    push_cast
    ring
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hprod₀ :
      (∏ i ∈ active, s₀ ^ (-(2 * θ * ((n i : ℝ) - 1)))) =
      s₀ ^ (-(2 * θ * ((m : ℝ) - p))) := by
    rw [← Real.rpow_sum_of_pos hs₀]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hsum]
  have hprod₂ :
      (∏ _i ∈ active, (2 : ℝ) ^ (-σ * (l : ℝ))) =
      (2 : ℝ) ^ ((-σ * (l : ℝ)) * ((p : ℝ) + 1)) := by
    rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul h2.le, hcard, Nat.cast_succ]
  have hscale : s ^ (-(2 * θ * (p : ℝ))) =
      s₀ ^ (-(2 * θ * (p : ℝ))) * (2 : ℝ) ^ (2 * θ * (p : ℝ) * (l : ℝ)) := by
    unfold s
    rw [Real.div_rpow hs₀.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul h2.le, ← Real.rpow_neg h2.le]
    congr 2
    ring
  rw [Finset.prod_mul_distrib, hprod₀, hprod₂, hscale]
  calc
    _ = (s₀ ^ (-(2 * θ * (p : ℝ))) * s₀ ^ (-(2 * θ * ((m : ℝ) - p)))) *
        ((2 : ℝ) ^ (2 * θ * (p : ℝ) * (l : ℝ)) * (2 : ℝ) ^ ((-σ * (l : ℝ)) * ((p : ℝ) + 1))) :=
      mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [← Real.rpow_add hs₀, ← Real.rpow_add h2]
      conv_rhs => rw [mul_assoc, ← Real.rpow_add h2]
      congr 2 <;> ring

/-- The accumulated restart price can be paid once from the stronger
Item 5 mark gain. At order m + 1 the allowed interpolation loss is
at most 1/32 minus 1/128. -/
theorem packet9_merger_restartLoss_le (D : InfraredShellData) (m J : ℕ)
    {θ : ℝ} (hθ : 2 * θ * (m : ℝ) ≤ 3 / 128) :
    (infraredScale D J) ^ (-(2 * θ * (m : ℝ))) * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J) ≤
      (D.dStar.val : ℝ) ^ (-(2 * θ * (m : ℝ))) * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hscale : (infraredScale D J) ^ (-(2 * θ * (m : ℝ))) =
      (D.dStar.val : ℝ) ^ (-(2 * θ * (m : ℝ))) * (2 : ℝ) ^ (2 * θ * (m : ℝ) * J) := by
    unfold infraredScale
    rw [Real.div_rpow D.dStar.property.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul h2.le, ← Real.rpow_neg h2.le]
    congr 2
    ring
  rw [hscale, mul_assoc, ← Real.rpow_add h2]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg D.dStar.property.le _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℝ) J)
  linarith

end TiltedIsing.Impl.RG.Weak51
end
