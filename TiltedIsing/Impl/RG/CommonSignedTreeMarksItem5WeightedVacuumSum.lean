-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedVacuumCutoff

import Mathlib.Tactic

/-! # Enlarge the original vacuum cutoff after the complete Wick modulus -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

/-- The cutoff mass with its outgoing scalar source weight is bounded
by the sum over complete weighted vacuum rows. The enlargement retains
the same child cutoff and the admissible component choices in every row. -/
theorem pinnedVacuumCutoff_le_weightedRows (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tag : Bool) (tags : Set (Option ℕ))
    (u : Pt) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let keep (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    let word (p : Item5PinnedSources m u) : PosWord := (p.val 0, List.ofFn (p.val ∘ Fin.succ))
    (∑' p : Item5PinnedSources m u, vacuumWeight κ s t p.val *
      (addressScalar X Y j (word p)).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)) ≤
      ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      ∑' p : Item5PinnedSources m u, ∑' v,
        weightedVacuumRow X Y j F κ τ tag tags (word p) v := by
  classical
  intro s t keep word
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  let e := word p
  let S := wickSpatialSites s (anchor ∘ (e.1 :: e.2).get)
  have he : e.1 :: e.2 = List.ofFn p.val := by
    rw [List.ofFn_succ]
    rfl
  have hS : S = wickSpatialSites s (anchor ∘ p.val) := by
    unfold S
    rw [he]
    ext y
    simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, List.get_ofFn]
    exact (finCongr List.length_ofFn).exists_congr (fun _ => Iff.rfl)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  change vacuumWeight κ s t p.val * _ ≤ _
  rw [vacuumWeight, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← hS, mul_assoc]
  apply mul_le_mul_right
  unfold addressScalar
  rw [Item5AddressFamily.cutoffMass_bind, Finset.mul_sum]
  refine (Finset.sum_le_sum fun v hv => ?_).trans (ENNReal.sum_le_tsum _)
  have hw : v.2 ∈ Item5CenteredAddress.window ((F.1.lattice j).internal (vacuumPairs v.1.2))
      (Item5CenteredState.selection D j) :=
    (Finset.mem_sigma.mp hv).2
  have hc : vacuumComponentsSelected D j e v := ((Item5CenteredAddress.mem_window _ _ _).mp hw).2
  have hv := cutoffMass_vacuumAddr_le_weightedVacuumRow_of_selected X Y j F hκ τ tag tags e v hc
  dsimp only at hv
  rw [vacuumSites_append v.1.2.vacuum] at hv
  exact hv

end TiltedIsing.Impl.RG.Packet3.Item5Observation
