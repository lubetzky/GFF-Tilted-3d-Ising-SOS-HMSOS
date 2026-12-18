-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressParity

/-! # The unchanged inherited carry on any mixed chronological cursor -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryTrimAddress

/-- On an occurrence mass supported in irrelevant words, each selected
low column has zero contribution. Only the direct probe remains. -/
theorem probeMass_eq_of_irrelevant_support (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (hv : D.sampler.Valid D.shell (j + 1)) (A : Item5OrdinaryRow → ENNReal)
    (hA : ∀ i, ¬ jetIrrelevantWord i.2.1 → A i = 0) :
    probeMass D F j A = A := by
  classical
  funext r
  rw [probeMass_eq]
  have hDirect : (if jetIrrelevantWord r.2.1 then A r else 0) = A r := by
    split
    · rfl
    · exact (hA r ‹_›).symm
  have hLow : (∑ i ∈ Item5OrdinaryRow.window F j, ‖r.read (i.correction D j)‖ₑ * A i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hir : jetIrrelevantWord i.2.1
    · have he := canonicalProbe_low_weight_eq_zero D F j (r.1 + 1) hv r.2.1 r.2.2.val i hi hir
      change r.read (i.correction D j) = 0 at he
      rw [he, enorm_zero, zero_mul]
    · rw [hA i hir, mul_zero]
  rw [hDirect, hLow, add_zero]

end Item5OrdinaryTrimAddress

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The unchanged carry of the actual positive ordinary prefix keeps
the dyadic reserve on complete occurrence masses. A tag restriction can
be imposed on the same family before applying this estimate. -/
theorem addressRemainder_ordinary_inheritedCarry_mass (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (hv : D.sampler.Valid D.shell (j + 2)) (κ b : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hz : ‖(X.history (j + 1)).2‖ ≤ 1 / 96) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let A (r : Item5OrdinaryRow) := (X.addressRemainder (j + 1) r.slot).cutoffMass F w
    let B (r : Item5OrdinaryRow) :=
      ((X.addressRemainder (j + 1) r.slot).scale
        ((1 + (X.history (j + 1)).2)⁻¹ ^ ((r.1 + 1) / 2))).cutoffMass F w
    Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) B) κ b t t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * Item5OrdinaryRow.mass A κ b s s := by
  intro s t A B
  let ζ := 1 + (X.history (j + 1)).2
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hB (r : Item5OrdinaryRow) :
      B r = ‖ζ⁻¹ ^ ((r.1 + 1) / 2)‖ₑ * A r := Item5AddressFamily.cutoffMass_scale ..
  have hIr (r : Item5OrdinaryRow) (h : ¬ jetIrrelevantWord r.2.1) : A r = 0 :=
    X.addressRemainder_succ_ordinary_relevant_zero j r h F w
  have hBS (r : Item5OrdinaryRow) (h : ¬ jetIrrelevantWord r.2.1) : B r = 0 := by
    rw [hB, hIr r h, mul_zero]
  have hA (r : Item5OrdinaryRow) (hr : A r ≠ 0) :
      Even (r.1 + 1) ∧ jetIrrelevantWord r.2.1 :=
    ⟨not_not.mp (fun hn => hr (X.addressRemainder_ordinary_cutoffMass_eq_zero_of_odd _ r F w hn)),
      not_not.mp (fun hn => hr (hIr r hn))⟩
  rw [Item5OrdinaryTrimAddress.probeMass_eq_of_irrelevant_support D F.1 (j + 1) hv B hBS,
    show B = (fun r => ‖ζ⁻¹ ^ ((r.1 + 1) / 2)‖ₑ * A r) from funext hB, ht]
  exact Item5OrdinaryRow.mass_normalize_halve_le_of_support A ζ hz' κ b s hκ hb hs hA

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
