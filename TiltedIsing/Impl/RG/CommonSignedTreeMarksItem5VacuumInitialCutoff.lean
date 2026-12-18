-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialGrouping
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthAssemble

/-! # Group the initial scalar cutoff by its complete ordered allocation -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- At scale zero, the initial cutoff is bounded by the two complete
regular sums. Moving the finite allocation and child mark outside the
color sum preserves the original spatial cutoff and tag. -/
theorem pinnedVacuumCutoff_zero_le_of_regularRows {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (m : ℕ) (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ)
    (τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) (u : Pt) (child cov : ENNReal) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y 0 F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    (∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1), scale *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' z, ∑' x,
        row r d ⟨owner, ⟨h, fun _ => .regular, .inl k⟩, z, x⟩)) ≤ child →
    (∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), scale *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' z, ∑' x,
        ∑ k : Fin h.1.val.toList.length ⊕
          (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
          row r d ⟨owner, ⟨h, fun _ => .regular, .inr k⟩, z, x⟩)) ≤ cov →
    (∑' p : Item5PinnedSources m u, Item5Observation.vacuumWeight κ s t p.val *
      (Item5Observation.addressScalar X Y 0 (item5VacuumPinnedWord p)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun ts => tag = true → ∃ k ∈ ts, k ∈ tags))) ≤ child + cov := by
  intro s t scale row hc hv
  have hcomponent (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
      (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (p : Item5WickMark h)
      (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
      (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (hne : c ≠ fun _ => .regular) :
      row r d ⟨owner, ⟨h, c, p⟩, z, x⟩ = 0 :=
    weightedVacuumRow_zero_eq_of_component_ne_regular X Y d u _ hne F κ τ tag tags
  apply pinnedVacuumCutoff_le_of_child_and_covariance_bounds X Y 0 m F hκ τ tag tags u child cov
  · let V (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
        (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) :=
      ∑ k : Fin (r + 1), ∑' z, ∑' x, row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    have hV r d owner h : (∑' c, V r d owner h c) = V r d owner h (fun _ => .regular) := by
      refine tsum_eq_single _ fun c hne => ?_
      unfold V
      have hz (k : Fin (r + 1))
          (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
          (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :
          row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ = 0 :=
        hcomponent r d owner h c (.inl k) z x hne
      simp only [hz, tsum_zero, Finset.sum_const_zero]
    change scale * (∑' r, ∑' d, ∑ owner, ∑ h, ∑' c, V r d owner h c) ≤ child
    simp_rw [hV]
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq ?_) hc
    apply tsum_congr
    intro r
    simp only [V, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    let Q (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) (k : Fin (r + 1)) :=
      ∑' z, ∑' x, row r d ⟨owner, ⟨h, fun _ => .regular, .inl k⟩, z, x⟩
    change scale * (∑' d, ∑ h, ∑ k, Q d h k) =
      ∑ k, scale * ∑' d, ∑ h, Q d h k
    have hswap (d : SourceRGVacuumColorDatum (r + 1)) :
        (∑ h, ∑ k, Q d h k) = ∑ k, ∑ h, Q d h k := Finset.sum_comm
    simp_rw [hswap, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
  · let V (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
        (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) :=
      ∑' z, ∑' x,
        ∑ k : Fin h.1.val.toList.length ⊕
          (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
          row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
    have hV r d owner h : (∑' c, V r d owner h c) = V r d owner h (fun _ => .regular) := by
      refine tsum_eq_single _ fun c hne => ?_
      unfold V
      have hz
          (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
          (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
          (k : Fin h.1.val.toList.length ⊕
            (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))) :
          row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩ = 0 :=
        hcomponent r d owner h c (.inr k) z x hne
      simp only [hz, Finset.sum_const_zero, tsum_zero]
    change scale * (∑' r, ∑' d, ∑ owner, ∑ h, ∑' c, V r d owner h c) ≤ cov
    simp_rw [hV]
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq ?_) hv
    apply tsum_congr
    intro r
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
