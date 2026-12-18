-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthGrouping
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedVacuumSum

/-! # Assemble the scalar birth on its original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Combine the selected-child and covariance sums on the same original
cutoff. The output is the pinned weighted mass of the actual scalar
address family. The two contributions retain the same tag selector. -/
theorem pinnedVacuumCutoff_le_of_child_and_covariance_bounds {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) (u : Pt)
    (child covariance : ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    let sel (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) :=
      ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ h : ChannelIx d.family,
        ∑' c : Fin (r + 1) → Item5InputComponent, ∑ k : Fin (r + 1), ∑' z, ∑' x,
          row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let cov (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) :=
      ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ h : ChannelIx d.family,
        ∑' c : Fin (r + 1) → Item5InputComponent, ∑' z, ∑' x,
          ∑ k : Fin h.1.val.toList.length ⊕
            (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
            row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
    scale * (∑' r, ∑' d, sel r d) ≤ child →
    scale * (∑' r, ∑' d, cov r d) ≤ covariance →
    (∑' p : Item5PinnedSources m u, Item5Observation.vacuumWeight κ s t p.val *
      (Item5Observation.addressScalar X Y j (item5VacuumPinnedWord p)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun ts => tag = true → ∃ k ∈ ts, k ∈ tags))) ≤
      child + covariance := by
  intro s t scale row sel cov hc hg
  refine (Item5Observation.pinnedVacuumCutoff_le_weightedRows X Y j m F hκ τ tag tags u).trans ?_
  change scale * (∑' p : Item5PinnedSources m u, ∑' v,
    Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord p) v) ≤ _
  rw [tsum_weightedVacuumRow_eq_split_marks X Y j m F κ τ tag tags u]
  dsimp only
  simp only [ENNReal.tsum_add, Finset.sum_add_distrib]
  rw [mul_add]
  exact add_le_add hc hg

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
