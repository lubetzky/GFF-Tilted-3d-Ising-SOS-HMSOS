-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedVacuumCutoff

/-! # The exact child and covariance split of the weighted vacuum cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Both parts of a fresh scalar switch live on the same original cutoff.
The child part sums the selected child, and the covariance part sums all
line and residual-entry positions at each restored complete label. -/
theorem tsum_weightedVacuumRow_eq_split_marks {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) (u : Pt) :
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord out.1)
        ⟨⟨r, d⟩, out.2⟩
    (∑' p : Item5PinnedSources m u, ∑' v,
      Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord p) v) =
      ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1),
        ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ h : ChannelIx d.family,
        ∑' c : Fin (r + 1) → Item5InputComponent,
          ((∑ k : Fin (r + 1), ∑' z, ∑' x, row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩) +
            ∑' z, ∑' x, ∑ k : Fin h.1.val.toList.length ⊕
              (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
                row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩) := by
  intro row
  rw [Item5Observation.tsum_weightedVacuumRow_eq_rooted]
  refine tsum_congr fun r => tsum_congr fun d => ?_
  change (∑' v : Item5VacuumRootedLabel d m, row r d v) = _
  rw [ENNReal.tsum_sigma', tsum_fintype]
  apply Finset.sum_congr rfl
  intro owner _
  rw [ENNReal.tsum_prod', ENNReal.tsum_sigma', tsum_fintype]
  apply Finset.sum_congr rfl
  intro h _
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro c
  let K := Fin h.1.val.toList.length ⊕
    (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))
  let V (p : Fin (r + 1) ⊕ K) :=
    ∑' z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i,
      ∑' x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}, row r d ⟨owner, ⟨h, c, p⟩, z, x⟩
  change (∑' p, ∑' zx, row r d ⟨owner, ⟨h, c, p⟩, zx⟩) = _
  simp_rw [ENNReal.tsum_prod']
  change (∑' p, V p) = _
  rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, tsum_fintype]
  congr 1
  simp only [V, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rfl

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
