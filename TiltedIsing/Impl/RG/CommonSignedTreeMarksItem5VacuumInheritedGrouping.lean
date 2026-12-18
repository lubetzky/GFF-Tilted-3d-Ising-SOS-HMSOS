-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedCovarianceZero

/-! # The inherited part of the original weighted vacuum sum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- On an inherited shell, both covariance tables have the same current
complete signed row. The line and cofactor births therefore contribute
zero for every choice of cutoff and tag. -/
theorem weightedVacuumRow_covariance_eq_zero_of_current {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j) (hg : X.paired j = Y.paired j)
    (u : Pt) (v : Item5VacuumRootedLabel d m) (F : Item5Cutoff) (κ τ : ℝ)
    (tag : Bool) (tags : Set (Option ℕ))
    (p : Fin v.2.1.1.1.val.toList.length ⊕
      (Fin (vacuumPairs d - v.2.1.1.1.val.toList.length) × Fin (vacuumPairs d - v.2.1.1.1.val.toList.length)))
    (hp : v.2.1.2.2 = .inr p) :
    let out := (item5VacuumRootedLabelEquiv d u).symm v
    Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord out.1)
      ⟨⟨r, d⟩, out.2⟩ = 0 := by
  intro out
  rw [weightedVacuumRow_eq_parentMass_mul_childMass X Y j d u v F κ τ tag tags]
  suffices hz : parentMass X Y j d u v (κ + τ) = 0 by simp [hz]
  let H : Hist j := fun i => X.history i.val
  let K : Hist j := fun i => Y.history i.val
  let l (i : _) : JetLeg := (Fin.cast d.vacuum i).elim0
  let x (i : _) : Pt := (Fin.cast d.vacuum i).elim0
  let g := (X.paired j).value
  have hm : out.2.2.2.2.2 = .inr p :=
    (show out.2.2.2.2.2 = v.2.1.2.2 from rfl).trans hp
  have hfactor := out.2.wickFactor_covariance_eq_zero (D := D) H (X.source j) d.mask g l x p hm
  have hcurr :
      out.2.wickFactor (D := D) H K (X.source j) (Y.source j) d.mask
        (X.paired j).value (Y.paired j).value l x = 0 := by
    rw [← hΓ, ← hg]
    simpa only [Item5CenteredAddress.wickFactor,
      (Item5CenteredState.localState D).component_eq_of_last H K hH] using hfactor
  unfold parentMass
  dsimp only
  rw [hcurr, norm_zero, zero_mul, ENNReal.ofReal_zero]

/-- The full positive vacuum sum of an inherited switch is supported on
the child marks of the original rooted label type. This grouping
retains the finite cutoff inside the same row. -/
theorem tsum_weightedVacuumRow_eq_inherited_of_current {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j) (hg : X.paired j = Y.paired j)
    (F : Item5Cutoff) (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) (u : Pt) :
    (∑' p : Item5PinnedSources m u, ∑' v,
      Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord p) v) =
      ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1),
        ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
          ∑' c : Fin (r + 1) → Item5InputComponent, ∑ h : ChannelIx d.family,
            ∑' z, ∑' x,
              let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
              let out := (item5VacuumRootedLabelEquiv d u).symm v
              Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord out.1)
                ⟨⟨r, d⟩, out.2⟩ := by
  rw [Item5Observation.tsum_weightedVacuumRow_eq_rooted]
  apply tsum_congr
  intro r
  apply tsum_congr
  intro d
  let weight (v : Item5VacuumRootedLabel d m) :=
    let out := (item5VacuumRootedLabelEquiv d u).symm v
    Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord out.1)
      ⟨⟨r, d⟩, out.2⟩
  let V (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
      (c : Fin (r + 1) → Item5InputComponent) (p : Item5WickMark h) :=
    ∑' (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i),
      ∑' (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}), weight ⟨owner, ⟨h, c, p⟩, z, x⟩
  have hV (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
      (c : Fin (r + 1) → Item5InputComponent) (p : _) : V owner h c (.inr p) = 0 := by
    unfold V
    simp_rw [show ∀ z x, weight ⟨owner, ⟨h, c, .inr p⟩, z, x⟩ = 0 from
      fun z x => weightedVacuumRow_covariance_eq_zero_of_current X Y j d hH hΓ hg
        u ⟨owner, ⟨h, c, .inr p⟩, z, x⟩ F κ τ tag tags p rfl, tsum_zero]
  have hs :
      (∑' v : Item5VacuumRootedLabel d m, weight v) =
        ∑ (owner : Fin (m + 1) → Fin (r + 1)), ∑ (h : ChannelIx d.family),
          ∑' (c : Fin (r + 1) → Item5InputComponent), ∑' p, V owner h c p := by
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro owner _
    rw [ENNReal.tsum_prod', ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro h _
    rw [ENNReal.tsum_prod']
    apply tsum_congr
    intro c
    apply tsum_congr
    intro p
    exact ENNReal.tsum_prod'
  change (∑' v : Item5VacuumRootedLabel d m, weight v) = _
  rw [hs]
  apply Finset.sum_congr rfl
  intro owner _
  have hmark (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) :
      (∑' p : Item5WickMark h, V owner h c p) = ∑ k, V owner h c (.inl k) := by
    let Mark := Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))
    let f (p : Fin (r + 1) ⊕ Mark) := V owner h c p
    change (∑' p, f p) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    have hz (p : Mark) : f (.inr p) = 0 := hV owner h c p
    simp only [hz, tsum_zero, tsum_fintype, Finset.sum_const_zero, add_zero, f]
  simp_rw [hmark]
  calc
    _ = ∑' c, ∑ h, ∑ k, V owner h c (.inl k) :=
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ = ∑' c, ∑ k, ∑ h, V owner h c (.inl k) := tsum_congr fun _ => Finset.sum_comm
    _ = ∑ k, ∑' c, ∑ h, V owner h c (.inl k) :=
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
