-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialRequests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthGrouping
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedGrouping

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing
import Mathlib.Tactic

/-! # Support of the complete shell-zero vacuum sum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Switching the primitive data at scale zero leaves the endpoints
fixed. The incoming field factors on both sides are one and the regular
local child vanishes for every source allocation, so any child mark
in that switch contributes zero on the original cutoff. -/
theorem weightedVacuumRow_initialPrimitiveChild_eq_zero {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m)
    (k : Fin (r + 1)) (hk : v.2.1.2.2 = .inl k)
    (F : Item5Cutoff) (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) :
    let old := X.replaceBefore Y 0
    let new := X.replaceBefore Y 1
    let out := (item5VacuumRootedLabelEquiv d u).symm v
    Item5Observation.weightedVacuumRow old new 0 F κ τ tag tags (item5VacuumPinnedWord out.1)
      ⟨⟨r, d⟩, out.2⟩ = 0 := by
  intro old new out
  rw [weightedVacuumRow_eq_parentMass_mul_childMass old new 0 d u v F κ τ tag tags]
  split
  next hsel =>
    have hc : v.2.1.2.1 k = .regular := by
      simpa [Item5CenteredState.selection] using hsel k
    have hz (keep : List (Option ℕ) → Prop) : childMass old new 0 d u v F κ τ k keep = 0 := by
      rw [childMass_zero_eq_initialRequest old new hX hY d u v k hc F κ τ keep]
      rw [hk]
      simp only [Item5WickMark.initialRequestFamily, ite_true]
      let S := item5RootedBranchChildRequest d.family d.vacuumPivot v.1 u v.2.2.1 v.2.2.2 k
      let A := old.addressRemainderChange new 0 S
      have hA (a : A.Ix) : A.coefficient a = 0 :=
        X.coefficient_addressRemainderChange_eq_zero_at_birth Y 0 S a
      have hmass (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
          A.cutoffMass F w = 0 := by
        simp only [Item5AddressFamily.cutoffMass, hA, enorm_zero, zero_mul, Finset.sum_const_zero]
      change _ * (if d.mask k S.legs then A.cutoffMass F _ else 0) = _
      simp only [hmass, ite_self, mul_zero]
    cases tag
    · simp only [Bool.false_eq_true, ite_false]
      have hprod : (∏ i, childMass old new 0 d u v F κ τ i (fun _ => True)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (hz _)
      rw [hprod, mul_zero]
    · simp only [ite_true]
      have hprod (p : Fin (r + 1)) :
          (∏ i, childMass old new 0 d u v F κ τ i
            (fun ts => i = p → ∃ t ∈ ts, t ∈ tags)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (hz _)
      simp only [hprod, Finset.sum_const_zero, mul_zero]
  next => rfl

/-- The initial shell only selects regular components. This removes
the full component sum on the original weighted cutoff, uniformly
for every ordered allocation and mark. -/
theorem weightedVacuumRow_zero_eq_of_component_ne_regular {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (d : SourceRGVacuumColorDatum (r + 1))
    (u : Pt) (v : Item5VacuumRootedLabel d m) (hc : v.2.1.2.1 ≠ fun _ => .regular)
    (F : Item5Cutoff) (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) :
    let out := (item5VacuumRootedLabelEquiv d u).symm v
    Item5Observation.weightedVacuumRow X Y 0 F κ τ tag tags (item5VacuumPinnedWord out.1)
      ⟨⟨r, d⟩, out.2⟩ = 0 := by
  intro out
  rw [weightedVacuumRow_eq_parentMass_mul_childMass X Y 0 d u v F κ τ tag tags]
  apply ite_eq_right
  intro h
  exact hc (funext fun i => by simpa [Item5CenteredState.selection] using h i)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
