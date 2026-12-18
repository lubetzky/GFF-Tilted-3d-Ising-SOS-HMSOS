-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumInheritedCount

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedGrouping
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedRequest
import Mathlib.Tactic

/-! # Inherited rooted scalar summation with the original profiles -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem vacuumRootedSum_inherited
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (f : Item5VacuumRootedLabel d m → ENNReal)
    (hzero : ∀ owner h c k zx, f ⟨owner, ⟨h, c, .inr k⟩, zx⟩ = 0) :
    (∑' v, f v) = ∑ owner, ∑ k, ∑' c, ∑ h, ∑' z, ∑' x, f ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ := by
  rw [ENNReal.tsum_sigma', tsum_fintype]
  apply Finset.sum_congr rfl
  intro owner _
  rw [ENNReal.tsum_prod', ENNReal.tsum_sigma', tsum_fintype]
  let row (k : Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent) (h : ChannelIx d.family) :=
    ∑' z, ∑' x, f ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
  have hsplit (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) :
      (∑' p : Item5WickMark h, ∑' zx, f ⟨owner, ⟨h, c, p⟩, zx⟩) =
        ∑ k, row k c h := by
    let Mark := Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))
    let F' (p : Fin (r + 1) ⊕ Mark) := ∑' zx, f ⟨owner, ⟨h, c, p⟩, zx⟩
    have hz (p : Mark) : F' (.inr p) = 0 := by
      unfold F'
      simp only [hzero, tsum_zero]
    change (∑' p, F' p) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype]
    simp only [hz, tsum_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    exact ENNReal.tsum_prod'
  change _ = ∑ k, ∑' c, ∑ h, row k c h
  calc
    _ = ∑ h, ∑' c, ∑ k, row k c h := by
      apply Finset.sum_congr rfl
      intro h _
      rw [ENNReal.tsum_prod']
      exact tsum_congr (hsplit h)
    _ = ∑' c, ∑ h, ∑ k, row k c h :=
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ = ∑' c, ∑ k, ∑ h, row k c h := tsum_congr fun _ => Finset.sum_comm
    _ = _ := Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

/-- For an inherited prefix switch, group the tested original vacuum
rows by allocation, marked child and component before counting
colours and Wick histories. The test follows the restored source word
through each reindexing. -/
theorem packet9_testedVacuumRows_eq_inheritedGroups_of_current
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j) (hg : X.paired j = Y.paired j)
    (F : Item5Cutoff) (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) (test : PosWord → ENNReal) :
    let f (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      let e := item5VacuumPinnedWord out.1
      test e * Item5Observation.weightedVacuumRow X Y j F κ τ tag tags e ⟨⟨r, d⟩, out.2⟩
    (∑' (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m), f d u v) =
      ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
        ∑' (c : Fin (r + 1) → Item5InputComponent) (d : SourceRGVacuumColorDatum (r + 1)),
          ∑ h : ChannelIx d.family, ∑' u : Pt, ∑' z, ∑' x, f d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ := by
  intro f
  let row (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt)
      (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1))
      (c : Fin (r + 1) → Item5InputComponent) (h : ChannelIx d.family) :=
    ∑' z, ∑' x, f d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
  have hgroup (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) :
      (∑' v, f d u v) = ∑ owner, ∑ k, ∑' c, ∑ h, row d u owner k c h := by
    apply vacuumRootedSum_inherited
    intro owner h c k zx
    dsimp only [f]
    rw [Item5VacuumRootedLabel.weightedVacuumRow_covariance_eq_zero_of_current
      X Y j d hH hΓ hg u ⟨owner, ⟨h, c, .inr k⟩, zx⟩ F κ τ tag tags k rfl, mul_zero]
  calc
    _ = ∑' d, ∑' u, ∑ owner, ∑ k, ∑' c, ∑ h, row d u owner k c h :=
      tsum_congr fun d => tsum_congr (hgroup d)
    _ = ∑ owner, ∑ k, ∑' d, ∑' u, ∑' c, ∑ h, row d u owner k c h := by
      simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ = _ := by
      refine Finset.sum_congr rfl fun owner _ => Finset.sum_congr rfl fun k _ => ?_
      calc
        _ = ∑' d, ∑' c, ∑' u, ∑ h, row d u owner k c h :=
          tsum_congr fun d => ENNReal.tsum_comm
        _ = ∑' c, ∑' d, ∑' u, ∑ h, row d u owner k c h := ENNReal.tsum_comm
        _ = _ := tsum_congr fun _ => tsum_congr fun _ =>
          Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

/-- The tests on the restored scalar word are exactly the tests in the
parent and child product used by the colour count. Invalid components
still contribute zero. -/
theorem packet9_testedVacuumRow_eq_parentMass_mul_childMass
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m)
    (F : Item5Cutoff) (κ τ : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ) :
    let out := (item5VacuumRootedLabelEquiv d u).symm v
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot v.1 u).symm v.2.2
    (∏ a, ‖A a (out.1.val a)‖ₑ) *
      Item5Observation.weightedVacuumRow X Y j F κ τ false ∅
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩ =
      if ∀ i, v.2.1.2.1 i ∈ Item5CenteredState.selection D j
        ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2) then
        Item5VacuumRootedLabel.parentMass X Y j d u v (κ + τ) *
          (∏ i, Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i (fun _ => True)) *
          ∏ a, ‖A a (p.2.val a)‖ₑ
      else 0 := by
  intro out p
  have hp : out.1 = p.2 := congrArg Prod.snd (item5VacuumRootedLabelEquiv_symm_complete d u v)
  rw [Item5VacuumRootedLabel.weightedVacuumRow_eq_parentMass_mul_childMass X Y j d u v F κ τ false ∅]
  simp only [Bool.false_eq_true, ite_false]
  split_ifs
  · rw [hp]
    exact mul_comm _ _
  · exact mul_zero _

end TiltedIsing.Impl.RG.Weak51
end
