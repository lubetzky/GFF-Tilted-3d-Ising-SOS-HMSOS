-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceAssembly

import all TiltedIsing.Impl.RG.RouteBVacuumInheritedRooted
import Mathlib.Tactic

/-! # Separate the marked child and covariance rows at the scalar exit -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- At the final switch, retain either the marked-child rows or the
covariance-mark rows of the original tested scalar sum. -/
@[expose] noncomputable def packet9RouteBLastVacuumMassByMark
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ) (κ τ : ℝ)
    (covariance : Bool) : ENNReal :=
  let X := P.toPrimitive.replaceBefore Q.toPrimitive j
  let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
  ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r+1), ∑' u : Pt, ∑' v : Item5VacuumRootedLabel d m,
    if v.2.1.2.2.isRight = covariance then
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      (∏ i, ‖A i (out.1.val i)‖ₑ) * Item5Observation.weightedVacuumRow X Y j F κ τ false ∅
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    else 0

/-- Every row of the last switch contributes to exactly one of the two sums. -/
theorem packet9_lastVacuumMass_eq_add_byMark
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ) (κ τ : ℝ) :
    packet9RouteBWeightedRootedVacuumMass P Q A κ τ j F (some (Fin.last j)) =
      packet9RouteBLastVacuumMassByMark P Q j F A κ τ false +
        packet9RouteBLastVacuumMassByMark P Q j F A κ τ true := by
  unfold packet9RouteBLastVacuumMassByMark packet9RouteBWeightedRootedVacuumMass
  dsimp only [Fin.val_last]
  simp_rw [← ENNReal.tsum_add]
  refine tsum_congr fun r => tsum_congr fun d => tsum_congr fun u => tsum_congr fun v => ?_
  cases hv : v.2.1.2.2.isRight <;> simp [hv]

/-- In the covariance part of the last switch, sum the spatial pivots
after fixing the allocation, component tuple and Wick history. -/
theorem packet9_lastVacuumCovarianceMass_eq_componentSum
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ) (κ τ : ℝ) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (u : Pt) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      (∏ i, ‖A i (out.1.val i)‖ₑ) * Item5Observation.weightedVacuumRow X Y j F κ τ false ∅
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    packet9RouteBLastVacuumMassByMark P Q j F A κ τ true =
      ∑' r : ℕ, ∑ owner : Fin (m+1) → Fin (r+1), ∑' c : Fin (r+1) → Item5InputComponent,
        ∑' d : SourceRGVacuumColorDatum (r+1), ∑ h : ChannelIx d.family,
          ∑' (u : Pt) (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
              (x : {x : Fin (r+1) → Pt // x (owner 0) = 0}),
          ∑ v : Fin h.1.val.toList.length ⊕
            (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
              row r d u ⟨owner, ⟨h, c, .inr v⟩, z, x⟩ := by
  intro X Y row
  unfold packet9RouteBLastVacuumMassByMark
  let col (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (u : Pt)
      (owner : Fin (m+1) → Fin (r+1)) (c : Fin (r+1) → Item5InputComponent)
      (h : ChannelIx d.family) :=
    ∑' z, ∑' x, ∑ v : Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
        row r d u ⟨owner, ⟨h, c, .inr v⟩, z, x⟩
  have hgroup (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (u : Pt) :
      (∑' v : Item5VacuumRootedLabel d m, if v.2.1.2.2.isRight then row r d u v else 0) =
        ∑ owner, ∑ h, ∑' c, col r d u owner c h := by
    rw [ENNReal.tsum_sigma', tsum_fintype]
    refine Finset.sum_congr rfl fun owner _ => ?_
    rw [ENNReal.tsum_prod', ENNReal.tsum_sigma', tsum_fintype]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun c => ?_
    let Mark := Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))
    let R (v : Fin (r+1) ⊕ Mark) :=
      ∑' zx, if v.isRight then row r d u ⟨owner, ⟨h, c, v⟩, zx⟩ else 0
    change (∑' v, R v) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, tsum_fintype]
    simp only [R, Sum.isRight_inl, Bool.false_eq_true, ite_false, tsum_zero, Finset.sum_const_zero,
      zero_add, Sum.isRight_inr, ite_true, ENNReal.tsum_prod', col,
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    rfl
  refine tsum_congr fun r => ?_
  calc
    _ = ∑' d : SourceRGVacuumColorDatum (r+1), ∑' u : Pt, ∑ owner, ∑ h, ∑' c, col r d u owner c h :=
      tsum_congr fun d => tsum_congr (hgroup r d)
    _ = ∑ owner, ∑' d : SourceRGVacuumColorDatum (r+1), ∑' u : Pt, ∑ h, ∑' c, col r d u owner c h := by
      simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ = _ := by
      refine Finset.sum_congr rfl fun owner _ => ?_
      calc
        _ = ∑' d, ∑' c : Fin (r+1) → Item5InputComponent, ∑' u : Pt, ∑ h, col r d u owner c h := by
          refine tsum_congr fun d => ?_
          simp_rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact ENNReal.tsum_comm
        _ = ∑' c : Fin (r+1) → Item5InputComponent, ∑' d, ∑' u : Pt, ∑ h, col r d u owner c h :=
          ENNReal.tsum_comm
        _ = _ := tsum_congr fun _ => tsum_congr fun _ => Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

/-- Group the child part of the last switch by its marked child and
its selected component tuple before counting Wick colours. -/
theorem packet9_lastVacuumChildMass_eq_componentSum
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ) (κ τ : ℝ) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (u : Pt) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      (∏ i, ‖A i (out.1.val i)‖ₑ) * Item5Observation.weightedVacuumRow X Y j F κ τ false ∅
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    packet9RouteBLastVacuumMassByMark P Q j F A κ τ false =
      ∑' r : ℕ, ∑ owner : Fin (m+1) → Fin (r+1), ∑ k : Fin (r+1), ∑' c : Fin (r+1) → Item5InputComponent,
        ∑' d : SourceRGVacuumColorDatum (r+1), ∑ h : ChannelIx d.family,
          ∑' (u : Pt) (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
              (x : {x : Fin (r+1) → Pt // x (owner 0) = 0}),
            row r d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ := by
  intro X Y row
  unfold packet9RouteBLastVacuumMassByMark
  let col (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (u : Pt)
      (owner : Fin (m+1) → Fin (r+1)) (k : Fin (r+1)) (c : Fin (r+1) → Item5InputComponent)
      (h : ChannelIx d.family) :=
    ∑' z, ∑' x, row r d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
  have hgroup (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (u : Pt) :
      (∑' v : Item5VacuumRootedLabel d m, if v.2.1.2.2.isRight = false then row r d u v else 0) =
        ∑ owner, ∑ k, ∑' c, ∑ h, col r d u owner k c h := by
    let f (v : Item5VacuumRootedLabel d m) := if v.2.1.2.2.isRight = false then row r d u v else 0
    have H := vacuumRootedSum_inherited d f (fun _ _ _ _ _ => by simp [f])
    simpa only [f, Sum.isRight_inl, ite_eq_left rfl, ite_true, col] using H
  refine tsum_congr fun r => ?_
  calc
    _ = ∑' d : SourceRGVacuumColorDatum (r+1), ∑' u : Pt, ∑ owner, ∑ k, ∑' c, ∑ h,
        col r d u owner k c h := tsum_congr fun d => tsum_congr (hgroup r d)
    _ = ∑ owner, ∑ k, ∑' d : SourceRGVacuumColorDatum (r+1), ∑' u : Pt, ∑' c, ∑ h,
        col r d u owner k c h := by simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ = _ := by
      refine Finset.sum_congr rfl fun owner _ => Finset.sum_congr rfl fun k _ => ?_
      calc
        _ = ∑' d, ∑' c : Fin (r+1) → Item5InputComponent, ∑' u : Pt, ∑ h, col r d u owner k c h :=
          tsum_congr fun _ => ENNReal.tsum_comm
        _ = ∑' c : Fin (r+1) → Item5InputComponent, ∑' d, ∑' u : Pt, ∑ h, col r d u owner k c h :=
          ENNReal.tsum_comm
        _ = _ := tsum_congr fun _ => tsum_congr fun _ => Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

end TiltedIsing.Impl.RG.Weak51
end
