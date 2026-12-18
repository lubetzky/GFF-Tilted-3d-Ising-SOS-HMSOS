-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumSourcedSlice

import Mathlib.Tactic

/-! # Incoming price for an inherited vacuum source allocation -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- An actual sourced child of an inherited scalar row, either marked
or untouched, pays its complete tested slice and incoming field
normalization. After removing the source engineering power from
the request weight, its price is the positive-field degree weight. -/
theorem packet9_vacuumInheritedSourcedChild_eq_pricedSlice
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hH : Y.history j = X.history j) (hΓ : Y.source j = X.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let s := infraredScale D.shell j
    let H : Hist j := fun a => X.history a.val
    let U := if i = k then packet9RemainderCutoffKernel D F τ keep (X.addressRemainderChange Y j)
      else packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep
        (if i < k then Y.addressRemainder j else X.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2)) *
      (ENNReal.ofReal (s ^ jetWordOrder S.legs) *
        Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep) =
      ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
        packet9VacuumSourcedSlice d owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
  intro v S s H U hw hζ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let P := ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2))
  let N := ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
  let a := ‖U S.word S.degree S.legs S.positions‖ * (b ^ S.degree / S.degree.factorial) *
    s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs
  let W := Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))
  let mass := Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep
  have hchild : Item5VacuumRootedLabel.childRequestWeight S b s * mass =
      if d.mask i S.legs then N * P * ENNReal.ofReal a * ENNReal.ofReal W else 0 := by
    by_cases hi : i = k
    · subst i
      let R := packet9RemainderCutoffKernel D F τ keep (X.addressRemainderChange Y j)
      have hU : U = R := by simp only [U, R, ite_true]
      have hread : Item5VacuumRootedLabel.childRequestWeight S b s * mass =
          if c k = .regular ∧ d.mask k S.legs then
            (P * ENNReal.ofReal (‖R S.word S.degree S.legs S.positions‖ *
              (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
              s ^ jetWordOrder S.legs)) * ENNReal.ofReal W * N
          else 0 :=
        packet9_vacuumInheritedChild_eq_testedCoverCoefficient X Y j d owner h c k z x
          hH hΓ u F κ τ hb keep
      rw [← hU, hc] at hread
      simp only [true_and] at hread
      change _ = (if d.mask k S.legs then (P * ENNReal.ofReal a) * ENNReal.ofReal W * N
        else 0) at hread
      rw [hread]
      split_ifs <;> ac_rfl
    · let R := packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep
        (if i < k then Y.addressRemainder j else X.addressRemainder j)
      have hU : U = R := by simp only [U, R, hi, ite_false]
      have hread : Item5VacuumRootedLabel.childRequestWeight S b s * mass =
          if d.mask i S.legs then N * P *
            ENNReal.ofReal (‖R S.word S.degree S.legs S.positions‖ *
              (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
              s ^ jetWordOrder S.legs) * ENNReal.ofReal W else 0 :=
        packet9_vacuumInheritedSibling_eq_testedCoverCoefficient X Y j d owner h c i k hi
          z x hH hΓ u F κ τ hb keep hc hw hζ
      rw [← hU] at hread
      exact hread
  let slice := packet9VacuumSourcedSlice d owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i)
  have hslice : (if d.mask i S.legs then N * P * ENNReal.ofReal a * ENNReal.ofReal W else 0) =
      P * (N * slice) := by
    have hsliceRead : slice = if d.mask i S.legs then ENNReal.ofReal (a * W) else 0 :=
      packet9VacuumSourcedSlice_eq_childRequest d owner i U κ b s u z x
    rw [hsliceRead]
    by_cases hm : d.mask i S.legs
    · have ha : 0 ≤ a := by unfold a; positivity
      simp only [hm, ite_true]
      change N * P * ENNReal.ofReal a * ENNReal.ofReal W = P * (N * ENNReal.ofReal (a * W))
      rw [ENNReal.ofReal_mul ha]
      ac_rfl
    · simp only [hm, ite_false, mul_zero]
  let g := ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2))
  let J := ENNReal.ofReal (s ^ jetWordOrder S.legs)
  have he : Item5VacuumRootedLabel.childRequestWeight S b s = P * (g * J) := by
    have hdim : -engineeringDimension S.degree S.word.length =
        ((S.degree : ℝ) / 2) + ((S.word.length : ℝ) - 2) := by
      unfold engineeringDimension
      ring
    unfold Item5VacuumRootedLabel.childRequestWeight P g J
    rw [hdim, Real.rpow_add hs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hP : P ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne'
  have hPtop : P ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : P * (g * (J * mass)) = P * (N * slice) := by
    rw [← mul_assoc g, ← mul_assoc P, ← he]
    exact hchild.trans hslice
  change g * (J * mass) = N * slice
  have hcancel := congrArg (fun e : ENNReal => P⁻¹ * e) heq
  simpa only [← mul_assoc P⁻¹, ENNReal.inv_mul_cancel hP hPtop, one_mul] using hcancel

end TiltedIsing.Impl.RG.Weak51
end
