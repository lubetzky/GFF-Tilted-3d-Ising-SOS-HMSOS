-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumSourcedSlice

import Mathlib.Tactic

/-! # Sourced child prices at a fresh scalar covariance mark -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- For a fresh line or cofactor mark, a sourced child pays its actual
new-side slice. The field weight is independent of the number of
sources in the child, which are already tested on the slice. -/
theorem packet9_vacuumCovarianceSourcedChild_eq_pricedSlice
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (k : Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (u : Pt)
    (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let s := infraredScale D.shell j
    let H : Hist j := fun a => Y.history a.val
    let U := packet9SourcedCutoffInput (D := D) H (Y.source j) F τ keep (Y.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2)) *
      (ENNReal.ofReal (s ^ jetWordOrder S.legs) *
        Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep) =
      ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
        packet9VacuumSourcedSlice d owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
  intro v S s H U hw hζ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let P := ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2))
  let g := ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2))
  let J := ENNReal.ofReal (s ^ jetWordOrder S.legs)
  let N := ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
  let W := Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))
  let a := ‖U S.word S.degree S.legs S.positions‖ * (b ^ S.degree / S.degree.factorial) *
    s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs
  let child := Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep
  let slice := packet9VacuumSourcedSlice d owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i)
  have hW : Item5VacuumRootedLabel.childRequestWeight S b s = P * (g * J) := by
    have he : -engineeringDimension S.degree S.word.length =
        ((S.degree : ℝ) / 2) + ((S.word.length : ℝ) - 2) := by
      unfold engineeringDimension
      ring
    unfold Item5VacuumRootedLabel.childRequestWeight P g J
    rw [he, Real.rpow_add hs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hchild := packet9_vacuumCovarianceChild_eq_testedCoverCoefficient
    X Y j d owner h c i k z x u F κ τ hb keep hc hw hζ
  change Item5VacuumRootedLabel.childRequestWeight S b s * child =
    if d.mask i S.legs then N * P * ENNReal.ofReal a * ENNReal.ofReal W else 0 at hchild
  have hslice : slice = if d.mask i S.legs then ENNReal.ofReal (a * W) else 0 :=
    packet9VacuumSourcedSlice_eq_childRequest d owner i U κ b s u z x
  have hprod : P * (g * (J * child)) = P * (N * slice) := by
    rw [← mul_assoc g, ← mul_assoc P, ← hW, hchild, hslice]
    split_ifs
    · have ha : 0 ≤ a := by unfold a; positivity
      rw [show ENNReal.ofReal (a * W) = ENNReal.ofReal a * ENNReal.ofReal W from
        ENNReal.ofReal_mul ha]
      ac_rfl
    · simp only [mul_zero]
  have hP₀ : P ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne'
  change g * (J * child) = N * slice
  have hcancel := congrArg (fun e : ENNReal => P⁻¹ * e) hprod
  simpa only [← mul_assoc P⁻¹, ENNReal.inv_mul_cancel hP₀ ENNReal.ofReal_ne_top, one_mul] using hcancel

end TiltedIsing.Impl.RG.Weak51
end
