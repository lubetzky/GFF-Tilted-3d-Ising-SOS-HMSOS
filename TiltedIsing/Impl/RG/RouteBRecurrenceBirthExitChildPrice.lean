-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumBirthSlice

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthSiblingSide
import TiltedIsing.Impl.RG.RouteBVacuumSourcedPrice
import Mathlib.Tactic

/-! # Degree price for the selected sourced child of a scalar birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The marked child at the last scalar switch pays its degree price
against the local and divisor difference on its own tested subword.
The source engineering factor cancels before summing the restored tests. -/
theorem packet9_vacuumBirthSourcedChild_eq_pricedSlice
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (z : ∀ t, Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (u : Pt)
    (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let s := infraredScale D.shell j
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl i⟩, z, x⟩
    S.word ≠ [] →
      ENNReal.ofReal (b ^ S.degree / S.degree.factorial * s ^ ((S.degree : ℝ) / 2)) *
        (ENNReal.ofReal (s ^ jetWordOrder S.legs) *
          Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep) =
      packet9VacuumSourcedSlice d owner i (packet9SourcedBirthCutoffInput X Y j F τ keep)
        κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
  intro X Y s S v hword
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let sourcePrice := ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2))
  let degreePrice := ENNReal.ofReal (b ^ S.degree / S.degree.factorial * s ^ ((S.degree : ℝ) / 2))
  let jetPrice := ENNReal.ofReal (s ^ jetWordOrder S.legs)
  have hprice : Item5VacuumRootedLabel.childRequestWeight S b s = sourcePrice * (degreePrice * jetPrice) := by
    have hdim : -engineeringDimension S.degree S.word.length =
        ((S.degree : ℝ) / 2) + ((S.word.length : ℝ) - 2) := by
      unfold engineeringDimension
      ring
    unfold Item5VacuumRootedLabel.childRequestWeight sourcePrice degreePrice jetPrice
    rw [hdim, Real.rpow_add hs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hread := packet9_vacuumBirthSourcedChild_eq_testedSlice
    P Q j d owner h c i z x u F κ τ hb keep hc hword
  change Item5VacuumRootedLabel.childRequestWeight S b s * _ = sourcePrice * _ at hread
  rw [hprice, mul_assoc, mul_assoc degreePrice] at hread
  have hpos : sourcePrice ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne'
  have htop : sourcePrice ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancel := congrArg (fun M : ENNReal => sourcePrice⁻¹ * M) hread
  simpa only [← mul_assoc sourcePrice⁻¹, ENNReal.inv_mul_cancel hpos htop, one_mul] using hcancel

/-- An untouched sourced sibling of the final child mark keeps the
tested slice and incoming divisor of its own chronological side. -/
theorem packet9_vacuumBirthSibling_eq_pricedSlice
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hi : i ≠ k) (z : ∀ t, Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (u : Pt)
    (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let Z := if i < k then Y else X
    let H : Hist j := fun a => Z.history a.val
    let U := packet9SourcedCutoffInput (D := D) H (Z.source j) F τ keep (Z.addressRemainder j)
    let s := infraredScale D.shell j
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
      ENNReal.ofReal (b ^ S.degree / S.degree.factorial * s ^ ((S.degree : ℝ) / 2)) *
        (ENNReal.ofReal (s ^ jetWordOrder S.legs) *
          Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep) =
      ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
        packet9VacuumSourcedSlice d owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
  intro Z H U s S v hword hζ
  rw [Item5VacuumRootedLabel.childMass_sibling_eq_diagonal X Y j d owner h c k i hi z x u F κ τ keep]
  have hRead := packet9_vacuumInheritedSourcedChild_eq_pricedSlice
    Z Z j d owner h c k i z x rfl rfl u F κ τ hb keep hc hword hζ
  simpa only [ite_eq_right hi, ite_self] using hRead

end TiltedIsing.Impl.RG.Weak51
end
