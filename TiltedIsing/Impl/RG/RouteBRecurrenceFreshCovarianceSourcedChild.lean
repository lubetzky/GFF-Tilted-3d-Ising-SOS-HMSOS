-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceColumns
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSourcedChild

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyLabels
import TiltedIsing.Impl.RG.RouteBFieldSourcedSlice

/-! # The sourced child at a covariance-marked branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- A covariance mark changes the parent. Its sourced children have
the complete prepared input of the new chronological side, retaining
their original cutoff, profiles and colour masks. -/
theorem packet9_fieldCovarianceSourcedRequest_pricedSlice
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (mark : Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)))
    (i : Fin (r + 2)) (u : Pt) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family pivot owner u z x i
    let H : Hist j := fun a => Y.history a.val
    let s := infraredScale D.shell j
    let U := packet9SourcedCutoffInput (D := D) H (Y.source j) F τ keep (Y.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
      s ^ jetWordOrder S.legs) *
      (∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
    ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
      packet9FieldSourcedSlice d pivot owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
  intro v S H s U hw hζ
  obtain ⟨k, hk⟩ := exists_ne i
  let v' : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
  rw [rootedRequestMass_covariance_tsum_eq_diagonalSibling X Y j d pivot π owner h c z x mark
    k i hk.symm F κ τ keep u]
  have hread := packet9_fieldInheritedSourcedRequest_pricedSlice Y Y j d pivot v' k i
    rfl rfl rfl u F κ τ b hb keep hc hw hζ
  simpa only [hk.symm, ite_false, ite_self] using hread

end TiltedIsing.Impl.RG.Weak51
end
