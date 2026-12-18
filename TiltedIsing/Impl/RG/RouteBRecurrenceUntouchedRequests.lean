-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedColumnReindex
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedProducts

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchCoordinates
import TiltedIsing.Impl.RG.RouteBFieldPins
public import TiltedIsing.Impl.RG.RouteBFieldSourcedSlice
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchEmptyEnvelope

/-! # The tested untouched column in its restored child coordinates -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel (rootedBranchFactor rootedBranchFactor_eq_zeroAnchor tsum_requestProduct)
open Item5UntouchedRootedLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum the original untouched Wick columns at a fixed restored placement.
The weighted requests factor after transport to their actual cutoffs.
The ordered profile factors remain on the restored edges. -/
theorem packet9_testedUntouchedCountedColumns_le_rootedRequestSums
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) :
    let a₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    let keep := fun _ : List (Option ℕ) => True
    let weight := ∏ i, ‖A i (p.2.val i)‖ₑ
    let row w := item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
      (X.unchangedWickTransport j m) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t u
      (a₀.originalColumn X j d w)
    (∑' w : (a₀.children X j d).Ix, row w * weight) ≤
      rootedBranchFactor X X j d pivot v.geometry κ b t τ 0 *
        (∏ i, ∑' a, rootedRequestMass X j d pivot v F κ τ i keep u a) * weight := by
  intro a₀ p keep weight row
  let C := rootedBranchFactor X X j d pivot v.geometry κ b t τ 0
  let I i := (rootedRequestFamily X j d pivot v 0 i).Ix
  let e : (a₀.children X j d).Ix ≃ ((i : Fin (r + 2)) → I i) :=
    Equiv.cast (children_Ix_eq_rootedRequests X j d pivot v 0)
  let mass (i : Fin (r + 2)) (w : I i) := rootedRequestMass X j d pivot v F κ τ i keep u w
  have hrow (w : (a₀.children X j d).Ix) : row w ≤ C * ∏ i, mass i (e w i) := by
    have h := (originalColumn_row_le_rootedRequest_products
      X j d pivot v u F ∅ hκ hb ht τ w).1
    rw [rootedBranchFactor_eq_zeroAnchor] at h
    exact h
  have hsum : (∑' w : (a₀.children X j d).Ix, row w) ≤ C * ∏ i, ∑' a, mass i a := calc
    _ ≤ ∑' w : (a₀.children X j d).Ix, C * ∏ i, mass i (e w i) := ENNReal.tsum_le_tsum hrow
    _ = C * ∏ i, ∑' a, mass i a := by
      rw [ENNReal.tsum_mul_left, e.tsum_eq (fun w => ∏ i, mass i (w i)), tsum_requestProduct mass]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left hsum weight

/-- Price a sourced untouched child at its own restored pivot, with
the complete prepared input on the same cutoff. The auxiliary label
is placed on a different child to read the diagonal sibling identity. -/
theorem packet9_untouchedSourcedRequest_pricedSlice
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (i : Fin (r + 2)) (u : Pt) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
    let S := item5RootedBranchChildRequest d.family pivot owner u z x i
    let H : Hist j := fun a => X.history a.val
    let s := infraredScale D.shell j
    let U := packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep (X.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
      s ^ jetWordOrder S.legs) *
      (∑' a, rootedRequestMass X j d pivot v F κ τ i keep u a) =
    ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
      packet9FieldSourcedSlice d pivot owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
  intro v S H s U hw hζ
  obtain ⟨k, hk⟩ := exists_ne i
  let v' : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
  rw [rootedRequestMass_tsum_eq_diagonalSibling X j d pivot π owner h c z x k i hk.symm F κ τ keep u]
  have hread := packet9_fieldInheritedSourcedRequest_pricedSlice X X j d pivot v' k i
    rfl rfl rfl u F κ τ b hb keep hc hw hζ
  simpa only [hk.symm, ite_false, ite_self] using hread

end TiltedIsing.Impl.RG.Weak51
end
