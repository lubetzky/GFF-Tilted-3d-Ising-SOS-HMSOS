-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVAbsorbedCorrectionRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativePairExpansion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticSelfSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickIntegratedHistory
import Mathlib.Tactic

/-! # The original UV history and image addresses by complete forest section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Weak51

local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The original input tuple and balanced role mask, constrained by
the retained input window and the required emitted degree. -/
abbrev UVNativeForestSection {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (k : ↥F.orders) (n : ℕ) :=
  Σ a : {a : Fin (k.val + 1) → TorusFirstTreesInput T J[T,E] // ∀ i, a i ∈ F.inputs},
    let l := firstTreeInputSlotLabel (physicalTorusOuterWords a.val)
    {p : TorusFirstStepBBFChoice (fun j => (l j).2 != 0) //
      firstTreeRoleCount (firstTreeChoiceRole (fun j => (l j).2 != 0) p.val) .external = n}

/-- All compatible tree and deletion histories of a fixed native
input tuple and balanced role mask. -/
abbrev UVNativeForestSectionHistories {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    {F : UVQuotientCutoff T E} {k : ↥F.orders} {n : ℕ} (a : UVNativeForestSection F k n) :=
  let word := physicalTorusOuterWords a.1.val
  let l := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (l j).2 != 0) a.2.val.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role a.2.val.property)
  JetKernelOneStepWickHistories f.blackVertex f.whiteVertex

noncomputable instance uvNativeForestSectionFintype {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (k : ↥F.orders) (n : ℕ) : Fintype (UVNativeForestSection F k n) := by
  unfold UVNativeForestSection
  infer_instance

noncomputable instance uvNativeForestSectionHistoriesFintype
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    {F : UVQuotientCutoff T E} {k : ↥F.orders} {n : ℕ} (a : UVNativeForestSection F k n) :
    Fintype (UVNativeForestSectionHistories a) := by
  unfold UVNativeForestSectionHistories JetKernelOneStepWickHistories
  infer_instance

/-- Keep the original tuple, mask, tree and deletion history. The
dummy Fourier assignment is forced and hence contributes one copy. -/
@[expose] def UVNativeForestSection.history {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    {F : UVQuotientCutoff T E} {k : ↥F.orders} {n : ℕ} (a : UVNativeForestSection F k n)
    (v : UVNativeForestSectionHistories a) : UVNativeWordHistory F k n :=
  ⟨⟨a.1.val, a.2.val, v.1, v.2, fun _ => 0⟩, a.1.property, rfl, a.2.property⟩

/-- The complete forest sections partition the native history type by
its original input tuple and balanced mask. Each forest and deletion
history has its own address, even when its evaluated weight agrees with
another history. -/
@[expose] def uvNativeWordHistoryEquiv_forestSections
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (k : ↥F.orders) (n : ℕ) :
    UVNativeWordHistory F k n ≃ Σ a : UVNativeForestSection F k n, UVNativeForestSectionHistories a where
  toFun h := ⟨⟨⟨h.val.1, h.property.1⟩, ⟨h.val.2.1, h.property.2.2⟩⟩,
    h.val.2.2.1, h.val.2.2.2.1⟩
  invFun a := a.1.history a.2
  left_inv h := by
    apply Subtype.ext
    show ⟨h.val.1, h.val.2.1, h.val.2.2.1, h.val.2.2.2.1, fun _ => 0⟩ = h.val
    let f (t : Fin (physicalT3OuterEmittedDegree h.val) → Fin (2 * 1)) :
        PhysicalTorusOuterHistory J[T,E] (k.val + 1) 1 :=
      ⟨h.val.1, h.val.2.1, h.val.2.2.1, h.val.2.2.2.1, t⟩
    exact (congrArg f h.property.2.1).symm
  right_inv := by
    rintro ⟨⟨⟨a, ha⟩, ⟨p, hp⟩⟩, S, v⟩
    rfl

/-- Sum on the native histories by first summing on the retained input
tuples and masks. The weight may include the original image and 
samples of each history. -/
theorem UVQuotientCutoff.sum_nativeWordHistory_eq_forestSections
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (k : ↥F.orders) (n : ℕ) (row : UVNativeWordHistory F k n → ℂ) :
    (∑ h, row h) = ∑ a : UVNativeForestSection F k n,
      ∑ v : UVNativeForestSectionHistories a, row (a.history v) := by
  let e := (uvNativeWordHistoryEquiv_forestSections F k n).symm
  calc
    _ = ∑ h, row (e h) := (e.sum_comp row).symm
    _ = _ := Fintype.sum_sigma _

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
