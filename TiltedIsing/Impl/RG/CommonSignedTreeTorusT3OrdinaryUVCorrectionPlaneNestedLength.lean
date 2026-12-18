-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneUnaryRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPrimitiveLength

/-! # Lengths on the original plane unary parent -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped Classical

/-- The displacement passed to the external kernel by the physical
plane fast window. Its output generator encodes the negative of the
raw spatial coordinate, whereas the primitive site is expressed in
Kasteleyn mode coordinates. -/
@[expose] def uvPlaneFastPatchDisplacement {d : ℕ}
    (sites : ℕ ≃ HexCoord) (a : HexVertex) (j : Fin (2 * d)) : Pt :=
  let x := -(firstTreeWindowOutput sites d j).2
  let y := torusFirstStepModeCoordinates a.1
  if a.2 then x - y else y - x

/-- Length of a fast child on the plane. This includes the primitive
connecting trees, selected fast lines and ordered outgoing patch
displacements. The prescribed on-site compensator has length zero. -/
@[expose] noncomputable def UVPlaneFastRawAddress.length
    {P : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {d : ℕ}
    (sites : ℕ ≃ HexCoord) : UVPlaneFastRawAddress P O d → ℝ
  | .inl _ => 0
  | .inr ⟨_, _, A, h⟩ =>
    let input := Subtype.val ∘ A
    let label := firstTreeInputSlotLabel (vacuumBarePlanarWords input)
    let role := firstTreeChoiceRole (fun j => !(label j).2) h.1.val
    physicalT3PlaneOuterPrimitiveLength input h + ∑ i,
      let a := label (firstTreeRoleExternalSlot role h.1.property i)
      firstIntegrationLatticeLength (uvPlaneFastPatchDisplacement sites a (h.2.2.2 i))

/-- The lower correcting forest adds its actual selected lengths to
those of the original fast children. It uses the original planar
internal assignments and no shortest quotient representatives. -/
@[expose] noncomputable def UVPlaneDatumAddress.length {F : PhysicalT3PlaneShellCutoff}
    {s : ℕ} {d : JetKernelOneStepColorDatum (s+1)} {H : Type*}
    (childLength : H → ℝ) (h : UVPlaneDatumAddress F d H) : ℝ :=
  let z := h.1.2.2.1.val
  let L (i j : Fin d.pairs) :=
    firstIntegrationLatticeLength ((z (Fin.castAdd d.pairs i)).2 - (z (Fin.natAdd d.pairs j)).2)
  (∑ i, childLength (h.2 i)) + vacuumPlanarContractionLength L h.1.2.2.2.2.val

/-- The total plane length before the unary upper test, using the
original nested history. A unary upper vertex has no selected tree
edge. Its pair remains in the upper weight. -/
@[expose] noncomputable def UVPlaneQuartetNestedAddress.length {F : PhysicalT3PlaneShellCutoff}
    {H : Type*} (childLength : H → ℝ) : UVPlaneQuartetNestedAddress F H → ℝ
  | .inl h => childLength h
  | .inr (.inl ⟨_, h⟩) => h.length childLength
  | .inr (.inr ⟨_, h⟩) => h.length childLength

/-- Split the original plane unary expansion at its own nested length.
The original upper pairing, all lower grouped BBF factors, and the
ordered test are still in the summand on each side of the cut. -/
theorem uvUnaryPlaneParent_sum_nestedRows_eq_short_add_long
    {F : PhysicalT3PlanePrefixCutoff} {P : Finset TorusFirstTreesPlanarInput}
    {O : Finset ℕ} {d : ℕ} {ι : Type*} [DecidableEq ι] {p : Fin 2 → ℝ × ℝ}
    (gc : JetKernelOneStepPairingData p)
    (tag : TorusFirstTreesPlanarInput → ι) (sites : ℕ ≃ HexCoord)
    (row : UVPlaneFastRawAddress P O d → SourceWord → (n : ℕ) →
      (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (ν : Option ι →₀ ℕ) (u : Fin 2 → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (test : (Fin 2 → JetLeg × Pt) → Equiv.Perm (Fin 4) → ℂ) (R : ℝ) :
    let A := UVPlaneUpperAddress (F.shell 0)
    let H := UVPlaneQuartetNestedAddress F.correction (UVPlaneFastRawAddress P O d)
    let value (a : A) (h : H) :=
      if h.multidegree (UVPlaneFastRawAddress.multidegree tag) = ν then
        a.testFactor u g test * h.weight gc row (a.quartet u) (fun _ _ => 1)
      else 0
    let len (h : H) := h.length (UVPlaneFastRawAddress.length sites)
    (∑ a : A, ∑ h : H, value a h) =
      (∑ a : A, ∑ h ∈ Finset.univ.filter (fun h : H => len h < R), value a h) +
      ∑ a : A, ∑ h ∈ Finset.univ.filter (fun h : H => R ≤ len h), value a h := by
  intro A H value len
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : H => len h < R) (value a)]
  simp only [not_lt]

end TiltedIsing.Impl.RG.Packet3
