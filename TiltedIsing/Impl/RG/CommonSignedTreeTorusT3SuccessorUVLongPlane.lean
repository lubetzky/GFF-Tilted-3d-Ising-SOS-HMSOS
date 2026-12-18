-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots

/-! # Lengths on the independent unary plane UV evaluator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The UV tree on one planar primitive uses that input's original
support and the four (or other retained number of) outgoing displacements
to the ordered window labels. No quotient section enters this length. -/
@[expose] noncomputable def physicalT3UnaryPlaneUVLength
    {d : ℕ} (sites : ℕ ≃ HexCoord) (P : Fin 1 → TorusFirstTreesPlanarInput)
    (h : PhysicalFieldBarePlanarHistory P d) : ℝ :=
  let word := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => !(label j).2) h.1.val
  vacuumInputConnectingLength (P 0) + ∑ i,
    let a := label (firstTreeRoleExternalSlot role h.1.property i)
    let x := (firstTreeWindowOutput sites d (h.2.2.2 i)).2
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates (if a.2 then x - a.1 else a.1 - x))

/-- Split the independent plane outer coefficient directly on its BBF
addresses. Equality at the quarter-systole is in the long sum. Both
filtered sums evaluate the original signed amplitude on every address. -/
theorem physicalT3_planeUnaryUVOrder_eq_short_add_long
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (weights : LiquidHoneycombWeights)
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (inputs : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2 * d)))
    (sites : ℕ ≃ HexCoord) (T : RGTorusShape) :
    let R := physicalT3PlaneOuterOrderRows D β ξ weights C loc emit inputs 0 [] I
    let len (a : R.Index) := physicalT3UnaryPlaneUVLength sites (Subtype.val ∘ a.1) a.2.2
    letI : Fintype R.Index := R.finite
    (physicalT3PlaneOuterOrder D β ξ weights C loc emit inputs 0 [] I) =
      (∑ a ∈ Finset.univ.filter (fun a : R.Index => len a < vacuumTreeSystole T / 4), R.amplitude a) +
      (∑ a ∈ Finset.univ.filter (fun a : R.Index => vacuumTreeSystole T / 4 ≤ len a), R.amplitude a) := by
  intro R len
  let : Fintype R.Index := R.finite
  rw [← physicalT3PlaneOuterOrderRows_total]
  change R.total = _
  simp only [← not_lt]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a : R.Index => len a < vacuumTreeSystole T / 4) R.amplitude).symm

/-- The independent unary address reads the covariance and the ordered
outgoing wave evaluated at its own lattice slots. A finite dictionary
must agree with the specified plane wave on the retained input support. -/
theorem physicalT3_planeUnaryUVOrder_amplitude_of_siteReadout
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (weights : LiquidHoneycombWeights)
    {n d : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (wave : HexVertex → GeneratorSpace d)
    (f : Pt → ℂ) (inputs : Finset TorusFirstTreesPlanarInput) (U : Finset (Fin (2 * d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (hwave : ∀ P ∈ inputs, ∀ x ∈ P.support,
      emit (if x.2 then whiteVector (loc x) else blackVector (loc x)) = wave x)
    (P : ↥inputs) (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P.val) d) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun a b => f (site a - site b)
    let R := physicalT3PlaneOuterOrderRows D β ξ weights C loc emit inputs 0 [] U
    let word := vacuumBarePlanarWords (fun _ : Fin 1 => P.val)
    let label := firstTreeInputSlotLabel word
    R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩ =
      vacuumPlanarAllocatedAmplitude D β ξ weights P.val [] *
        torusFirstStepBBFCoordinateEntry
          (fun a b => f (torusFirstStepModeCoordinates (label a).1 -
            torusFirstStepModeCoordinates (label b).1))
          (firstTreeInputWordFamily word) (fun j => !(label j).2) id id (wave ∘ label) U h := by
  intro C R word label
  have hmem (i : Fin (Fintype.card (FirstTreeInputSlot word))) : label i ∈ P.val.support := by
    let v := (firstTreeInputSlotEnum word i).1
    exact (vacuumPlanar_bareWords_mem_iff_support (fun _ : Fin 1 => P.val) v (label i)).mp
      (List.get_mem _ _)
  have hC : C.submatrix (loc ∘ label) (loc ∘ label) = fun a b =>
      f (torusFirstStepModeCoordinates (label a).1 - torusFirstStepModeCoordinates (label b).1) := by
    funext a b
    exact congrArg f (congrArg₂ Sub.sub (hsite _ P.property _ (hmem a)) (hsite _ P.property _ (hmem b)))
  let wave' (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
  have hw : wave' ∘ label = wave ∘ label := funext fun i => hwave _ P.property _ (hmem i)
  change ((Nat.factorial 0 : ℂ)⁻¹ * (Nat.factorial 1 : ℂ)⁻¹ *
    (∏ i : Fin 1, vacuumPlanarAllocatedAmplitude D β ξ weights P.val
      (sourceAllocatedDirections Fin.elim0 (([] : SourceWord).get) i))) *
    torusFirstStepBBFCoordinateEntry (C.submatrix (loc ∘ label) (loc ∘ label))
      (firstTreeInputWordFamily word) (fun j => !(label j).2) id id (wave' ∘ label) U h = _
  rw [hC, hw]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    Fin.prod_univ_one, sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil]

end TiltedIsing.Impl.RG.Packet3
