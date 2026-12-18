-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlanePrepared
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowReadout
import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointCoordinates

/-! # Labelled primitive plane occurrences in the ordered outer input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The finite primitive outer evaluator on a single exterior coordinate,
with independent activities and every original source direction. -/
@[expose] noncomputable def physicalT3PlaneOuterOrder
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (k : ℕ) (w : SourceWord)
    (I : Finset (Fin (2*d))) : ℂ :=
  let log (t : Fin w.length → ℂ) :=
    let Y := ∑ P ∈ A, vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude
      D β ξ weights w.get t) P
    (monomialBasis d).coord I (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C)
        (ExteriorAlgebra.map (LinearMap.id.prod emit) Y)) (k+1))
  (w.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ w.length log 0 (fun i => Pi.single i 1)

/-- At this order retain each physical plane tuple, its allocation and
its original BBF history before evaluating the emitted coordinate. -/
@[expose] noncomputable def physicalT3PlaneOuterOrderRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (k : ℕ) (w : SourceWord)
    (I : Finset (Fin (2*d))) : PhysicalT3PlaneRows :=
  let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
  PhysicalT3PlaneRows.bind fun P : Fin (k+1) → A =>
    let tuple := Subtype.val ∘ P
    let word := vacuumBarePlanarWords tuple
    let label := firstTreeInputSlotLabel word
    let M := C.submatrix (loc ∘ label) (loc ∘ label)
    PhysicalT3PlaneRows.bind fun owner : Fin w.length → Fin (k+1) =>
      ⟨PhysicalFieldBarePlanarHistory tuple d, inferInstance, fun h =>
        (w.length.factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ *
          (∏ i, vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val
            (sourceAllocatedDirections owner w.get i)) *
          torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
            (fun l => !(label l).2) id id (wave ∘ label) I h⟩

/-- The finite primitive identity for an arbitrary ordered word,
including the empty word. No exterior coefficient is used to recover
a sign or an endpoint label. -/
theorem physicalT3PlaneOuterOrderRows_total
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (k : ℕ) (w : SourceWord)
    (I : Finset (Fin (2*d))) :
    (physicalT3PlaneOuterOrderRows D β ξ weights C loc emit A k w I).total =
      physicalT3PlaneOuterOrder D β ξ weights C loc emit A k w I := by
  unfold physicalT3PlaneOuterOrderRows physicalT3PlaneOuterOrder
  simp only [PhysicalT3PlaneRows.total_bind]
  exact (physicalT3PlanarWindow_fieldLogOrder_eq_allocatedSum D β ξ weights w.get
    (k := k) C loc emit A I).symm

/-- Read a physical support in the native exterior basis. The signed
coordinate transport also gives zero outside the finite output window. -/
@[expose] noncomputable def physicalT3PlaneOuterSupport [LinearOrder FieldOccurrence] {d : ℕ}
    (sites : ℕ ≃ HexCoord) (read : Finset (Fin (2*d)) → ℂ) (I : Finset FieldOccurrence) : ℂ :=
  ∑ U : Finset (Fin (2*d)),
    if U.image (firstTreeWindowOutput sites d) = I then
      read U * initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U)
    else 0

/-- This coordinate uses the actual plane occurrence embedding and its
exterior sign. -/
theorem physicalT3PlaneOuterSupport_eq_coordinate [LinearOrder FieldOccurrence] {d : ℕ}
    (sites : ℕ ≃ HexCoord) (Z : Algebra d) (I : Finset FieldOccurrence) :
    physicalT3PlaneOuterSupport sites (fun U => (monomialBasis d).coord U Z) I =
      initialEndpoint_exteriorBasis.coord I
        (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d) Z) := by
  unfold physicalT3PlaneOuterSupport
  rw [initialEndpoint_windowInteraction, map_sum]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hU : U.image (firstTreeWindowOutput sites d) = I
  · simp [hU, Module.Basis.coord_apply, Module.Basis.repr_self]
  · have hne : I ≠ U.image (firstTreeWindowOutput sites d) := Ne.symm hU
    simp [hU, hne, Module.Basis.coord_apply, Module.Basis.repr_self]

private noncomputable def outerSupportRows [LinearOrder FieldOccurrence] {d : ℕ}
    (sites : ℕ ≃ HexCoord) (R : Finset (Fin (2*d)) → PhysicalT3PlaneRows)
    (I : Finset FieldOccurrence) : PhysicalT3PlaneRows :=
  PhysicalT3PlaneRows.bind fun U : Finset (Fin (2*d)) =>
    if U.image (firstTreeWindowOutput sites d) = I then
      (R U).scale (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U))
    else PhysicalT3PlaneRows.empty

private theorem outerSupportRows_total [LinearOrder FieldOccurrence] {d : ℕ}
    (sites : ℕ ≃ HexCoord) (R : Finset (Fin (2*d)) → PhysicalT3PlaneRows)
    (read : Finset (Fin (2*d)) → ℂ) (h : ∀ U, (R U).total = read U)
    (I : Finset FieldOccurrence) :
    (outerSupportRows sites R I).total = physicalT3PlaneOuterSupport sites read I := by
  unfold outerSupportRows physicalT3PlaneOuterSupport
  rw [PhysicalT3PlaneRows.total_bind]
  refine Finset.sum_congr rfl fun U _ => ?_
  split <;> simp only [PhysicalT3PlaneRows.total_scale, h, mul_comm,
    PhysicalT3PlaneRows.total_empty]

/-- Lift finite exterior support coefficients into the native ordered
raw units and include the source-free compensator. -/
@[expose] noncomputable def physicalT3PlaneOuterRaw [LinearOrder FieldOccurrence]
    {d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (O : Finset ℕ)
    (read : ℕ → SourceWord → Finset (Fin (2*d)) → ℂ) (w : SourceWord) : Raw :=
  sourceRGRawAdd
    (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun I => ∑ k : O, physicalT3PlaneOuterSupport sites (read k.val w) I) p))
    (if w = [] then J.value else fun _ _ _ => 0)

/-- Preserve the primitive addresses under ordered support evaluation,
with the native ordering sign and Fermi phase. The constant insertion
has a separate address. -/
noncomputable def physicalT3PlaneOuterRawRows [LinearOrder FieldOccurrence]
    {d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (O : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2*d)) → PhysicalT3PlaneRows) :
    PhysicalT3PlaneCoefficientRows :=
  fun w n a x =>
    let v := initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)
    let phase := infraredFermiPhase p (fun i => (a i).1) x
    let primitive :=
      if 2 ≤ n ∧ ∀ i, (a i).2 = JetMultiIndex.zero then
        (PhysicalT3PlaneRows.bind fun k : O =>
          outerSupportRows sites (R k.val w) (Finset.univ.image v)).scale
          (initialEndpoint_orderingSign v * phase)
      else PhysicalT3PlaneRows.empty
    let compensation :=
      if w = [] then PhysicalT3PlaneRows.single (J.value n a x) else PhysicalT3PlaneRows.empty
    primitive.add compensation

/-- Ordered support evaluation distributes through the primitive
finite sum in the same units as the UV correction. -/
theorem physicalT3PlaneOuterRawRows_total_of_orderTotals [LinearOrder FieldOccurrence]
    {d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (O : Finset ℕ)
    (read : ℕ → SourceWord → Finset (Fin (2*d)) → ℂ)
    (R : ℕ → SourceWord → Finset (Fin (2*d)) → PhysicalT3PlaneRows)
    (h : ∀ k w i, (R k w i).total = read k w i) (w : SourceWord) (n a x) :
    (physicalT3PlaneOuterRawRows J sites O R w n a x).total =
      physicalT3PlaneOuterRaw J sites O read w n a x := by
  simp only [physicalT3PlaneOuterRawRows, physicalT3PlaneOuterRaw, sourceRGRawAdd,
    PhysicalT3PlaneRows.total_add, coefficientRgZeroJetRaw]
  congr 1
  · split
    · have hs (k : O) (I : Finset FieldOccurrence) :=
        outerSupportRows_total sites (R k.val w) (read k.val w) (h k.val w) I
      simp only [PhysicalT3PlaneRows.total_scale, PhysicalT3PlaneRows.total_bind,
        coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, hs]
      have hImage (eq : DecidableEq FieldOccurrence) (v : Fin n → FieldOccurrence) :
          @Finset.image _ _ eq v Finset.univ =
            @Finset.image _ _ (Classical.decEq FieldOccurrence) v Finset.univ :=
        congrArg (fun eq => @Finset.image _ _ eq v Finset.univ) (Subsingleton.elim _ _)
      simp only [hImage]
      exact mul_right_comm _ _ _
    · exact PhysicalT3PlaneRows.total_empty
  · split <;> simp only [PhysicalT3PlaneRows.total_single, PhysicalT3PlaneRows.total_empty]

/-- At an original production address and a literal child slot, the
masked prepared coefficient equals the sum on the nested plane fibre.
The address supplies the child's ordered source subsequence, legs and
positions, including those used by residual pairings. -/
theorem physicalT3PlanePreparedChild_total_of_outerTotals {s q n : ℕ}
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p) (outer : SourceWord → Raw)
    (R : PhysicalT3PlaneCoefficientRows)
    (h : ∀ w n b y, (R w n b y).total = outer w n b y) (k : ℕ)
    {a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)} {word : SourceWord}
    {W : Finset (Fin (q + q) → JetLeg × Pt)}
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : PhysicalT3ProductionVertex a word W) (i : Fin (s + 1)) :
    let y := physicalT3PlaneChildWord α x v i
    let input := physicalT3PlanePrepared D F H l gc outer k
    let rows := physicalT3PlanePreparedRows D F H l gc R k
    (physicalT3PlaneVertexChild mask (fun _ => rows) α x v i).total =
      sourceRGRawMaskedInput a mask (fun j => input (subword word v.1 j))
        i (Prod.fst ∘ y) (Prod.snd ∘ y) := by
  intro y input rows
  have he := physicalT3PlanePreparedRows_total_of_outerTotals D F H l gc outer R h k
  by_cases hm : mask i (Prod.fst ∘ y)
  · rw [show physicalT3PlaneVertexChild mask (fun _ => rows) α x v i =
        rows (subword word v.1 i) (a.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y) by
          exact if_pos hm]
    exact (he (subword word v.1 i) (a.words i).length (Prod.fst ∘ y)
      (Prod.snd ∘ y)).trans (if_pos hm).symm
  · rw [show physicalT3PlaneVertexChild mask (fun _ => rows) α x v i =
        ⟨PEmpty, inferInstance, PEmpty.elim⟩ by exact if_neg hm]
    rw [sourceRGRawMaskedInput, if_neg hm]
    exact Finset.sum_of_isEmpty _

/-- The prepared child identity on the primitive plane window at one
pinned source image. The finite outer orders and the UV correction are
opened below the original masked slot. -/
theorem physicalT3PlanePrimitivePreparedChildAtImage [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D₀ : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) {p : Fin 2 → ℝ × ℝ}
    (J : JetKernel p) (gc : JetKernelOneStepPairingData p)
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (k : ℕ) (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (γ : Fin m → rgPeriodLattice T.basis) {s q r : ℕ}
    {a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + r)}
    {W : Finset (Fin (q + q) → JetLeg × Pt)}
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (α : Fin r → JetLeg) (x : Fin r → Pt)
    (v : PhysicalT3ProductionVertex a (List.ofFn (vacuumLiftedSourceEdge T w γ)) W)
    (i : Fin (s+1)) :
    let read := physicalT3PlaneOuterOrder D₀ β ξ weights C loc emit A
    let R := physicalT3PlaneOuterOrderRows D₀ β ξ weights C loc emit A
    let word := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let input := physicalT3PlanePrepared D F H l gc (physicalT3PlaneOuterRaw J sites O read) k
    let rows := physicalT3PlanePreparedRows D F H l gc (physicalT3PlaneOuterRawRows J sites O R) k
    let y := physicalT3PlaneChildWord α x v i
    (physicalT3PlaneVertexChild mask (fun _ => rows) α x v i).total =
      sourceRGRawMaskedInput a mask (fun j => input (subword word v.1 j))
        i (Prod.fst ∘ y) (Prod.snd ∘ y) := by
  intro read R word input rows y
  exact physicalT3PlanePreparedChild_total_of_outerTotals D F H l gc _ _
    (physicalT3PlaneOuterRawRows_total_of_orderTotals J sites O read R
      (physicalT3PlaneOuterOrderRows_total D₀ β ξ weights C loc emit A)) k mask α x v i

/-- The complete nested coefficient at a finite pinned image of the
specified primitive window and emitted coordinate dictionary. -/
theorem physicalT3PlanePrimitiveReadAtImage [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D₀ : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) {p : Fin 2 → ℝ × ℝ}
    (J : JetKernel p) (gc : JetKernelOneStepPairingData p)
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (k : ℕ) (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (γ : Fin m → rgPeriodLattice T.basis) (q : ℕ) (a : Fin q → JetLeg) (x : Fin q → Pt) :
    let read := physicalT3PlaneOuterOrder D₀ β ξ weights C loc emit A
    let R := physicalT3PlaneOuterOrderRows D₀ β ξ weights C loc emit A
    let v := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let cut := F.shell k
    let g := D.pair (H k)
    let input := physicalT3PlanePrepared D F H l gc (physicalT3PlaneOuterRaw J sites O read) k
    let rows := physicalT3PlanePreparedRows D F H l gc (physicalT3PlaneOuterRawRows J sites O R) k
    (cut.scalarRows g rows v).total = cut.scalarRead g input v ∧
      (cut.fieldRows g rows v q a x).total = cut.field g input v q a x := by
  intro read R v cut g input rows
  exact physicalT3PlaneReadAtImage_of_outerTotals D F H l gc _ _
    (physicalT3PlaneOuterRawRows_total_of_orderTotals J sites O read R
      (physicalT3PlaneOuterOrderRows_total D₀ β ξ weights C loc emit A)) k T w γ q a x

end TiltedIsing.Impl.RG.Packet3
