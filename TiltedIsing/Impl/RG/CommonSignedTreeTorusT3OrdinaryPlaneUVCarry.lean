-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneOuterFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly

/-! # The ordinary primitive through the independent plane UV correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The original empty-word primitive at connected order one in the
carry of the independently cut planar UV correction. The nested index is
the actual primitive tuple, its empty allocation, and its signed BBF
history. The prepared kernel at shell zero uses the initial field units.
The covariance-contracted terms of the correction occupy separate branches. -/
theorem physicalT3_ordinaryPlanePrepared_zero_quartic_carry_weight
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (weights : LiquidHoneycombWeights)
    (A : AdaptedInfraredCutoffData) (V J : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (gc : JetKernelOneStepPairingData A.shell.p)
    {m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (loc : HexVertex → Fin m)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (inputs : Finset TorusFirstTreesPlanarInput) (sites : ℕ ≃ HexCoord)
    (orders : Finset ℕ) (h₀ : 0 ∈ orders)
    (a : Fin 4 → JetLeg) (x : Fin 4 → Pt) (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    let v := initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)
    let R := physicalT3PlaneOuterOrderRows D β ξ weights C loc emit inputs
    let outer := physicalT3PlaneOuterRawRows J sites orders R
    let H := fun k => (PhysicalT2BulkHistory.state A V k).1
    let prepared := physicalT3PlanePreparedRows (physicalKernelChart A false) F H l gc outer 0 [] 4 a x
    ∀ (U : {U : Finset (Fin (2 * d)) //
      U.image (firstTreeWindowOutput sites d) = Finset.univ.image v})
      (P : ↥inputs) (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P.val) d),
      let e := physicalT3OrdinaryPlaneOuterFibreEquiv J sites orders R a x (by decide) ha
      let raw := e.symm (.inl ⟨⟨0, h₀⟩, U, ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩⟩)
      let row : prepared.Index := .inl (.inl (.inl (.inl raw)))
      let word := vacuumBarePlanarWords (fun _ : Fin 1 => P.val)
      let label := firstTreeInputSlotLabel word
      let wave (y : HexVertex) := emit (if y.2 then whiteVector (loc y) else blackVector (loc y))
      prepared.amplitude row =
        (initialEndpoint_orderingSign v * infraredFermiPhase A.shell.p (fun i => (a i).1) x) *
          (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U.val) *
            (vacuumPlanarAllocatedAmplitude D β ξ weights P.val [] *
              torusFirstStepBBFCoordinateEntry (C.submatrix (loc ∘ label) (loc ∘ label))
                (firstTreeInputWordFamily word) (fun j => !(label j).2) id id
                (wave ∘ label) U.val h)) := by
  intro v R outer H prepared U P h e raw row word label wave
  have hz : KernelChart.z (H 0) = 0 := rfl
  have hprep : prepared.amplitude row = (outer [] 4 a x).amplitude raw := by
    change ((1 + KernelChart.z (H 0))⁻¹ ^ (4 / 2 : ℕ)) * (outer [] 4 a x).amplitude raw = _
    rw [hz, add_zero, inv_one, one_pow, one_mul]
  rw [hprep]
  refine (physicalT3_ordinaryPlaneOuterFibreEquiv_symm_amplitude J sites orders R a x
    (by decide : 2 ≤ 4) ha ⟨0, h₀⟩ U ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩).trans ?_
  congr 2
  change (Nat.factorial 0 : ℂ)⁻¹ * (Nat.factorial 1 : ℂ)⁻¹ *
    (∏ i : Fin 1, vacuumPlanarAllocatedAmplitude D β ξ weights P.val
      (sourceAllocatedDirections Fin.elim0 (([] : SourceWord).get) i)) * _ = _
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    Fin.prod_univ_one, sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil]
  rfl

/-- At the ordered quartic with one black slot of each flavour, a
collision of the two black sites kills the primitive plane coefficient
before the UV correction. Both black labels lift from the same original
physical colour. The identity keeps the original compensating kernel. -/
theorem physicalT3_ordinaryPlaneOuter_mixedQuartic_eq_compensation_of_blackCollision
    [LinearOrder FieldOccurrence] {d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (read : ℕ → SourceWord → Finset (Fin (2 * d)) → ℂ) (x : Fin 4 → Pt)
    (hx : x 0 = x 2) :
    let a : Fin 4 → JetLeg := ![(jetBlackLabel 0, JetMultiIndex.zero),
      (jetWhiteLabel 0, JetMultiIndex.zero), (jetBlackLabel 1, JetMultiIndex.zero),
      (jetWhiteLabel 1, JetMultiIndex.zero)]
    physicalT3PlaneOuterRaw J sites orders read [] 4 a x = J.value 4 a x := by
  intro a
  let v := initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)
  have hcollision : ¬ Function.Injective v := by
    intro h
    apply (by decide : (0 : Fin 4) ≠ 2)
    apply h
    exact Prod.ext (by decide : initialEndpoint_originalColor (jetBlackLabel 0) =
      initialEndpoint_originalColor (jetBlackLabel 1)) (congrArg Neg.neg hx)
  simp only [physicalT3PlaneOuterRaw, sourceRGRawAdd, coefficientRgZeroJetRaw,
    coefficientRgTorusFirstStepOrderedBulkKernel, ite_true]
  split
  · rw [initialEndpoint_orderedSupport_repeated _ v hcollision, zero_mul, zero_add]
  · rw [zero_add]

end TiltedIsing.Impl.RG.Packet3
