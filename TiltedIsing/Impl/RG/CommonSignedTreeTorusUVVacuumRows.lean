-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterOutgoingImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterPrincipal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVScalarTaylor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import Mathlib.Tactic

/-! # The signed first-shell vacuum increment on the original torus sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- A change of covariance in a labelled vacuum history singles out
either one selected line or a row and column in the residual block. -/
abbrev PhysicalVacuumCovarianceChange {T : RGTorusShape}
    {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ} (i : PhysicalTorusOuterHistory J k 0) :=
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
  let l := i.2.2.1.val.toList.length
  let n := firstTreeRoleCount role .fastBlack - l
  Fin l ⊕ (Fin n × Fin n)

/-- The contraction coefficient with its first changed selected line
or residual entry. The unit-entry cofactor stays inside the original
interpolation integral. The endpoint amplitudes are supplied separately. -/
@[expose] noncomputable def physicalVacuumChangedContraction
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (C₁ C₀ : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (i : PhysicalTorusOuterHistory J k 0) (changeAt : PhysicalVacuumCovarianceChange i) : ℂ :=
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
  let balance := i.2.1.property
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word) (firstTreeBalancedRoleEnum role balance)
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role balance
  let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role balance
  let full := C₁.submatrix b w
  let principal := C₀.submatrix b w
  let S := i.2.2.1.val
  let h := i.2.2.2.1.val
  let out := i.2.2.2.2
  let ext := (0 : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      GeneratorSpace 0) ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role balance
  let sign := f.wickSign * (contractionHistorySign h : ℂ) *
    (∏ j, ext j (out j)) *
    (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (out j) 1))
  match changeAt with
  | .inl j =>
    let line (C : Matrix _ _ ℂ) (k : Fin S.toList.length) :=
      C (jetKernelOneStepHistoryBlackEmbedding h k) (jetKernelOneStepHistoryWhiteEmbedding h k)
    sign * outerFirstChangedFactor (line full) (line principal) j *
      outerResidualIntegral S f.blackVertex f.whiteVertex h full
  | .inr (a,j) =>
    let b := contractionResidualBlack h a
    let w := contractionResidualWhite h j
    sign * contractionCovarianceProduct principal h * (full b w - principal b w) *
      shellResidualMarkedColumn S f.blackVertex f.whiteVertex h full principal j (Pi.single a 1)

private theorem physicalVacuumChangedContraction_sum
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (C₁ C₀ : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (i : PhysicalTorusOuterHistory J k 0) :
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let a := firstTreeInputWordFamily word
    let color := fun j => (label j).2 != 0
    let x := Prod.fst ∘ label
    let ext := (0 : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      GeneratorSpace 0) ∘ physicalTorusOuterWordVector ∘ label
    torusFirstStepBBFCoordinateEntry C₁ a color x x ext ∅ i.2 -
      torusFirstStepBBFCoordinateEntry C₀ a color x x ext ∅ i.2 =
      ∑ c : PhysicalVacuumCovarianceChange i, physicalVacuumChangedContraction C₁ C₀ i c := by
  intro word label a color x ext
  let role := firstTreeChoiceRole color i.2.1.val
  let balance := i.2.1.property
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role balance)
  let b := x ∘ firstTreeRoleBlackSlot role balance
  let w := x ∘ firstTreeRoleWhiteSlot role balance
  let L := ext ∘ firstTreeRoleExternalSlot role balance
  let full := C₁.submatrix b w
  let principal := C₀.submatrix b w
  let S := i.2.2.1.val
  let h := i.2.2.2.1.val
  let out := i.2.2.2.2
  let sign := f.wickSign * (contractionHistorySign h : ℂ) * (∏ j, L j (out j)) *
    (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (out j) 1))
  let empty : Fin 0 → ℂ := Fin.elim0
  let t := firstTreeRoleCount role .fastBlack - S.toList.length
  have hentry (C : Matrix _ _ ℂ) :
      torusFirstStepBBFCoordinateEntry C a color x x ext ∅ i.2 =
        outerBBFProduct S f.blackVertex f.whiteVertex h sign empty (C.submatrix b w) := by
    change torusFirstStepBBFCoordinateSummand f (C.submatrix b w) L ∅ S h out = _
    unfold torusFirstStepBBFCoordinateSummand outerBBFProduct outerResidualIntegral
    dsimp only [sign]
    rw [show (∏ j : Fin 0, empty j) = 1 by simp, mul_one]
    ring
  rw [hentry, hentry]
  refine (outerBBFProduct_sub_eq_sum_firstChanges S i.2.2.1.property f.blackVertex f.whiteVertex
    h sign empty empty full principal).trans ?_
  change _ = ∑ c : Fin S.toList.length ⊕ (Fin t × Fin t), _
  simp only [Fintype.sum_sum_type, Finset.sum_of_isEmpty, zero_add]
  have hline (j : Fin S.toList.length) :
      outerBBFFirstChange S f.blackVertex f.whiteVertex h sign empty empty full principal (.inr (.inl j)) =
        physicalVacuumChangedContraction C₁ C₀ i (.inl j) := by
    simp only [outerBBFFirstChange, physicalVacuumChangedContraction, Finset.prod_of_isEmpty, mul_one]
    rfl
  simp_rw [hline]
  congr 1
  rw [← (Equiv.prodComm (Fin t) (Fin t)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [outerBBFFirstChange, Finset.prod_of_isEmpty, mul_one]
  rw [shellResidualColumnIntegral_eq_sum_entries S i.2.2.1.property, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change (sign * contractionCovarianceProduct principal h) *
    ((full (contractionResidualBlack h u) (contractionResidualWhite h j) -
        principal (contractionResidualBlack h u) (contractionResidualWhite h j)) *
      shellResidualMarkedColumn S f.blackVertex f.whiteVertex h full principal j (Pi.single u 1)) =
    sign * contractionCovarianceProduct principal h *
      (full (contractionResidualBlack h u) (contractionResidualWhite h j) -
        principal (contractionResidualBlack h u) (contractionResidualWhite h j)) *
      shellResidualMarkedColumn S f.blackVertex f.whiteVertex h full principal j (Pi.single u 1)
  ring

private theorem physicalVacuumSiteOrder_eq_historySum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ) :
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional C) (physicalTorusUVBareSiteInsertion D β ξ hT cut y J A)) (r+1) =
      ∑ i : PhysicalTorusOuterHistory J (r+1) 0,
        physicalTorusOuterHistoryRow D β ξ hT cut y A C 0 ∅ i := by
  let _ : Nonempty (Fin (r+1)) := ⟨0⟩
  let Y := physicalTorusOuterSiteInput D β ξ hT cut y (J := J) A
  change firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (∑ i, Y i)) (r+1) = _
  rw [UVVacuumSiteOrder_eq_tuple, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  let L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace 0 := 0
  have hmap : referenceUV_externalSubstitution L =
      ExteriorAlgebra.map (LinearMap.id.prod L) := by
    unfold referenceUV_externalSubstitution
    congr 1
    apply LinearMap.ext
    intro x
    exact Prod.ext (add_zero _) (zero_add _)
  let word := physicalTorusOuterWords p
  let label := firstTreeInputSlotLabel word
  change (((r+1).factorial : ℂ)⁻¹) * (monomialBasis 0).coord ∅
    (gaussianCovarianceJointCumulant C (fun v => referenceUV_externalSubstitution L (Y (p v)))) = _
  rw [hmap, outerSiteInput_cumulant_coord D β ξ hT cut y A C L ∅ p,
    torusFirstStep_bbfCoordinateSum_eq_tsum, tsum_fintype, ← mul_assoc, Finset.mul_sum]
  rfl

/-- One positive connected order of the native scalar increment on the
physical torus has independent signed covariance-change rows at the
original compatible histories. Both vacua use the same sourced bare
site insertion. This stage keeps the quotient coordinate of every
occurrence. -/
theorem physicalTorusNativeVacuumOrder_eq_covarianceChangeSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (k : ℕ) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let A := torusFirstStepProjectSources T E X
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out
    physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 1 (k+1) -
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 0 (k+1) =
      ∑ i : PhysicalTorusOuterHistory J (k+1) 0,
        ∑ j : PhysicalVacuumCovarianceChange i,
          (((k+1).factorial : ℂ)⁻¹ *
            ∏ v, physicalTorusOuterAmplitude D β ξ hT cut G.twist A (i.1 v)) *
            physicalVacuumChangedContraction (C 1) (C 0) i j := by
  intro J A C
  unfold physicalTorusUVSiteLogOrder
  rw [physicalVacuumSiteOrder_eq_historySum, physicalVacuumSiteOrder_eq_historySum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold physicalTorusOuterHistoryRow
  dsimp only
  rw [← mul_sub, physicalVacuumChangedContraction_sum, Finset.mul_sum]

end TiltedIsing.Impl.RG.Packet3

