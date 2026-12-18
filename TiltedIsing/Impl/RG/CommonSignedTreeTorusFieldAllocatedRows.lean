-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarCutoffRow

/-! # Allocated retained-field coefficients at an absorbed cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- The labelled source factorial is used once, and each endpoint receives
the derivatives allocated to it. The field contraction retains its
original exterior assignment and the physical retained map. -/
@[expose] noncomputable def physicalTorusFieldAllocatedCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (e : Fin m → E)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (U : Finset (Fin (2*n)))
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) : ℂ :=
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let alloc v := sourceDirectionalDerivative
    (sourceAllocatedDirections owner (fun j => Pi.single (e j) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E X) (i.1 v)) 0
  ((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * ∏ v, alloc v) *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label)
      (L ∘ physicalTorusOuterWordVector ∘ label) U i.2

/-- The emitted factors and their exterior orientation multiply the
same selected-line product and grouped residual integral used in the
vacuum. The prefactor does not depend on the fast covariance. -/
@[expose] noncomputable def physicalTorusFieldOrderSign
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (m : ℕ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (U : Finset (Fin (2*n))) (i : PhysicalTorusOuterHistory J k n) : ℂ :=
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let history := i.2.2.2.1.val
  let out := i.2.2.2.2
  let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role i.2.1.property
  (m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign history : ℂ) *
    (∏ j, ext j (out j)) *
    (monomialBasis n).coord U (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (out j) 1))

/-- At fixed retained assignment the field row is the grouped BBF
product on the selected fast slots, with the emitted factors outside
the covariance. This is the form used for the line and cofactor marks. -/
theorem physicalTorusFieldAllocatedCutoffRow_eq_outerBBFProduct
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (e : Fin m → E)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (U : Finset (Fin (2*n)))
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) :
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role i.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role i.2.1.property
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun j => Pi.single (e j) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    physicalTorusFieldAllocatedCutoffRow D β ξ hT cut y C e L U i owner =
      outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
        (physicalTorusFieldOrderSign m L U i) alloc (C.submatrix b w) := by
  intro word label role f b w alloc
  unfold physicalTorusFieldAllocatedCutoffRow torusFirstStepBBFCoordinateEntry
  unfold torusFirstStepBBFCoordinateSummand physicalTorusFieldOrderSign outerBBFProduct outerResidualIntegral
  simp only [b, w, f, role, label, word, alloc, Function.comp_def]
  ring

/-- At one connected order the complete allocated sum is the repeated
physical field coefficient on the original absorbed site carrier. -/
theorem physicalTorusUVSiteFieldLogOrder_repeated_hasSum_allocated
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (e : E)
    (j : Fin 2) (k : ℕ) (U : Finset (Fin (2*G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let L := physicalTorusUVRetainedSiteMap G S O cut r out j
    let I := PhysicalTorusOuterHistory J (k+1) G.modes
    let word : Fin 2 → E := fun _ => e
    HasSum (fun i : I × (Fin 2 → Fin (k+1)) =>
        physicalTorusFieldAllocatedCutoffRow F β ξ hT cut G.twist C word L U i.1 i.2)
      (coefficientRgSourceTaylorReadout (fun X =>
        (monomialBasis G.modes).coord U
          (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1))) word) := by
  intro J C L I word
  let _ : Fintype I := by unfold I PhysicalTorusOuterHistory; infer_instance
  let A (i : I) (owner : Fin 2 → Fin (k+1)) :=
    physicalTorusFieldAllocatedCutoffRow F β ξ hT cut G.twist C word L U i owner
  have hrow (i : I) :
      coefficientRgSourceTaylorReadout
        (fun X => physicalTorusOuterHistoryRow F β ξ hT cut G.twist
          (torusFirstStepProjectSources T E X) C L U i) word =
      ∑ owner, A i owner := by
    rw [physicalTorusOuterHistoryRow_repeated_eq_allocations, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    unfold A physicalTorusFieldAllocatedCutoffRow
    dsimp only [word]
    ring
  have hs := physicalTorusUVSiteFieldLogOrder_repeated_hasSum_history F β ξ hT G S O cut r out e j k U
  rw [← hs.tsum_eq, tsum_fintype]
  change HasSum (fun p : I × (Fin 2 → Fin (k+1)) => A p.1 p.2)
    (∑ i : I, coefficientRgSourceTaylorReadout
      (fun X => physicalTorusOuterHistoryRow F β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) C L U i) word)
  simp_rw [hrow]
  rw [← Fintype.sum_prod_type (fun p : I × (Fin 2 → Fin (k+1)) => A p.1 p.2)]
  exact hasSum_fintype _

end TiltedIsing.Impl.RG.Packet3

