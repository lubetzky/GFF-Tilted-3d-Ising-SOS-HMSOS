-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarHistorySum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarHistoryIndex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOrder
import Mathlib.Tactic

/-! # The full original planar field order from the disjoint split -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- At one absorbed cutoff and connected order, combine the regular
lifted plane histories and the omitted plane histories. This gives
the full original plane order in the same retained coordinate. The
absolute masses used to regroup its terms are explicit. -/
theorem physicalFieldPlaneOrder_eq_original_of_mass_and_plateau
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (U : Finset (Fin (2*G.modes))) :
    let A := PhysicalFieldRegularAllocatedHistory D T word k G.modes
    let P (a : A) := physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U a
    let Owner := Fin (m+1) → Fin (k+1)
    let Omitted owner := PhysicalFieldOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner G.modes
    let B owner := VacuumPlanarTuple T (Subtype.val ∘ word) owner
    let H (owner : Owner) (t : B owner) := PhysicalFieldBarePlanarHistory t.val.1 G.modes
    let row (owner : Owner) (t : B owner) (h : H owner t) :=
      physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O (Subtype.val ∘ word) owner t h j U
    (∀ a : A, Summable (fun u => ‖P a u‖)) →
    Summable (fun x : Σ owner : Owner, Omitted owner => ‖row x.1 x.2.1 x.2.2.1‖) →
    Summable (fun x : Σ (owner : Owner) (t : B owner), H owner t => ‖row x.1 x.2.1 x.2.2‖) →
    (∑' i : Σ a : A, a.Lifts hT, P i.1 i.2) +
      (∑' x : Σ owner : Owner, Omitted owner, row x.1 x.2.1 x.2.2.1) =
      ∑' x : Σ (owner : Owner) (t : B owner), H owner t, row x.1 x.2.1 x.2.2 := by
  classical
  intro A P Owner Omitted B H row hP hOmit hBare
  let R owner : Set (B owner) := {t | VacuumPlanarTupleRegular D t}
  let K (owner : Owner) (t : R owner) :=
    let p := vacuumRegularPlanarTupleProject D T hT word owner t
    let W := physicalTorusOuterWords p.val
    TorusFirstStepBBFCoordinateIndex (d := G.modes) (firstTreeInputWordFamily W)
      (fun l => (firstTreeInputSlotLabel W l).2 != 0)
  let reg (i : Σ a : A, a.Lifts hT) := P i.1 i.2
  let om (o : Owner) (i : Omitted o) := row o i.1 i.2.1
  let er := fieldRegularPlanarHistoryEquiv D hT (k := k) word G.modes
  let eo (o : Owner) := physicalFieldOmittedPlanarHistoryEquiv D (T := T) (Subtype.val ∘ word) o G.modes
  let _ : Finite A := by unfold A PhysicalFieldRegularAllocatedHistory; infer_instance
  have hreg (o : Owner) (t : R o) : (∑' h : K o t, reg (er.symm ⟨o,t,h⟩)) =
      ∑' h : H o t.val, row o t.val h := by
    have hh := physicalFieldRegularPlaneTree_historySum_eq_original_of_plateau
      D β ξ hT G cut S O r hr j hsep hslow word o t U
    refine Eq.trans ?_ hh
    apply tsum_congr
    intro h
    simp only [er, fieldRegularPlanarHistoryEquiv_symm_apply, reg, P]
  have hom (o : Owner) (i : Σ t : ((R o)ᶜ : Set (B o)), H o t.val) :
      om o ((eo o).symm i) = row o i.1.val i.2 :=
    congrArg (fun z : Σ t : ((R o)ᶜ : Set (B o)), H o t.val => row o z.1.val z.2)
      ((eo o).apply_symm_apply i)
  exact vacuumPlanar_merge_cutoff (G := Owner) (R := Σ a : A, a.Lifts hT)
    (U := B) (J := H) R (O := Omitted) (K := K) er eo reg om row
    (tsum_finite_sigma_of_norm P hP).1 hOmit hBare hreg hom

end TiltedIsing.Impl.RG.Packet3

