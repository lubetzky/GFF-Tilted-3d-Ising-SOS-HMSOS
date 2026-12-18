-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarCoordinates
import Mathlib.Tactic

/-! # The regular planar field sum at a fixed endpoint tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- On a fixed regular source tuple the full lifted field history sum
is the full original plane history sum with the same labelled source
images, connected order, retained masks and coordinate. -/
theorem physicalFieldRegularPlaneTree_historySum_eq_original_of_plateau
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
    (owner : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u})
    (U : Finset (Fin (2*G.modes))) :
    let p := vacuumRegularPlanarTupleProject D T hT word owner u
    let W := physicalTorusOuterWords p.val
    let H := TorusFirstStepBBFCoordinateIndex (d := G.modes) (firstTreeInputWordFamily W)
      (fun l => (firstTreeInputSlotLabel W l).2 != 0)
    let a (h : H) : PhysicalFieldRegularAllocatedHistory D T word k G.modes := ⟨owner,p,h⟩
    let lift (h : H) := ((a h).planarLiftEquiv hT).symm ⟨u,rfl⟩
    (∑' h : H, physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U (a h) (lift h)) =
      ∑' h : PhysicalFieldBarePlanarHistory u.val.val.1 G.modes,
        physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O
          (Subtype.val ∘ word) owner u.val h j U := by
  classical
  intro p W H a lift
  let P := u.val.val.1
  have hproj := (vacuumRegularPlanarTupleProject_eq_iff D T hT word owner u p).mp rfl
  let hi v := (hproj v).choose
  obtain ⟨F,hF,hFpos,hCompare⟩ := physicalFieldPlanar_coordinateSum_eq_original p.val P hi
    (fun v => (hproj v).choose_spec) G S O j U
  let A := vacuumBarePlanarWords P
  let lab := firstTreeInputSlotLabel A
  let label := firstTreeInputSlotLabel W
  let z l := lab (F l)
  have hcolour l : (z l).2 = decide ((label l).2 = 0) := by
    have h := congrArg Prod.snd (hF l).2
    change (if (z l).2 then (0 : Fin 2) else 1) = (label l).2 at h
    rw [← h]
    cases (z l).2 <;> simp
  have ht (h : H) : ((a h).planarLiftEquiv hT (lift h)).val.val = u.val :=
    congrArg (fun t => t.val.val) (((a h).planarLiftEquiv hT).apply_symm_apply ⟨u,rfl⟩)
  have hx (h : H) (l : Fin (Fintype.card (FirstTreeInputSlot W))) :
      (a h).liftedSlot hT (lift h) l = (z l).1 := by
    let Hx := (a h).liftedSlot_spec hT (lift h) l
    let v := (firstTreeInputSlotEnum W l).1
    have hP : lastModeUVTranslateInput ((lift h).val.1 v).val
        ((vacuumRegularLiftReference D T hT word owner p).endpoint v) = P v :=
      congrArg (fun t => t.val.1 v) (ht h)
    have hm : ((a h).liftedSlot hT (lift h) l, decide ((label l).2 = 0)) ∈ (P v).support := by
      rw [← hP]
      exact Hx.2
    have hz : z l ∈ (P v).support := (hFpos l).2
    apply congrArg Prod.fst (hi v hm hz _)
    exact Prod.ext (Hx.1.trans (hFpos l).1.symm) (hcolour l).symm
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot A))) _ ℂ := fun b d =>
    physicalVacuumNativeLatticeRow S.family S.member O j
      (torusFirstStepModeCoordinates (lab b).1 - torusFirstStepModeCoordinates (lab d).1)
  let field := physicalFieldBarePlanarRetainedWave G S O j
  let cw l := (label l).2 != 0
  let ca l := !(lab l).2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v)
    (sourceAllocatedDirections owner (vacuumLiftedSourceEdge T (Subtype.val ∘ word) u.val.val.2) v)
  let pref := (((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * ∏ v, amp v)
  have hRow (h : H) :
      physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U (a h) (lift h) =
        pref * torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily W)
          cw F F (field ∘ z) U h := by
    have hr := physicalFieldRegularPlaneTreeRow_eq_coordinateEntry_of_plateau
      D β ξ hT G cut S O r hr j hsep hslow U (a h) (lift h)
    let power (t : VacuumPlanarTuple T (Subtype.val ∘ word) owner) :=
      (((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ *
        ∏ v, vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (t.val.1 v)
          (sourceAllocatedDirections owner (vacuumLiftedSourceEdge T (Subtype.val ∘ word) t.val.2) v))
    let entry (x : Fin (Fintype.card (FirstTreeInputSlot W)) → HexCoord) :=
      torusFirstStepBBFCoordinateEntry
        (Matrix.of fun b d => physicalVacuumNativeLatticeRow S.family S.member O j
          (torusFirstStepModeCoordinates (x b) - torusFirstStepModeCoordinates (x d)))
        (firstTreeInputWordFamily W) cw id id
        (fun l => field (x l, decide ((label l).2 = 0))) U h
    change _ = power (((a h).planarLiftEquiv hT (lift h)).val.val) *
      entry ((a h).liftedSlot hT (lift h)) at hr
    rw [hr,ht h,show (a h).liftedSlot hT (lift h) = fun l => (z l).1 from funext (hx h)]
    have hw : (fun l => field ((z l).1, decide ((label l).2 = 0))) = field ∘ z := by
      funext l
      rw [← hcolour l]
      rfl
    unfold entry
    rw [hw]
    rfl
  have hBare (h : PhysicalFieldBarePlanarHistory P G.modes) :
      physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O
        (Subtype.val ∘ word) owner u.val h j U =
        pref * torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily A)
          ca id id (field ∘ lab) U h := rfl
  simp_rw [hRow,hBare,tsum_mul_left]
  rw [← torusFirstStep_bbfCoordinateSum_eq_tsum, ← torusFirstStep_bbfCoordinateSum_eq_tsum]
  exact congrArg (pref * ·) hCompare

/-- At unary connected order, the two repeated labels contribute the
factor `1/2!` and the connected factor is one. This checks the signed
sum on both the degree-two and the degree-four outgoing coordinate. -/
theorem physicalFieldRegularPlaneTree_unary_two_four_of_plateau
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {E : Finset CoefficientRgEdge} (e : E) (owner : Fin 2 → Fin 1)
    (u : {u : VacuumPlanarTuple T (fun _ : Fin 2 => e.val) owner // VacuumPlanarTupleRegular D u})
    (U : Finset (Fin (2*G.modes))) (_hdegree : U.card = 2 ∨ U.card = 4) :
    let word : Fin 2 → E := fun _ => e
    let p := vacuumRegularPlanarTupleProject D T hT word owner u
    let W := physicalTorusOuterWords p.val
    let H := TorusFirstStepBBFCoordinateIndex (d := G.modes) (firstTreeInputWordFamily W)
      (fun l => (firstTreeInputSlotLabel W l).2 != 0)
    let a (h : H) : PhysicalFieldRegularAllocatedHistory D T word 0 G.modes := ⟨owner,p,h⟩
    let lift (h : H) := ((a h).planarLiftEquiv hT).symm ⟨u,rfl⟩
    let P := u.val.val.1
    let W₀ := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel W₀
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot W₀))) _ ℂ := fun l d =>
      physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates (label l).1 - torusFirstStepModeCoordinates (label d).1)
    let marks := vacuumLiftedSourceEdge T (fun _ : Fin 2 => e.val) u.val.val.2
    let amp := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P 0)
      (sourceAllocatedDirections owner marks 0)
    (∑' h : H, physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U (a h) (lift h)) =
      ((2 : ℂ)⁻¹ * amp) *
        torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily W₀) (fun l => !(label l).2)
          id id (physicalFieldBarePlanarRetainedWave G S O j ∘ label) U := by
  intro word p W H a lift P W₀ label C marks amp
  rw [physicalFieldRegularPlaneTree_historySum_eq_original_of_plateau
    D β ξ hT G cut S O r hr j hsep hslow word owner u U]
  rw [torusFirstStep_bbfCoordinateSum_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro h
  unfold physicalFieldBarePlanarCutoffRow
  dsimp only
  simp only [show (1+1 : ℕ).factorial = 2 from rfl, show (0+1 : ℕ).factorial = 1 from rfl,
    Nat.cast_ofNat, Nat.cast_one, inv_one, mul_one]
  let f (v : Fin 1) := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v)
    (sourceAllocatedDirections owner marks v)
  exact congrArg (fun val : ℂ => ((2 : ℂ)⁻¹ * val) *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily W₀) (fun l => !(label l).2)
      id id (physicalFieldBarePlanarRetainedWave G S O j ∘ label) U h) (Fin.prod_univ_one f)

end TiltedIsing.Impl.RG.Packet3

