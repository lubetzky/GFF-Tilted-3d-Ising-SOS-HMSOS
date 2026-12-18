-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedInsertion
import Mathlib.Tactic

/-! # Signed transfer of the regular planar history sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The signed sum on the regular quotient-ordered histories equals the
signed sum in the original planar pair order at the same bare tuple. -/
theorem physicalVacuumPlanarCutoff_historySum_eq_original
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner)
    (u : {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e owner u = p}) (j : Fin 2) :
    (∑' h : VacuumTorusTupleHistory p.val,
      physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j) =
    ∑' h : VacuumBarePlanarHistory u.val.val.val.1,
      physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        owner u.val.val h j := by
  classical
  let P := u.val.val.val.1
  let Q := p.val
  have hp := (vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u.val p).mp u.property
  let hi (v : Fin (k+1)) := (hp v).choose
  let hproj (v : Fin (k+1)) := (hp v).choose_spec
  obtain ⟨F,hF⟩ := vacuumPlanar_regularProjection_occurrenceEquiv Q P hi hproj
  let A := vacuumBarePlanarWords P
  let W := physicalTorusOuterWords Q
  let a := firstTreeInputWordFamily A
  let w := firstTreeInputWordFamily W
  let lab := firstTreeInputSlotLabel A
  let lw := firstTreeInputSlotLabel W
  let ca i := !(lab i).2
  let cw i := (lw i).2 != 0
  let z i := lab (F i)
  have hz (i) : z i ∈ (P (firstTreeInputSlotEnum W i).1).support := by
    have h := List.get_mem (A (a.owner (F i))) (firstTreeInputSlotEnum A (F i)).2
    change z i ∈ A (a.owner (F i)) at h
    rw [(hF i).1] at h
    exact (vacuumPlanar_bareWords_mem_iff_support P _ _).mp h
  have hcolour (i) : (z i).2 = decide ((lw i).2 = 0) := by
    have h := congrArg Prod.snd (hF i).2
    change (if (z i).2 then (0 : Fin 2) else 1) = (lw i).2 at h
    rw [← h]
    cases (z i).2 <;> simp
  have hc (i) : ca (F i) = cw i := by
    change (!(z i).2) = ((lw i).2 != 0)
    rw [hcolour i]
    generalize (lw i).2 = c
    fin_cases c <;> rfl
  have hx (i) : ((z i).1 : HexCoord ⧸ rgPeriodLattice T.basis) =
      rgBerezinCoordinateIndex T (lw i).1 ∧
      ((z i).1, decide ((lw i).2 = 0)) ∈ ((P (firstTreeInputSlotEnum W i).1).support : Set HexVertex) := by
    refine ⟨?_,?_⟩
    · exact ((rgBerezinCoordinateIndex T).symm_apply_eq).mp (congrArg Prod.fst (hF i).2)
    · rw [← hcolour i]
      exact hz i
  let I := Fin (Fintype.card (FirstTreeInputSlot A))
  let C : Matrix I I ℂ := fun i l => physicalVacuumNativeLatticeRow S.family S.member O j
    (torusFirstStepModeCoordinates (lab i).1 - torusFirstStepModeCoordinates (lab l).1)
  let v₀ (i : I) : GeneratorSpace (Fintype.card (FirstTreeInputSlot A)) × GeneratorSpace 0 :=
    firstTreeOriginalFastVectors ca id id i
  let lift (b : Fin (k+1)) (s : HexVertex) :=
    ∑ i ∈ (Finset.univ : Finset I).filter (fun i => (a.owner i,lab i) = (b,s)), v₀ i
  have hlift (i : I) : lift (a.owner i) (lab i) = v₀ i := by
    apply Finset.sum_eq_single_of_mem i (by simp)
    intro l hl hne
    exact (hne (firstTreeInputWordFamily_position_injective A (vacuumPlanar_bareWords_nodup P)
      (Finset.mem_filter.mp hl).2)).elim
  have hvec (b : Fin (k+1)) :
      w.insertion (firstTreeOriginalFastVectors cw F F + (fun _ => ((0,0) :
        GeneratorSpace (Fintype.card (FirstTreeInputSlot A)) × GeneratorSpace 0))) b =
      a.insertion (firstTreeOriginalFastVectors ca id id + (fun _ => ((0,0) :
        GeneratorSpace (Fintype.card (FirstTreeInputSlot A)) × GeneratorSpace 0))) b := by
    have he := vacuumPlanar_regularProjection_insertion_eq Q P hi hproj lift z
      (fun i => ⟨hz i,(hF i).2⟩) b
    have hwv : (fun i => lift (firstTreeInputSlotEnum W i).1 (z i)) =
        firstTreeOriginalFastVectors cw F F := by
      funext i
      change lift (w.owner i) (lab (F i)) = _
      have hi := (hF i).1
      change a.owner (F i) = w.owner i at hi
      rw [← hi,hlift]
      simp only [v₀,firstTreeOriginalFastVectors,hc,id_eq]
    have hav : a.insertion (lift b ∘ lab) b = a.insertion v₀ b := by
      unfold GaussianOccurrenceFamily.insertion
      congr 1
      apply List.map_congr_left
      intro i hi
      change ExteriorAlgebra.ι ℂ (lift b (lab i)) = _
      rw [← a.support b i hi,hlift]
    simp only [Prod.mk_zero_zero, ← Pi.zero_def, add_zero]
    rw [← hwv]
    exact he.trans hav
  obtain ⟨pairs,hpairs⟩ := vacuumPlanar_exists_pairOrder_of_regularProjection Q P hi hproj
  have heven (l : List (HexVertex × HexVertex)) : Even (l.flatMap (fun e => [e.1,e.2])).length := by
    refine ⟨l.length,?_⟩
    induction l with
    | nil => rfl
    | cons e l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
        List.length_nil,ih]; omega
  have hA (b) : Even (A b).length := heven (P b).edges.toList
  have hW (b) : Even (W b).length := by
    change Even (physicalTorusOuterWords Q b).length
    rw [← (hpairs b).2.2.2,List.length_map]
    exact heven (pairs b)
  have hcoordinate : torusFirstStepBBFCoordinateSum C w cw F F (fun _ => 0) (∅ : Finset (Fin (2*0))) =
      torusFirstStepBBFCoordinateSum C a ca id id (fun _ => 0) (∅ : Finset (Fin (2*0))) := by
    have h₁ := torusFirstStep_cumulantCoordinate_eq_bbfSum C w cw F F (fun _ => 0)
      (∅ : Finset (Fin (2*0))) (fun _ => 1) (firstTreeInputWordFamily_even W hW)
    have h₂ := torusFirstStep_cumulantCoordinate_eq_bbfSum C a ca id id (fun _ => 0)
      (∅ : Finset (Fin (2*0))) (fun _ => 1) (firstTreeInputWordFamily_even A hA)
    simp only [one_smul,Finset.prod_const_one,one_mul] at h₁ h₂
    rw [← h₁,← h₂]
    exact congrArg (fun X : Fin (k+1) → GaussianExternalAlgebra (Fintype.card (FirstTreeInputSlot A)) 0 =>
      (monomialBasis 0).coord ∅ (gaussianCovarianceJointCumulant C X)) (funext hvec)
  let amp b := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P b)
    (sourceAllocatedDirections owner (vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.val.val.2) b)
  let s := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ b, amp b)
  have hrow (h : VacuumTorusTupleHistory Q) :
      physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j =
        s * torusFirstStepBBFCoordinateEntry C w cw F F (fun _ => 0) ∅ h := by
    have h₀ := physicalVacuumPlanarCutoffRow_eq_coordinate_of_positions D β ξ hT cut S O e owner p u j
      (fun i => (z i).1) hx h
    exact h₀
  have hbare (h : VacuumBarePlanarHistory P) :
      physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        owner u.val.val h j = s * torusFirstStepBBFCoordinateEntry C a ca id id (fun _ => 0) ∅ h := rfl
  simp_rw [hrow,hbare,tsum_mul_left]
  have hwSum := torusFirstStep_bbfCoordinateSum_eq_tsum C w cw F F (fun _ => 0) (∅ : Finset (Fin (2*0)))
  have haSum := torusFirstStep_bbfCoordinateSum_eq_tsum C a ca id id (fun _ => 0) (∅ : Finset (Fin (2*0)))
  exact congrArg (s * ·) ((hwSum.symm.trans hcoordinate).trans haSum)

end TiltedIsing.Impl.RG.Packet3

