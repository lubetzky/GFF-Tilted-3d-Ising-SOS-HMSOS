-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedInsertion
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWords
import Mathlib.Tactic

/-! # The actual retained field insertion in the two planar word orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- On a regular tuple the reflected planar Fourier waves stay attached
to the original occurrences when the pairs are listed in quotient order.
Apply the same finite pre-projection insertion identity as in the vacuum
proof to the fast and retained generators together. The identity covers
each retained coordinate, in particular the unary two- and four-field
coordinates. -/
theorem physicalFieldPlanar_coordinateSum_eq_original
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin (k+1) → TorusFirstTreesInput T J) (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (q v).map id Subtype.val = (P v).project T (hi v))
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (U : Finset (Fin (2*G.modes))) :
    let A := vacuumBarePlanarWords P
    let W := physicalTorusOuterWords q
    let a := firstTreeInputWordFamily A
    let w := firstTreeInputWordFamily W
    let lab := firstTreeInputSlotLabel A
    let lw := firstTreeInputSlotLabel W
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot A))) _ ℂ := fun i l =>
      physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates (lab i).1 - torusFirstStepModeCoordinates (lab l).1)
    let field := physicalFieldBarePlanarRetainedWave G S O j
    ∃ F : Fin (Fintype.card (FirstTreeInputSlot W)) ≃ Fin (Fintype.card (FirstTreeInputSlot A)),
      (∀ i, a.owner (F i) = w.owner i ∧
        (torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)) (lab (F i)) = lw i) ∧
      (∀ i, ((lab (F i)).1 : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (lw i).1 ∧
        lab (F i) ∈ (P (w.owner i)).support) ∧
      torusFirstStepBBFCoordinateSum C w (fun i => (lw i).2 != 0) F F (field ∘ lab ∘ F) U =
        torusFirstStepBBFCoordinateSum C a (fun i => !(lab i).2) id id (field ∘ lab) U := by
  classical
  intro A W a w lab lw C field
  let Q := q
  let ca i := !(lab i).2
  let cw i := (lw i).2 != 0
  obtain ⟨F,hF⟩ := vacuumPlanar_regularProjection_occurrenceEquiv Q P hi hp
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
  let v₀ (i : I) :=
    firstTreeOriginalFastVectors ca id id i + (0, field (lab i))
  let lift (b : Fin (k+1)) (s : HexVertex) :=
    ∑ i ∈ (Finset.univ : Finset I).filter (fun i => (a.owner i,lab i) = (b,s)), v₀ i
  have hlift (i : I) : lift (a.owner i) (lab i) = v₀ i := by
    apply Finset.sum_eq_single_of_mem i (by simp)
    intro l hl hne
    exact (hne (firstTreeInputWordFamily_position_injective A (vacuumPlanar_bareWords_nodup P)
      (Finset.mem_filter.mp hl).2)).elim
  have hvec (b : Fin (k+1)) :
      w.insertion (firstTreeOriginalFastVectors cw F F + (fun i => (0, field (z i)))) b =
      a.insertion v₀ b := by
    have he := vacuumPlanar_regularProjection_insertion_eq Q P hi hp lift z
      (fun i => ⟨hz i,(hF i).2⟩) b
    have hwv : (fun i => lift (firstTreeInputSlotEnum W i).1 (z i)) =
        firstTreeOriginalFastVectors cw F F + (fun i => (0, field (z i))) := by
      funext i
      change lift (w.owner i) (lab (F i)) = _
      have hi := (hF i).1
      change a.owner (F i) = w.owner i at hi
      rw [← hi,hlift]
      simp only [v₀, z, Pi.add_apply, firstTreeOriginalFastVectors, hc, id_eq]
    have hav : a.insertion (lift b ∘ lab) b = a.insertion v₀ b := by
      unfold GaussianOccurrenceFamily.insertion
      congr 1
      apply List.map_congr_left
      intro i hi
      change ExteriorAlgebra.ι ℂ (lift b (lab i)) = _
      rw [← a.support b i hi,hlift]
    rw [← hwv]
    exact he.trans hav
  obtain ⟨pairs,hpairs⟩ := vacuumPlanar_exists_pairOrder_of_regularProjection Q P hi hp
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
  have h₁ := torusFirstStep_cumulantCoordinate_eq_bbfSum C w cw F F (field ∘ z)
    U (fun _ => 1) (firstTreeInputWordFamily_even W hW)
  have h₂ := torusFirstStep_cumulantCoordinate_eq_bbfSum C a ca id id (field ∘ lab)
    U (fun _ => 1) (firstTreeInputWordFamily_even A hA)
  refine ⟨F,hF,?_,?_⟩
  · intro i
    refine ⟨(hx i).1,?_⟩
    change z i ∈ _
    rw [show z i = ((z i).1, (z i).2) from rfl, hcolour i]
    exact (hx i).2
  · simp only [one_smul,Finset.prod_const_one,one_mul] at h₁ h₂
    change torusFirstStepBBFCoordinateSum C w cw F F (field ∘ z) U =
      torusFirstStepBBFCoordinateSum C a ca id id (field ∘ lab) U
    rw [← h₁,← h₂]
    exact congrArg (fun X : Fin (k+1) → GaussianExternalAlgebra (Fintype.card (FirstTreeInputSlot A)) G.modes =>
      (monomialBasis G.modes).coord U (gaussianCovarianceJointCumulant C X)) (funext hvec)

end TiltedIsing.Impl.RG.Packet3

