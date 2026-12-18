-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRoles
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVWickOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedInsertion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularCumulantMass
import Mathlib.Tactic

/-! # The signed occurrence change at an embedded native UV tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- On an embedded endpoint tuple the native quotient ordering and the
original planar ordering have the same signed Wick coefficient after
including the two colour permutation signs. The correspondence
comes from the actual owner and site of each occurrence. -/
theorem physicalT3_nativeUV_projectedWickOrder
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (q v).map id Subtype.val = (P v).project T (hi v))
    (h : VacuumTorusTupleHistory q) :
    let Q := physicalTorusOuterWords q
    let A := vacuumBarePlanarWords P
    let qf := firstTreeInputWordFamily Q
    let af := firstTreeInputWordFamily A
    let lq := firstTreeInputSlotLabel Q
    let la := firstTreeInputSlotLabel A
    let rq := firstTreeChoiceRole (fun j => (lq j).2 != 0) h.1.val
    let eq := firstTreeBalancedRoleEnum rq h.1.property
    ∃ choice : TorusFirstStepBBFChoice (fun j => !(la j).2),
      choice.val = Finset.univ ∧
      let ra := firstTreeChoiceRole (fun j => !(la j).2) choice.val
      let ea := firstTreeBalancedRoleEnum ra choice.property
      ∃ E : Fin (Fintype.card (FirstTreeInputSlot Q)) ≃ Fin (Fintype.card (FirstTreeInputSlot A)),
        (∀ j, let x := la (E j)
          af.owner (E j) = qf.owner j ∧
          (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (lq j).1 ∧
          x.2 = decide ((lq j).2 = 0) ∧ x ∈ (P (qf.owner j)).support) ∧
        ∃ B W : Fin (firstTreeRoleCount rq .fastBlack) ≃ Fin (firstTreeRoleCount ra .fastBlack),
          (∀ j, E (firstTreeRoleBlackSlot rq h.1.property j) =
            firstTreeRoleBlackSlot ra choice.property (B j)) ∧
          (∀ j, E (firstTreeRoleWhiteSlot rq h.1.property j) =
            firstTreeRoleWhiteSlot ra choice.property (W j)) ∧
          let hc : firstTreeRoleCount rq .fastBlack = firstTreeRoleCount ra .fastBlack := by
            simpa only [Fintype.card_fin] using Fintype.card_congr B
          (firstTreeOccurrenceRelabel qf eq).wickSign *
            ((Equiv.Perm.sign (B.trans (finCongr hc.symm)) : ℂ) *
              (Equiv.Perm.sign (W.trans (finCongr hc.symm)) : ℂ)) =
            (firstTreeOccurrenceRelabel af ea).wickSign := by
  classical
  intro Q A qf af lq la rq eq
  obtain ⟨choice, hchoice, E, hE, B, W, hB, hW⟩ :=
    vacuumPlanar_regularProjection_colourBlocks q P hi hp h
  refine ⟨choice, hchoice, E, hE, B, W, hB, hW, ?_⟩
  let ra := firstTreeChoiceRole (fun j => !(la j).2) choice.val
  let ea := firstTreeBalancedRoleEnum ra choice.property
  let X := Fin (firstTreeRoleCount ra .fastBlack + firstTreeRoleCount ra .fastBlack +
    firstTreeRoleCount ra .external) → ℂ
  let basis := Pi.basisFun ℂ (Fin (firstTreeRoleCount ra .fastBlack +
    firstTreeRoleCount ra .fastBlack + firstTreeRoleCount ra .external))
  let v₀ (j : Fin (Fintype.card (FirstTreeInputSlot A))) : X := basis (ea.symm j)
  let lift (v : Fin k) (x : HexVertex) : X :=
    ∑ j ∈ Finset.univ.filter (fun j => (af.owner j, la j) = (v, x)), v₀ j
  have hlift (j : Fin (Fintype.card (FirstTreeInputSlot A))) :
      lift (af.owner j) (la j) = v₀ j := by
    apply Finset.sum_eq_single_of_mem j (by simp)
    intro l hl hne
    exact (hne (firstTreeInputWordFamily_position_injective A (vacuumPlanar_bareWords_nodup P)
      (Finset.mem_filter.mp hl).2)).elim
  have hx (j : Fin (Fintype.card (FirstTreeInputSlot Q))) :
      la (E j) ∈ (P (firstTreeInputSlotEnum Q j).1).support ∧
      (torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)) (la (E j)) = lq j := by
    obtain ⟨_, hSite, hColour, hMem⟩ := hE j
    refine ⟨hMem, Prod.ext ?_ ?_⟩
    · exact (rgBerezinCoordinateIndex T).symm_apply_eq.mpr hSite
    · change (if (la (E j)).2 then (0 : Fin 2) else 1) = (lq j).2
      rw [hColour]
      generalize (lq j).2 = c
      fin_cases c <;> rfl
  let e := eq.trans (E.trans ea.symm)
  have hWord (v : Fin k) :
      (firstTreeOccurrenceRelabel qf eq).insertion (basis ∘ e) v =
        (firstTreeOccurrenceRelabel af ea).insertion basis v := by
    have hv : (fun j => lift (firstTreeInputSlotEnum Q j).1 (la (E j))) = v₀ ∘ E := by
      funext j
      change lift (qf.owner j) (la (E j)) = v₀ (E j)
      have he : af.owner (E j) = qf.owner j := (hE j).1
      rw [← he, hlift]
    have hA : af.insertion (lift v ∘ la) v = af.insertion v₀ v := by
      unfold GaussianOccurrenceFamily.insertion
      congr 1
      apply List.map_congr_left
      intro j hj
      change ExteriorAlgebra.ι ℂ (lift v (la j)) = _
      rw [← af.support v j hj, hlift]
    have hQ := vacuumPlanar_regularProjection_insertion_eq q P hi hp lift (la ∘ E) hx v
    rw [show (fun j => lift (firstTreeInputSlotEnum Q j).1 ((la ∘ E) j)) = v₀ ∘ E from hv,
      hA] at hQ
    have he₀ : v₀ ∘ ea = basis := by
      funext j
      exact congrArg basis (ea.symm_apply_apply j)
    calc
      _ = qf.insertion (v₀ ∘ E) v := firstTreeOccurrenceRelabel_insertion qf eq _ _
      _ = af.insertion v₀ v := hQ
      _ = _ := by rw [← he₀, firstTreeOccurrenceRelabel_insertion]
  exact physicalT3_nativeUV_wickSign_of_colourBlocks _ _ e B W
    (vacuumPlanar_fullChoice_externalCount (fun j => (lq j).2 != 0) h.1.val
      (vacuumPlanar_bbfVacuumChoice_eq_univ h))
    (vacuumPlanar_fullChoice_externalCount (fun j => !(la j).2) choice.val hchoice)
    (fun j => ea.symm_apply_eq.mpr (hB j))
    (fun j => ea.symm_apply_eq.mpr (hW j)) hWord

end TiltedIsing.Impl.RG.Packet3
