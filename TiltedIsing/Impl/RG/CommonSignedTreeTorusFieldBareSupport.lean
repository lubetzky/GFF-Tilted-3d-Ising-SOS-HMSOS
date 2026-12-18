-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareCoordinateMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedPatchSupport
import TiltedIsing.Impl.RG.FirstTreesCumulantSupport
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Support-tree bound at a fixed emitted-slot choice -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- A balanced choice injects each contracted colour into the physical
support of its own vertex. The support tree thus pays both orientations
of each weighted propagator, independently of the emitted modes. -/
theorem physicalFieldBarePlanar_choiceEndpointSum_le_supportProducts
    {r : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (s : TorusFirstStepBBFChoice (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) l).2))
    (weighted : HexCoord → ℂ) :
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) s.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role s.property)
    let Cw : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
      weighted (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role s.property i)).1 -
        torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role s.property j)).1)
    ENNReal.ofReal (firstTreeEndpointSum f.blackVertex f.whiteVertex Cw * Real.exp (2*r)) ≤
      ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine weighted)
          (P (firstTreeLabelledParent S j)).support (P j.succ).support := by
  intro words label role f Cw
  obtain ⟨white,black,hWhite,hBlack,_⟩ :=
    physicalFieldBarePlanar_pairedSlots_embed_in_patch P L M fat s
  let w i := label (firstTreeRoleBlackSlot role s.property i)
  let b j := label (firstTreeRoleWhiteSlot role s.property j)
  let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
  have hiw : Function.Injective (fun i => (f.blackVertex i,w i)) := by
    intro i j hij
    apply white.injective
    have hv : (white i).1 = (white j).1 :=
      (hWhite i).1.trans ((congrArg Prod.fst hij).trans (hWhite j).1.symm)
    rcases hi : white i with ⟨v,x⟩
    rcases hj : white j with ⟨v',y⟩
    rw [hi,hj] at hv
    change v = v' at hv
    subst v'
    have hp := (hWhite i).2.trans ((congrArg Prod.snd hij).trans (hWhite j).2.symm)
    rw [hi,hj] at hp
    exact congrArg (Sigma.mk v) ((patch v).white_injective (congrArg Prod.fst hp))
  have hib : Function.Injective (fun j => (f.whiteVertex j,b j)) := by
    intro i j hij
    apply black.injective
    have hv : (black i).1 = (black j).1 :=
      (hBlack i).1.trans ((congrArg Prod.fst hij).trans (hBlack j).1.symm)
    rcases hi : black i with ⟨v,x⟩
    rcases hj : black j with ⟨v',y⟩
    rw [hi,hj] at hv
    change v = v' at hv
    subst v'
    have hp := (hBlack i).2.trans ((congrArg Prod.snd hij).trans (hBlack j).2.symm)
    rw [hi,hj] at hp
    exact congrArg (Sigma.mk v) ((patch v).black_injective (congrArg Prod.fst hp))
  have hw i : w i ∈ (P (f.blackVertex i)).support := by
    have hsite : w i = whiteVertex ((patch (white i).1).white (white i).2) :=
      (hWhite i).2.symm
    rw [← (hWhite i).1, hsite]
    exact (vacuumPlanarInputPatch_mem_support L M (fat _) (P _) _).1
  have hb i : b i ∈ (P (f.whiteVertex i)).support := by
    have hsite : b i = blackVertex ((patch (black i).1).black (black i).2) :=
      (hBlack i).2.symm
    rw [← (hBlack i).1, hsite]
    exact (vacuumPlanarInputPatch_mem_support L M (fat _) (P _) _).2
  let k (x y : HexVertex) : ℝ≥0∞ :=
    ENNReal.ofReal ‖weighted (torusFirstStepModeCoordinates x.1 - torusFirstStepModeCoordinates y.1)‖ +
      ENNReal.ofReal ‖weighted (torusFirstStepModeCoordinates y.1 - torusFirstStepModeCoordinates x.1)‖
  have h := firstTreeEndpointSum_le_supportProducts f.blackVertex f.whiteVertex Cw w b
    (fun i => (P i).support) k (fun _ _ => add_comm _ _) hiw hib hw hb
    (fun _ _ => le_add_of_nonneg_right bot_le)
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg _ _ _)]
  refine (mul_le_mul_of_nonneg_right h bot_le).trans_eq ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have hscale : vacuumPlanarAbsorbedLine weighted = fun x y => ENNReal.ofReal (Real.exp 2) * (2 * k x y) := by
    funext x y
    change (2 * ENNReal.ofReal (Real.exp 2)) * k x y = _
    ac_rfl
  rw [hscale]
  simp_rw [firstTreeSupportEdge_smul]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (r : ℝ) 2]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3

