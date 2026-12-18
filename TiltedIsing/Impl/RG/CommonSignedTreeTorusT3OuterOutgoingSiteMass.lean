-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterOutgoingImages
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import Mathlib.Tactic

/-! # Joint UV output-site and image mass on the original outgoing lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private noncomputable def outgoingSiteImageEquiv (T : RGTorusShape)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q) :
    ((HexCoord ⧸ rgPeriodLattice T.basis) × torusFirstStepModePeriodLattice T) ≃ HexCoord := by
  let Λ := rgPeriodLattice T.basis
  let m := torusFirstStep_periodModeEquiv T
  exact {
    toFun := fun p => o p.1 + (m.symm p.2).val
    invFun := fun x => ((x : HexCoord ⧸ Λ), m ⟨x - o x, QuotientAddGroup.eq_iff_sub_mem.mp (ho x).symm⟩)
    left_inv := fun ⟨q,γ⟩ => by
      have h : (↑(o q + (m.symm γ).val) : HexCoord ⧸ Λ) = q := by
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr (m.symm γ).property,
          add_zero, ho]
      apply Prod.ext h
      dsimp only
      refine Eq.trans (congrArg m (Subtype.ext ?_)) (m.apply_symm_apply γ)
      change o q + (m.symm γ).val - o (↑(o q + (m.symm γ).val)) = (m.symm γ).val
      rw [h]
      abel
    right_inv := fun x => by
      dsimp only
      rw [AddEquiv.symm_apply_apply]
      change o (x : HexCoord ⧸ Λ) + (x - o (x : HexCoord ⧸ Λ)) = x
      abel }

/-- For either colour of a fixed original UV occurrence, the simultaneous
absolute sum over every compatible quotient output site and its period
images equals one weighted planar line norm times its physical balance
factor. The spatial weight is on the actual lifted displacement. The
bijective displacement parametrization also holds for noninjective UV
patches, because only the output site of this occurrence is summed. -/
theorem physicalT3_outerOutgoingSiteImage_mass_of_weightedSummable
    (cut : TorusFirstStepCutoff) (a : ℝ)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0 x‖)) :
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (r : ℝ) (colour : Fin 2) (x : HexCoord)
      (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
      (_ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q),
      let Γ := torusFirstStepModePeriodLattice T
      let R := torusFirstStepModeCoordinates
      let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
      let balance := if colour = 0 then |r / Real.sqrt cut.cutoff.d.val| else |r * Real.sqrt cut.cutoff.d.val|
      let row (p : (HexCoord ⧸ rgPeriodLattice T.basis) × Γ) :=
        firstIntegrationSpatialWeight a
          (R (if colour = 0 then o p.1 - x else x - o p.1) + p.2.val) *
          ‖physicalTorusOuterOutgoingImage cut y r colour x (o p.1, colour = 0) p.2‖
      Summable row ∧ (∑' p, row p) = balance * firstStepPlanarWeightedNorm a f := by
  intro T y r colour x o ho Γ R f balance row
  classical
  let Q := HexCoord ⧸ rgPeriodLattice T.basis
  let e := outgoingSiteImageEquiv T o ho
  let E : Q × Γ ≃ HexCoord := (e.trans (Equiv.subRight x)).trans R.toEquiv
  let E' : Q × Γ ≃ HexCoord :=
    (Equiv.prodCongr (Equiv.refl Q) (Equiv.neg Γ)).trans (E.trans (Equiv.neg HexCoord))
  have hE (p : Q × Γ) : E p = R (o p.1 - x) + p.2.val := by
    change R (o p.1 + ((torusFirstStep_periodModeEquiv T).symm p.2).val - x) = _
    rw [show o p.1 + ((torusFirstStep_periodModeEquiv T).symm p.2).val - x =
      (o p.1 - x) + ((torusFirstStep_periodModeEquiv T).symm p.2).val by abel, map_add]
    exact congrArg (fun z => R (o p.1 - x) + z)
      (congrArg Subtype.val ((torusFirstStep_periodModeEquiv T).apply_symm_apply p.2))
  have hE' (p : Q × Γ) : E' p = R (x - o p.1) + p.2.val := by
    change -E (p.1, -p.2) = _
    rw [hE]
    change -(R (o p.1 - x) + (-p.2).val) = _
    rw [AddSubgroup.coe_neg, neg_add_rev, neg_neg, ← map_neg, neg_sub, add_comm]
  let g (v : HexCoord) := firstIntegrationSpatialWeight a v * ‖f v‖
  have hg : Summable g := hf
  have hmass (F : Q × Γ ≃ HexCoord) (h : ∀ p, row p = balance * g (F p)) :
      Summable row ∧ (∑' p, row p) = balance * firstStepPlanarWeightedNorm a f := by
    have hrow : row = fun p => balance * g (F p) := funext h
    rw [hrow]
    refine ⟨(hg.comp_injective F.injective).mul_left balance, ?_⟩
    rw [tsum_mul_left, F.tsum_eq g]
    rfl
  by_cases hc : colour = 0
  · apply hmass E
    intro p
    simp only [row, balance, g, hE, hc, ite_true, physicalTorusOuterOutgoingImage, decide_true,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_inv,
      torusFirstStepOrientationCharacter_norm, AddChar.inv_apply', inv_one, one_mul, f, R]
    ring
  · apply hmass E'
    intro p
    simp only [row, balance, g, hE', hc, ite_false, physicalTorusOuterOutgoingImage, decide_false,
      Bool.false_eq_true, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_inv,
      torusFirstStepOrientationCharacter_norm, AddChar.inv_apply', inv_one, one_mul, f, R]
    ring

end TiltedIsing.Impl.RG.Packet3
