-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioChargeInverse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticJetGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import TiltedIsing.Impl.RG.RenormalizedTreePhysicalLocalization
import Mathlib.Tactic

/-! # Conserving germs for the reciprocal four-leg charge rows -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory Filter
open scoped Topology

private noncomputable def chargeQuarticJetDensity (K : JetKernel chartCellFermi)
    (α : Fin 4 → Fin 4) (m : Fin 4 → JetMultiIndex) (k : Fin 4 → Momentum) : ℂ :=
  ∑' x : RGAnchoredPositionTuple 3,
    K.value 4 (fun i => (α i, m i)) x.val *
      ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))

private theorem chargeQuarticJetDensity_continuous (K : JetKernel chartCellFermi)
    (α : Fin 4 → Fin 4) (m : Fin 4 → JetMultiIndex)
    (hK : Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 (fun i => (α i, m i)) x.val‖) :
    Continuous (chargeQuarticJetDensity K α m) := by
  unfold chargeQuarticJetDensity
  apply continuous_tsum (u := fun x : RGAnchoredPositionTuple 3 =>
    ‖K.value 4 (fun i => (α i, m i)) x.val‖)
  · intro x
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro i _
    unfold positionCharacter
    fun_prop
  · exact hK
  · intro x k
    simp [norm_prod, norm_positionCharacter_eq_one]

private theorem chargeQuarticJet_sector_eq_torus (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi)
    (α : Fin 4 → Fin 4) (m : Fin 4 → JetMultiIndex)
    (hrec : InfraredReciprocalMomentum (jetWordMomentum chartCellFermi (fun i => (α i, m i))))
    (hK : Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 (fun i => (α i, m i)) x.val‖)
    (q : Probe j 4) :
    (∑' x : Fin 4 → Position, K.value 4 (fun i => (α i, m i)) x *
      ∏ i, (preparedParentCellPacket D (q.packet i) (q.color i)).latticeValue (x i)) =
      torusPairing (⟨id, q.packet⟩ : Probe j 4) (chargeQuarticJetDensity K α m) / 2 := by
  let Q : Probe j 4 := ⟨id, q.packet⟩
  let a : Fin 4 → JetLeg := fun i => (α i, m i)
  let ψ (i : Fin 4) := (preparedParentCellPacket D (q.packet i) (q.color i)).latticeValue
  let F (x : Fin 4 → Position) := ∏ i : Fin 3, ψ i.succ (x i.succ)
  have hψ₀ : Summable (fun b => ‖ψ 0 b‖) := by
    have h := preparedParentCellProbe_summableFirst D hj q (q.color 0, JetMultiIndex.zero)
    simp only [preparedParentCellProbe_select_value D q] at h
    simpa only [jetLowSelectLabels_jetValue, ite_true, JetLowFunction.jet_zero_latticeValue] using h
  let B (i : Fin 3) := ∑' b : Position, ‖packetAt (q.packet i.succ) b‖
  have hF (x : Fin 4 → Position) : ‖F x‖ ≤ ∏ i, B i := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro i _
    rw [show ψ i.succ (x i.succ) = _ from quarticCellPacket_value D hj q i.succ (x i.succ)]
    exact (packetAt_summable_norm _).le_tsum _ (fun _ _ => norm_nonneg _)
  have hSector : (∑' x : Fin 4 → Position, K.value 4 a x * ∏ i, ψ i (x i)) =
      K.sectorForm 3 a (ψ 0) F := by
    unfold JetKernel.sectorForm
    exact tsum_congr fun x => by rw [Fin.prod_univ_succ, ← mul_assoc]
  change (∑' x : Fin 4 → Position, K.value 4 a x * ∏ i, ψ i (x i)) = _
  rw [hSector, K.sectorForm_eq_relative 3 a hK (ψ 0) hψ₀ F _ hF]
  have hInner (x : RGAnchoredPositionTuple 3) (b : Position) :
      renormalizedLatticeCharacter (jetWordMomentum chartCellFermi a) b * ψ 0 b *
        F (fun i => x.val i + b) =
      ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b)) := by
    rw [Fin.prod_univ_succ]
    have hzero : renormalizedLatticeCharacter (jetWordMomentum chartCellFermi a) b = 1 :=
      infraredReciprocal_character_eq_one hrec b
    rw [hzero, one_mul, x.property, show (0, 0) + b = b from zero_add b]
    simp only [F, ψ, quarticCellPacket_value D hj]
  have hAnchors (x : RGAnchoredPositionTuple 3) :
      (∑' b : Position, ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b))) =
        torusPairing Q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) / 2 :=
    quartic_cellAnchors_eq_torus hj Q rfl x
  simp_rw [hInner, hAnchors]
  let H (x : RGAnchoredPositionTuple 3) (k : Fin 4 → Momentum) :=
    K.value 4 a x.val * ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))
  have hcont (x : RGAnchoredPositionTuple 3) : Continuous (H x) := by
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro i _
    unfold positionCharacter
    fun_prop
  have hbound (x : RGAnchoredPositionTuple 3) (k : Fin 4 → Momentum) :
      ‖H x k‖ ≤ ‖K.value 4 a x.val‖ := by
    simp [H, norm_prod, norm_positionCharacter_eq_one]
  have hts := (torusPairing_hasSum_of_norm_bound Q H hcont hK hbound).tsum_eq
  have hp (x : RGAnchoredPositionTuple 3) : torusPairing Q (H x) =
      K.value 4 a x.val *
        torusPairing Q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) :=
    torusPairing_const_mul Q _ _
  change _ = torusPairing Q (fun k => ∑' x, H x k) / 2
  rw [← hts]
  simp_rw [hp, div_eq_mul_inv, ← mul_assoc, tsum_mul_right]

/-- The full jet row on a reciprocal chart word has a conserving germ.
The printed probe supplies the packets and its ordered Majorana colors
set the reciprocal momentum constraint. The charge word indexes the
kernel and need not be injective. -/
theorem printedQuarticChargeGerm (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi) (α : Fin 4 → Fin 4)
    (hrec : InfraredReciprocalMomentum (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))))
    (hK : ∀ m : Fin 4 → JetMultiIndex,
      Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 (fun i => (α i, m i)) x.val‖) :
    ∃ F : (Fin 4 → Momentum) → ℂ, Continuous F ∧
      (∀ q : Probe j 4, q.color = id →
        K.lowForm 2 (preparedParentCellProbe D (printedInverseChargeProbe q α)) = torusPairing q F) ∧
      F 0 = (printedPreparedFibreFactor 4 / 2) * K.symbol 3 α 0 := by
  classical
  let phase (k : Fin 4 → Momentum) := ∏ i, positionCharacter (-k i) (chartCellSite (α i) 0)
  let H (m : Fin 4 → JetMultiIndex) (k : Fin 4 → Momentum) :=
    chargeQuarticJetDensity K α m k * quarticJetFactor m k * phase k
  let F (k : Fin 4 → Momentum) := (printedPreparedFibreFactor 4 / 2) * ∑ m, H m k
  have hH (m : Fin 4 → JetMultiIndex) : Continuous (H m) := by
    apply Continuous.mul ((chargeQuarticJetDensity_continuous K α m (hK m)).mul _)
    · unfold phase
      exact continuous_finsetProd _ fun i _ => (continuous_positionCharacter_site _).comp
        ((continuous_apply i).neg)
    · unfold quarticJetFactor
      exact continuous_finsetProd _ fun i _ => (jetDerivativePolynomial_contDiff (m i)).continuous.comp
        (by unfold quarticJetMomentum; fun_prop)
  refine ⟨F, (continuous_finsetSum _ fun m _ => hH m).const_mul _, ?_, ?_⟩
  · intro q hc
    let Q := printedInverseChargeProbe q α
    let ψ (i : Fin 4) := preparedParentCellPacket D (Q.packet i) (α i)
    have hForm : K.lowForm 2 (preparedParentCellProbe D Q) =
        K.lowForm 2 (jetLowSelectLabels α ψ) := by
      simp only [K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm, preparedParentCellProbe_select_value D Q]
      rfl
    change K.lowForm 2 (preparedParentCellProbe D Q) = _
    rw [hForm, JetKernel.lowForm_selectLabels]
    have hsector (m : Fin 4 → JetMultiIndex) :
        (∑' x : Fin 4 → Position, K.value 4 (fun i => (α i, m i)) x *
          ∏ i, ((ψ i).jet (m i)).latticeValue (x i)) = torusPairing q (H m) / 2 := by
      let B : Probe j 4 := ⟨α, fun i => quarticJetPacket (Q.packet i) (m i)⟩
      have hV (x : Fin 4 → Position) (i : Fin 4) :
          ((ψ i).jet (m i)).latticeValue (x i) =
            (preparedParentCellPacket D (B.packet i) (B.color i)).latticeValue (x i) :=
        quarticJetPacket_cellValue D hj _ _ _ _
      simp_rw [hV]
      rw [chargeQuarticJet_sector_eq_torus D hj K α m hrec (hK m) B]
      congr 1
      unfold torusPairing
      rw [hc]
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      simp only [B, Q, printedInverseChargeProbe, quarticJetPacket, H, quarticJetFactor,
        phase, Finset.prod_mul_distrib]
      ring
    simp_rw [hsector, div_eq_mul_inv, ← Finset.sum_mul]
    have hp : torusPairing q (fun k => ∑ m, H m k) = ∑ m, torusPairing q (H m) := by
      unfold torusPairing
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun m _ => integrable_torusTest_of_continuous q (hH m)), Finset.mul_sum]
    change printedPreparedFibreFactor 4 * ((∑ m, torusPairing q (H m)) * (2 : ℂ)⁻¹) =
      torusPairing q F
    rw [show F = (fun k => (printedPreparedFibreFactor 4 / 2) * ∑ m, H m k) from rfl,
      torusPairing_const_mul, hp]
    ring
  · have hphase : phase 0 = 1 := by simp [phase, positionCharacter]
    unfold F
    simp only [H, hphase, mul_one, quarticJetFactor_at_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), JetKernel.symbol_at_zero]
    simp [chargeQuarticJetDensity, positionCharacter]

end TiltedIsing.Impl.Reference.GMT17Printed
