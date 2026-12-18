-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneMatrix
import Mathlib.Tactic

/-! # The two physical jet blocks on a sampled mode -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The monochromatic jet part of a bare sampled column. -/
@[expose] noncomputable def physicalT3UVModeJet
    (black : Bool) (w : Fin 2) (q : ℝ × ℝ) (j : JetLeg) : ℂ :=
  if j.1 = (if black then jetBlackLabel w else jetWhiteLabel w)
  then jetLegMultiplier j.1 j.2 q else 0

private theorem black_label_even (w : Fin 2) : (jetBlackLabel w).val % 2 = 0 := by
  change (2 * w.val) % 2 = 0
  omega

private theorem white_label_odd (w : Fin 2) : (jetWhiteLabel w).val % 2 = 1 := by
  change (2 * w.val + 1) % 2 = 1
  omega

private theorem black_label_flavor (w : Fin 2) :
    infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide

private theorem white_label_flavor (w : Fin 2) :
    infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide

private theorem black_label_eq_of_even (b : Fin 4) (hb : b.val % 2 = 0) :
    jetBlackLabel (infraredLabelFlavor b) = b := by
  apply Fin.ext
  change 2 * (b.val / 2) = b.val
  omega

private theorem white_label_eq_of_odd (b : Fin 4) (hb : b.val % 2 = 1) :
    jetWhiteLabel (infraredLabelFlavor b) = b := by
  apply Fin.ext
  change 2 * (b.val / 2) + 1 = b.val
  omega

private theorem sum_local_right (P : PhysicalDispersionSetup) (w : Fin 2)
    (q : ℝ × ℝ) (b : JetLeg) :
    (∑ j, physicalT3UVLocalMatrix P j b * physicalT3UVModeJet true w q j) =
      ∑ a : Option (Fin 2), if b = (jetWhiteLabel w,a.elim JetMultiIndex.zero JetMultiIndex.unit)
        then lastMode_compensatingJetCoefficient P w a else 0 := by
  classical
  simp only [physicalT3UVLocalMatrix, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  let term (w' : Fin 2) (a : Option (Fin 2)) (j : JetLeg) :=
    (if j = (jetBlackLabel w',JetMultiIndex.zero) ∧
        b = (jetWhiteLabel w',a.elim JetMultiIndex.zero JetMultiIndex.unit)
      then lastMode_compensatingJetCoefficient P w' a else 0) *
    physicalT3UVModeJet true w q j
  change (∑ w', ∑ a, ∑ j, term w' a j) = _
  have hterm (w' : Fin 2) (a : Option (Fin 2)) :
      (∑ j, term w' a j) = term w' a (jetBlackLabel w',JetMultiIndex.zero) := by
    apply Fintype.sum_eq_single
    intro j hj
    simp [term,hj]
  simp_rw [hterm]
  rw [Fintype.sum_eq_single w]
  · simp [term, physicalT3UVModeJet, jetLegMultiplier_zero]
  · intro w' h
    have h' : jetBlackLabel w' ≠ jetBlackLabel w := fun e => h (by
      simpa only [black_label_flavor] using congrArg infraredLabelFlavor e)
    simp [term, physicalT3UVModeJet, h']

private theorem sum_local_left (P : PhysicalDispersionSetup) (w : Fin 2)
    (q : ℝ × ℝ) (b : JetLeg) :
    (∑ j, physicalT3UVLocalMatrix P b j * physicalT3UVModeJet false w q j) =
      if b = (jetBlackLabel w,JetMultiIndex.zero) then vacuumPlanarSectionJet P w q else 0 := by
  classical
  simp only [physicalT3UVLocalMatrix, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  let leg (w' : Fin 2) (a : Option (Fin 2)) : JetLeg :=
    (jetWhiteLabel w', a.elim JetMultiIndex.zero JetMultiIndex.unit)
  let term (w' : Fin 2) (a : Option (Fin 2)) (j : JetLeg) :=
    (if b = (jetBlackLabel w',JetMultiIndex.zero) ∧ j = leg w' a
      then lastMode_compensatingJetCoefficient P w' a else 0) *
    physicalT3UVModeJet false w q j
  change (∑ w', ∑ a, ∑ j, term w' a j) = _
  have hterm (w' : Fin 2) (a : Option (Fin 2)) : (∑ j, term w' a j) = term w' a (leg w' a) := by
    apply Fintype.sum_eq_single
    intro j hj
    simp [term,hj]
  simp_rw [hterm]
  rw [Fintype.sum_eq_single w]
  · by_cases h : b = (jetBlackLabel w,JetMultiIndex.zero)
    · simp only [term, h, true_and, ite_true, physicalT3UVModeJet, leg, Bool.false_eq_true,
        ite_false, if_pos rfl]
      exact (lastMode_compensatingJet_eq_onsiteSymbol P w q).symm
    · simp [term, h]
  · intro w' h
    have h' : jetWhiteLabel w' ≠ jetWhiteLabel w := fun e => h (by
      simpa only [white_label_flavor] using congrArg infraredLabelFlavor e)
    simp [term, physicalT3UVModeJet, leg, h']

private theorem pairSymbol_black_test (O : AdaptedInfraredCutoffData)
    (w : Fin 2) (q : ℝ × ℝ) (b : JetLeg) (a : JetMultiIndex) :
    physicalT3UVPairSymbol O q b (jetWhiteLabel w,a) =
      physicalT3UVModeJet true w q b * jetLegMultiplier (jetWhiteLabel w) a q *
        vacuumPlanarSectionDiagonal O 0 w q := by
  have h : b.1.val % 2 = 0 ∧ infraredLabelFlavor b.1 = w ↔ b.1 = jetBlackLabel w := by
    constructor
    · rintro ⟨hb,hw⟩
      rw [← hw,black_label_eq_of_even b.1 hb]
    · intro h
      simp [h,black_label_even,black_label_flavor]
  simp only [physicalT3UVPairSymbol, physicalT3UVModeJet, white_label_odd, white_label_flavor,
    true_and, h, ite_true, mul_ite, ite_mul, zero_mul]
  split_ifs with e
  · rw [e,black_label_flavor]
  · rfl

private theorem pairSymbol_white_test (O : AdaptedInfraredCutoffData)
    (w : Fin 2) (q : ℝ × ℝ) (a : JetLeg) :
    physicalT3UVPairSymbol O q (jetBlackLabel w,JetMultiIndex.zero) a =
      physicalT3UVModeJet false w q a * vacuumPlanarSectionDiagonal O 0 w q := by
  have h : a.1.val % 2 = 1 ∧ w = infraredLabelFlavor a.1 ↔ a.1 = jetWhiteLabel w := by
    constructor
    · rintro ⟨ha,hw⟩
      rw [hw,white_label_eq_of_odd a.1 ha]
    · intro h
      simp [h,white_label_odd,white_label_flavor]
  simp [physicalT3UVPairSymbol, physicalT3UVModeJet, black_label_even, black_label_flavor,
    jetLegMultiplier_zero, h, ite_mul]

/-- In the Fourier symbol both reciprocal insertions have the same scalar
eigenvalue. The white orientation uses the transpose of the native product. -/
theorem physicalT3_uvInsertionSymbol_mul_modeJet
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (black : Bool) (w : Fin 2) (q : ℝ × ℝ) (i : JetLeg) :
    let C := physicalT3UVPairSymbol O q
    let J := physicalT3UVLocalMatrix P
    let v := physicalT3UVModeJet black w q
    (∑ j, (if black then -∑ b, C i b * J j b else -∑ b, C b i * J b j) * v j) =
      -(vacuumPlanarSectionDiagonal O 0 w q * vacuumPlanarSectionJet P w q) * v i := by
  classical
  intro C J v
  let L (b : JetLeg) := if black then C i b else C b i
  let B (b j : JetLeg) := if black then J j b else J b j
  have hsum : (∑ j, -(∑ b, L b * B b j) * v j) =
      -(∑ b, L b * ∑ j, B b j * v j) := by
    calc
      _ = -(∑ j, ∑ b, L b * (B b j * v j)) := by
        simp only [neg_mul, Finset.sum_mul, mul_assoc, Finset.sum_neg_distrib]
      _ = -(∑ b, ∑ j, L b * (B b j * v j)) := congrArg Neg.neg Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  have hm (j : JetLeg) :
      (if black then -∑ b, C i b * J j b else -∑ b, C b i * J b j) =
      -(∑ b, L b * B b j) := by
    cases black <;> rfl
  simp_rw [hm]
  rw [hsum]
  cases black
  · change -(∑ b, C b i * ∑ j, J b j * physicalT3UVModeJet false w q j) = _
    have hTest (b : JetLeg) : (∑ j, J b j * physicalT3UVModeJet false w q j) =
        if b = (jetBlackLabel w,JetMultiIndex.zero) then vacuumPlanarSectionJet P w q else 0 :=
      sum_local_left P w q b
    simp only [hTest, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show C (jetBlackLabel w,JetMultiIndex.zero) i = _ from pairSymbol_white_test O w q i]
    change -(physicalT3UVModeJet false w q i * _ * _) = _ * physicalT3UVModeJet false w q i
    ring
  · change -(∑ b, C i b * ∑ j, J j b * physicalT3UVModeJet true w q j) = _
    have hTest (b : JetLeg) : (∑ j, J j b * physicalT3UVModeJet true w q j) =
        ∑ a : Option (Fin 2), if b = (jetWhiteLabel w,a.elim JetMultiIndex.zero JetMultiIndex.unit)
          then lastMode_compensatingJetCoefficient P w a else 0 := sum_local_right P w q b
    simp only [hTest, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [C, pairSymbol_black_test]
    simp_rw [show ∀ (x t g c : ℂ), (x * t) * g * c = (x*g) * (c*t) by intros; ring]
    rw [← Finset.mul_sum, ← lastMode_compensatingJet_eq_onsiteSymbol]
    change -(physicalT3UVModeJet true w q i * _ * _) = _ * physicalT3UVModeJet true w q i
    simp only [vacuumPlanarSectionJet] <;> ring

end TiltedIsing.Impl.RG.Packet3
