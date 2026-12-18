-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketSupport
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import Mathlib.Tactic

/-! # Conserving four-leg germ with the actual derivative labels -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

private def quarticJetMomentum (p : Momentum) : Momentum :=
  -(p.1 + p.2, p.1 - p.2)

private theorem quarticJetMomentum_fold (q : Momentum) :
    quarticJetMomentum (-chartCellMomentum q) = q :=
  foldCellMomentum_unfold q

private noncomputable def quarticJetPacket {j : ℕ} (b : Packet j) (m : JetMultiIndex) : Packet j where
  density p := b.density p * jetDerivativePolynomial m (quarticJetMomentum p)
  smooth := b.smooth.mul ((jetDerivativePolynomial_contDiff m).comp
    (by unfold quarticJetMomentum; fun_prop))
  supported := fun p h => b.supported (left_ne_zero_of_mul h)

private theorem quarticJetPacket_cellValue (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (b : Packet j) (α : Fin 4) (m : JetMultiIndex) (x : Position) :
    ((preparedParentCellPacket D b α).jet m).latticeValue x =
      (preparedParentCellPacket D (quarticJetPacket b m) α).latticeValue x := by
  unfold JetLowFunction.latticeValue
  rw [preparedParentCellPacket, JetLowFunction.ofSmoothDensity_jet_value _ _ _ _
    (preparedParentCellDensity_zero D hj _)]
  rw [← show ((preparedParentCellPacket D (quarticJetPacket b m) α).jet JetMultiIndex.zero).value _ =
    (preparedParentCellPacket D (quarticJetPacket b m) α).value _ from rfl,
    preparedParentCellPacket, JetLowFunction.ofSmoothDensity_jet_value _ _ _ _
      (preparedParentCellDensity_zero D hj _)]
  simp only [jetDerivativePolynomial_zero, mul_one]
  congr 1
  funext p
  simp only [preparedParentCellDensity, quarticJetPacket, quarticJetMomentum_fold, mul_assoc]

private noncomputable def quarticJetDensity (K : JetKernel chartCellFermi)
    (m : Fin 4 → JetMultiIndex) (k : Fin 4 → Momentum) : ℂ :=
  ∑' x : RGAnchoredPositionTuple 3,
    K.value 4 (fun i => (i, m i)) x.val *
      ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))

private theorem quarticJetDensity_continuous (K : JetKernel chartCellFermi)
    (m : Fin 4 → JetMultiIndex)
    (hK : Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 (fun i => (i, m i)) x.val‖) :
    Continuous (quarticJetDensity K m) := by
  unfold quarticJetDensity
  apply continuous_tsum (u := fun x : RGAnchoredPositionTuple 3 =>
    ‖K.value 4 (fun i => (i, m i)) x.val‖)
  · intro x
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro i _
    unfold positionCharacter
    fun_prop
  · exact hK
  · intro x k
    simp [norm_prod, norm_positionCharacter_eq_one]

private theorem quarticJet_sector_eq_torus (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi)
    (m : Fin 4 → JetMultiIndex)
    (hK : Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 (fun i => (i, m i)) x.val‖)
    (q : Probe j 4) (hc : q.color = id) :
    (∑' x : Fin 4 → Position, K.value 4 (fun i => (i, m i)) x *
      ∏ i, (preparedParentCellPacket D (q.packet i) (q.color i)).latticeValue (x i)) =
      torusPairing q (quarticJetDensity K m) / 2 := by
  let a : Fin 4 → JetLeg := fun i => (i, m i)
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
  have hmomentum : jetWordMomentum chartCellFermi a = 0 := quarticWord_cellMomentum
  have hInner (x : RGAnchoredPositionTuple 3) (b : Position) :
      renormalizedLatticeCharacter (jetWordMomentum chartCellFermi a) b * ψ 0 b *
        F (fun i => x.val i + b) =
      ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b)) := by
    rw [hmomentum, Fin.prod_univ_succ]
    have hzero : renormalizedLatticeCharacter 0 b = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    rw [hzero, one_mul, x.property, show (0, 0) + b = b from zero_add b]
    simp only [F, ψ, quarticCellPacket_value D hj]
  simp_rw [hInner, quartic_cellAnchors_eq_torus hj q hc]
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
  have hts := (torusPairing_hasSum_of_norm_bound q H hcont hK hbound).tsum_eq
  have hp (x : RGAnchoredPositionTuple 3) : torusPairing q (H x) =
      K.value 4 a x.val *
        torusPairing q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) :=
    torusPairing_const_mul q _ _
  change _ = torusPairing q (fun k => ∑' x, H x k) / 2
  rw [← hts]
  simp_rw [hp, div_eq_mul_inv, ← mul_assoc, tsum_mul_right]

private noncomputable def quarticJetFactor (m : Fin 4 → JetMultiIndex) (k : Fin 4 → Momentum) : ℂ :=
  ∏ i, jetDerivativePolynomial (m i) (quarticJetMomentum (k i))

private theorem quarticJetProbe_pairing {j : ℕ} (q : Probe j 4)
    (m : Fin 4 → JetMultiIndex) (F : (Fin 4 → Momentum) → ℂ) :
    torusPairing (⟨q.color, fun i => quarticJetPacket (q.packet i) (m i)⟩ : Probe j 4) F =
      torusPairing q (fun k => F k * quarticJetFactor m k) := by
  unfold torusPairing
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  simp only [quarticJetPacket, quarticJetFactor, Finset.prod_mul_distrib]
  ring

private theorem quarticJetFactor_at_zero (m : Fin 4 → JetMultiIndex) :
    quarticJetFactor m 0 = if m = fun _ => JetMultiIndex.zero then 1 else 0 := by
  classical
  by_cases hm : m = fun _ => JetMultiIndex.zero
  · simp [hm, quarticJetFactor]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hi' : (m i).val ≠ 0 := fun h => hi (Subtype.ext h)
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hi'
  have hpow : (m i).val d ≠ 0 := hd
  rw [ite_eq_right hm]
  unfold quarticJetFactor
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  unfold jetDerivativePolynomial
  refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
  have hz : jetMomentumCoordinate (quarticJetMomentum ((0 : Fin 4 → Momentum) i)) d = 0 := by
    fin_cases d <;> simp [quarticJetMomentum, jetMomentumCoordinate]
  rw [hz, Complex.ofReal_zero, mul_zero, zero_pow hpow]

/-- Derivative labels contribute continuous momentum polynomials to
the conserving density. The polynomials of positive order vanish at
zero, so this germ reads the full kernel's quartic without a jet restriction. -/
theorem preparedParent_quarticJet_hasConservingGerm (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi)
    (hK : ∀ m : Fin 4 → JetMultiIndex,
      Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 (fun i => (i, m i)) x.val‖) :
    ∃ F : (Fin 4 → Momentum) → ℂ,
      HasConservingGerm (fun q : Probe j 4 => K.lowForm 2 (preparedParentCellProbe D q))
        id (F ∘ conservingMomenta) ∧
      ∀ s : ℝ, F 0 = (printedPreparedFibreFactor 4 / 2) * (K.localReadout s).quartic := by
  classical
  let H (m : Fin 4 → JetMultiIndex) (k : Fin 4 → Momentum) :=
    quarticJetDensity K m k * quarticJetFactor m k
  let F (k : Fin 4 → Momentum) := (printedPreparedFibreFactor 4 / 2) * ∑ m, H m k
  have hH (m : Fin 4 → JetMultiIndex) : Continuous (H m) := by
    refine (quarticJetDensity_continuous K m (hK m)).mul ?_
    unfold quarticJetFactor
    exact continuous_finsetProd _ fun i _ => (jetDerivativePolynomial_contDiff (m i)).continuous.comp
      (by unfold quarticJetMomentum; fun_prop)
  refine ⟨F, ?_, ?_⟩
  · apply hasConservingGerm_torusPairing_of_color (n := 3) sum_fermiPoint_quartic
    · exact (continuous_finsetSum _ fun m _ => hH m).const_mul _
    intro q hc
    let ψ (i : Fin 4) := preparedParentCellPacket D (q.packet i) (q.color i)
    have hForm : K.lowForm 2 (preparedParentCellProbe D q) =
        K.lowForm 2 (jetLowSelectLabels q.color ψ) := by
      dsimp only [ψ]
      simp only [K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm, preparedParentCellProbe_select_value D q]
    rw [hForm, JetKernel.lowForm_selectLabels]
    have hsector (m : Fin 4 → JetMultiIndex) :
        (∑' x : Fin 4 → Position, K.value 4 (fun i => (q.color i, m i)) x *
          ∏ i, ((ψ i).jet (m i)).latticeValue (x i)) = torusPairing q (H m) / 2 := by
      let Q : Probe j 4 := ⟨q.color, fun i => quarticJetPacket (q.packet i) (m i)⟩
      have hQ : Q.color = id := hc
      have hV (x : Fin 4 → Position) (i : Fin 4) :
          ((ψ i).jet (m i)).latticeValue (x i) =
            (preparedParentCellPacket D (Q.packet i) (Q.color i)).latticeValue (x i) :=
        quarticJetPacket_cellValue D hj _ _ _ _
      simp_rw [hV]
      have he : (fun i => (q.color i, m i)) = fun i => (i, m i) := by rw [hc]
      rw [he, quarticJet_sector_eq_torus D hj K m (hK m) Q hQ, quarticJetProbe_pairing]
    simp_rw [hsector, div_eq_mul_inv, ← Finset.sum_mul]
    have hp : torusPairing q (fun k => ∑ m, H m k) = ∑ m, torusPairing q (H m) := by
      unfold torusPairing
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun m _ => integrable_torusTest_of_continuous q (hH m)),
        Finset.mul_sum]
    change printedPreparedFibreFactor 4 * ((∑ m, torusPairing q (H m)) * (2 : ℂ)⁻¹) =
      torusPairing q F
    rw [show F = (fun k => (printedPreparedFibreFactor 4 / 2) * ∑ m, H m k) from rfl,
      torusPairing_const_mul, hp]
    ring
  · intro s
    have hz : F 0 = preparedParentQuarticDensity K 0 := by
      unfold F
      congr 1
      simp only [H, quarticJetFactor_at_zero, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      rfl
    rw [hz, preparedParentQuarticDensity_zero K s]

end TiltedIsing.Impl.Reference.GMT17Printed
