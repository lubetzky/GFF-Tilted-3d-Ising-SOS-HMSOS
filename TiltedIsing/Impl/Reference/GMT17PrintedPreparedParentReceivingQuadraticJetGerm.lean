-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticJetGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketSupport
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import Mathlib.Tactic

/-! # The ordered quadratic conserving germ with retained derivatives -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory Filter
open scoped ContDiff Topology

private noncomputable def quadraticJetDensity (K : JetKernel chartCellFermi)
    (w : Fin 2) (m : Fin 2 → JetMultiIndex) (k : Fin 2 → Momentum) : ℂ :=
  ∑' x : RGAnchoredPositionTuple 1,
    K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val *
      ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))

private noncomputable def quadraticJetFactor (m : Fin 2 → JetMultiIndex) (k : Fin 2 → Momentum) : ℂ :=
  ∏ i, jetDerivativePolynomial (m i) (quarticJetMomentum (k i))

private theorem quadraticJetDensity_continuous (K : JetKernel chartCellFermi)
    (w : Fin 2) (m : Fin 2 → JetMultiIndex)
    (hK : Summable fun x : RGAnchoredPositionTuple 1 =>
      ‖K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val‖) :
    Continuous (quadraticJetDensity K w m) := by
  unfold quadraticJetDensity
  apply continuous_tsum (u := fun x : RGAnchoredPositionTuple 1 =>
    ‖K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val‖)
  · intro x
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro i _
    unfold positionCharacter
    fun_prop
  · exact hK
  · intro x k
    simp [norm_positionCharacter_eq_one]

private theorem quadraticJet_sector_eq_torus (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi)
    (w : Fin 2) (m : Fin 2 → JetMultiIndex)
    (hK : Summable fun x : RGAnchoredPositionTuple 1 => ‖K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val‖)
    (q : Probe j 2) :
    (∑' x : Fin 2 → Position, K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x *
      ∏ i, (preparedParentCellPacket D (q.packet i) (q.color i)).latticeValue (x i)) =
      torusPairing (⟨fun _ => 0, q.packet⟩ : Probe j 2) (quadraticJetDensity K w m) / 2 := by
  let Q : Probe j 2 := ⟨fun _ => 0, q.packet⟩
  let a : Fin 2 → JetLeg := fun i => (jetQuadraticLabels w i, m i)
  let ψ (i : Fin 2) := (preparedParentCellPacket D (q.packet i) (q.color i)).latticeValue
  let F (x : Fin 2 → Position) := ∏ i : Fin 1, ψ i.succ (x i.succ)
  have hψ₀ : Summable (fun b => ‖ψ 0 b‖) := by
    have h := preparedParentCellProbe_summableFirst D hj q (q.color 0, JetMultiIndex.zero)
    simp only [preparedParentCellProbe_select_value D q] at h
    simpa only [jetLowSelectLabels_jetValue, ite_true, JetLowFunction.jet_zero_latticeValue] using h
  let B (i : Fin 1) := ∑' b : Position, ‖packetAt (q.packet i.succ) b‖
  have hF (x : Fin 2 → Position) : ‖F x‖ ≤ ∏ i, B i := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro i _
    rw [show ψ i.succ (x i.succ) = _ from quadraticCellPacket_value D hj q i.succ (x i.succ)]
    exact (packetAt_summable_norm _).le_tsum _ (fun _ _ => norm_nonneg _)
  have hSector : (∑' x : Fin 2 → Position, K.value 2 a x * ∏ i, ψ i (x i)) =
      K.sectorForm 1 a (ψ 0) F := by
    unfold JetKernel.sectorForm
    exact tsum_congr fun x => by rw [Fin.prod_univ_succ, ← mul_assoc]
  change (∑' x : Fin 2 → Position, K.value 2 a x * ∏ i, ψ i (x i)) = _
  rw [hSector, K.sectorForm_eq_relative 1 a hK (ψ 0) hψ₀ F _ hF]
  have hmomentum : jetWordMomentum chartCellFermi a = 0 := quadraticWord_cellMomentum w
  have hInner (x : RGAnchoredPositionTuple 1) (b : Position) :
      renormalizedLatticeCharacter (jetWordMomentum chartCellFermi a) b * ψ 0 b *
        F (fun i => x.val i + b) =
      ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b)) := by
    rw [hmomentum, Fin.prod_univ_succ]
    have hzero : renormalizedLatticeCharacter 0 b = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    rw [hzero, one_mul, x.property, show (0, 0) + b = b from zero_add b]
    simp only [F, ψ, quadraticCellPacket_value D hj]
  simp_rw [hInner, quadratic_cellAnchors_eq_torus hj q]
  let H (x : RGAnchoredPositionTuple 1) (k : Fin 2 → Momentum) :=
    K.value 2 a x.val * ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))
  have hcont (x : RGAnchoredPositionTuple 1) : Continuous (H x) := by
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro i _
    unfold positionCharacter
    fun_prop
  have hbound (x : RGAnchoredPositionTuple 1) (k : Fin 2 → Momentum) :
      ‖H x k‖ ≤ ‖K.value 2 a x.val‖ := by
    simp [H, norm_positionCharacter_eq_one]
  have hts := (torusPairing_hasSum_of_norm_bound Q H hcont hK hbound).tsum_eq
  have hp (x : RGAnchoredPositionTuple 1) : torusPairing Q (H x) =
      K.value 2 a x.val *
        torusPairing Q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) :=
    torusPairing_const_mul Q _ _
  change _ = torusPairing Q (fun k => ∑' x, H x k) / 2
  rw [← hts]
  simp_rw [hp, div_eq_mul_inv, ← mul_assoc, tsum_mul_right]
  rfl

private theorem quadraticJetProbe_pairing {j : ℕ} (q : Probe j 2)
    (m : Fin 2 → JetMultiIndex) (F : (Fin 2 → Momentum) → ℂ) :
    torusPairing (⟨q.color, fun i => quarticJetPacket (q.packet i) (m i)⟩ : Probe j 2) F =
      torusPairing q (fun k => F k * quadraticJetFactor m k) := by
  unfold torusPairing
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  simp only [quarticJetPacket, quadraticJetFactor, Finset.prod_mul_distrib]
  ring

private noncomputable def quadraticFullDensity (K : JetKernel chartCellFermi)
    (w : Fin 2) (k : Fin 2 → Momentum) : ℂ :=
  (printedPreparedFibreFactor 2 / 2) * ∑ m, quadraticJetDensity K w m k * quadraticJetFactor m k

private theorem quadraticFullDensity_pairing (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (K : JetKernel chartCellFermi) (w : Fin 2)
    (hK : ∀ m : Fin 2 → JetMultiIndex, Summable fun x : RGAnchoredPositionTuple 1 =>
      ‖K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val‖)
    (q : Probe j 2) (hc : q.color = jetQuadraticLabels w) :
    K.lowForm 0 (preparedParentCellProbe D q) =
      torusPairing (⟨fun _ => 0, q.packet⟩ : Probe j 2) (quadraticFullDensity K w) := by
  let Q : Probe j 2 := ⟨fun _ => 0, q.packet⟩
  let H (m : Fin 2 → JetMultiIndex) (k : Fin 2 → Momentum) :=
    quadraticJetDensity K w m k * quadraticJetFactor m k
  have hH (m : Fin 2 → JetMultiIndex) : Continuous (H m) := by
    refine (quadraticJetDensity_continuous K w m (hK m)).mul ?_
    unfold quadraticJetFactor
    exact continuous_finsetProd _ fun i _ => (jetDerivativePolynomial_contDiff (m i)).continuous.comp
      (by unfold quarticJetMomentum; fun_prop)
  let ψ (i : Fin 2) := preparedParentCellPacket D (q.packet i) (q.color i)
  have hForm : K.lowForm 0 (preparedParentCellProbe D q) =
      K.lowForm 0 (jetLowSelectLabels q.color ψ) := by
    dsimp only [ψ]
    simp only [K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm, preparedParentCellProbe_select_value D q]
  rw [hForm, JetKernel.lowForm_selectLabels]
  have hsector (m : Fin 2 → JetMultiIndex) :
      (∑' x : Fin 2 → Position, K.value 2 (fun i => (q.color i, m i)) x *
        ∏ i, ((ψ i).jet (m i)).latticeValue (x i)) = torusPairing Q (H m) / 2 := by
    let T : Probe j 2 := ⟨q.color, fun i => quarticJetPacket (q.packet i) (m i)⟩
    have hV (x : Fin 2 → Position) (i : Fin 2) :
        ((ψ i).jet (m i)).latticeValue (x i) =
          (preparedParentCellPacket D (T.packet i) (T.color i)).latticeValue (x i) :=
      quarticJetPacket_cellValue D hj _ _ _ _
    simp_rw [hV]
    have he : (fun i => (q.color i, m i)) = fun i => (jetQuadraticLabels w i, m i) := by rw [hc]
    rw [he, quadraticJet_sector_eq_torus D hj K w m (hK m) T]
    exact congrArg (· / 2) (quadraticJetProbe_pairing Q m _)
  simp_rw [hsector, div_eq_mul_inv, ← Finset.sum_mul]
  have hp : torusPairing Q (fun k => ∑ m, H m k) = ∑ m, torusPairing Q (H m) := by
    unfold torusPairing
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun m _ => integrable_torusTest_of_continuous Q (hH m)),
      Finset.mul_sum]
  change printedPreparedFibreFactor 2 * ((∑ m, torusPairing Q (H m)) * (2 : ℂ)⁻¹) =
    torusPairing Q (quadraticFullDensity K w)
  rw [show quadraticFullDensity K w = (fun k => (printedPreparedFibreFactor 2 / 2) * ∑ m, H m k) from rfl,
    torusPairing_const_mul, hp]
  ring

private theorem quadraticFullDensity_conserving (K : JetKernel chartCellFermi) (w : Fin 2) (p : Momentum) :
    quadraticFullDensity K w ![-chartCellMomentum p, chartCellMomentum p] =
      (printedPreparedFibreFactor 2 / 2) * K.symbol 1 (jetQuadraticLabels w) (fun _ => p) := by
  unfold quadraticFullDensity JetKernel.symbol
  apply congrArg ((printedPreparedFibreFactor 2 / 2) * ·)
  apply Finset.sum_congr rfl
  intro m _
  have hq0 : quarticJetMomentum (![-chartCellMomentum p, chartCellMomentum p] 0) = p :=
    quarticJetMomentum_fold p
  have hq1 : quarticJetMomentum (![-chartCellMomentum p, chartCellMomentum p] 1) = -p := by
    change quarticJetMomentum (chartCellMomentum p) = -p
    apply Prod.ext <;> simp [quarticJetMomentum, chartCellMomentum] <;> ring
  have hb : jetLabelSign (jetQuadraticLabels w 0) = 1 := by fin_cases w <;> rfl
  have hw : jetLabelSign (jetQuadraticLabels w 1) = -1 := by fin_cases w <;> rfl
  have hfactor : quadraticJetFactor m ![-chartCellMomentum p, chartCellMomentum p] =
      jetWordMultiplier (jetQuadraticLabels w) m (fun _ => p) := by
    rw [quadraticJetFactor, jetWordMultiplier, Fin.prod_univ_two, Fin.prod_univ_two, hq0, hq1]
    obtain ⟨x, y⟩ := p
    rw [← jetDerivativePolynomial_signed _ _ ⟨x, y⟩,
      ← jetDerivativePolynomial_signed _ _ ⟨x, y⟩]
    simp [jetSignedCoordinates, hb, hw]
  rw [hfactor]
  simp_rw [quadraticJetDensity, ← tsum_mul_right]
  apply tsum_congr
  intro x
  rw [Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [hb, hw, Matrix.cons_val_zero, Matrix.cons_val_one, x.property,
    show chartCellDisplacement (0, 0) = (0, 0) by simp [chartCellDisplacement],
    rgIntegerDisplacement, momentumPairing, Int.cast_zero, mul_zero, add_zero, zero_add,
    positionCharacter, Complex.ofReal_zero]
  have h := quadraticCell_phase p (x.val 1)
  unfold positionCharacter at h
  have he := congrArg (fun q => K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val * q *
    jetWordMultiplier (jetQuadraticLabels w) m (fun _ => p)) h
  simpa [rgIntegerDisplacement, momentumPairing, neg_add_rev, add_comm] using he

/-- The conserving germ of the actual ordered two-leg row reads the
chart symbol with all derivative sectors at the folded physical momentum. -/
theorem preparedParent_quadraticJet_hasConservingGerm (D : InfraredShellData)
    (j : ℕ) (K : JetKernel chartCellFermi) (w : Fin 2)
    (hK : ∀ m : Fin 2 → JetMultiIndex, Summable fun x : RGAnchoredPositionTuple 1 =>
      ‖K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val‖) :
    HasConservingGerm (fun q : Probe (j + 1) 2 => K.lowForm 0 (preparedParentCellProbe D q))
      (jetQuadraticLabels w) (fun p =>
        (printedPreparedFibreFactor 2 / 2) * K.symbol 1 (jetQuadraticLabels w)
          (fun _ => ((p 0).1 + (p 0).2, (p 0).1 - (p 0).2))) := by
  have hF : Continuous (quadraticFullDensity K w) := by
    unfold quadraticFullDensity
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro m _
    refine (quadraticJetDensity_continuous K w m (hK m)).mul ?_
    unfold quadraticJetFactor
    exact continuous_finsetProd _ fun i _ => (jetDerivativePolynomial_contDiff (m i)).continuous.comp
      (by unfold quarticJetMomentum; fun_prop)
  have he (p : FreeMomenta 1) : quadraticFullDensity K w (conservingMomenta p) =
      (printedPreparedFibreFactor 2 / 2) * K.symbol 1 (jetQuadraticLabels w)
        (fun _ => ((p 0).1 + (p 0).2, (p 0).1 - (p 0).2)) := by
    let u : Momentum := ((p 0).1 + (p 0).2, (p 0).1 - (p 0).2)
    have hu : chartCellMomentum u = p 0 := by apply Prod.ext <;> dsimp [u, chartCellMomentum] <;> ring
    have hp : conservingMomenta p = ![-chartCellMomentum u, chartCellMomentum u] := by
      rw [hu]
      funext i
      fin_cases i <;> simp [conservingMomenta]
    rw [hp]
    exact quadraticFullDensity_conserving K w u
  have he' : quadraticFullDensity K w ∘ conservingMomenta = (fun p =>
      (printedPreparedFibreFactor 2 / 2) * K.symbol 1 (jetQuadraticLabels w)
        (fun _ => ((p 0).1 + (p 0).2, (p 0).1 - (p 0).2))) := funext he
  refine ⟨1, zero_lt_one, ?_, fun q hc _ => ?_⟩
  · rw [← he']
    exact (hF.comp continuous_conservingTuple).continuousOn
  change K.lowForm 0 (preparedParentCellProbe D q) = _
  rw [quadraticFullDensity_pairing D (by omega) K w hK q hc,
    preparedParent_diagonal_torusPairing_eq_conservingPairing _ 0 rfl]
  change conservingPairing q (quadraticFullDensity K w ∘ conservingMomenta) = _
  rw [he']

end TiltedIsing.Impl.Reference.GMT17Printed
