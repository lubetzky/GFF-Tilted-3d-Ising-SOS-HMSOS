-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import Mathlib.Tactic

/-! # The quadratic cell test in physical conserving momenta -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory

private theorem quadraticWord_cellMomentum (w : Fin 2) :
    jetWordMomentum chartCellFermi (jetQuadraticWord w JetMultiIndex.zero) = 0 := by
  fin_cases w <;> simp [jetWordMomentum, Fin.sum_univ_two, jetQuadraticWord,
    infraredLabelFlavor, infraredSignedMomentum, jetBlackLabel, jetWhiteLabel]

private theorem quadraticCellPacket_value (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (q : Probe j 2) (i : Fin 2) (x : Position) :
    (preparedParentCellPacket D (q.packet i) (q.color i)).latticeValue x =
      packetAt (q.packet i) (chartCellDisplacement x) := by
  have h := bareCellPacket_at_site D hj (q.packet i) (q.color i) x
  have hx : chartCellSite (q.color i) x - chartCellSite (q.color i) 0 = chartCellDisplacement x := by
    have h := chartCellSite_add (q.color i) 0 x
    rw [zero_add] at h
    rw [h]
    abel
  rw [hx] at h
  exact h

private theorem quadratic_cellAnchors_eq_torus {j : ℕ} (hj : 1 ≤ j)
    (q : Probe j 2) (x : RGAnchoredPositionTuple 1) :
    let Q : Probe j 2 := ⟨fun _ => 0, q.packet⟩
    (∑' b : Position, ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b))) =
      torusPairing Q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) / 2 := by
  intro Q
  let y (i : Fin 2) := chartCellDisplacement (x.val i)
  have h := (preparedParent_torusPairing_hasSum_anchors Q y).tsum_eq
  have hphase (t : Position) : positionCharacter (∑ i, fermiPoint (Q.color i)) t = 1 := by
    simp [Q, fermiPoint, positionCharacter]
  simp only [hphase, one_mul] at h
  have he := printedPrepared_packet_anchors_eq_two_even_of_le_four (n := 1) hj (by decide) q y
  dsimp only [Q] at h
  dsimp only at he
  rw [← h, he]
  have hDisp (u v : Position) : chartCellDisplacement (u + v) =
      chartCellDisplacement u + chartCellDisplacement v := by
    apply Prod.ext <;> simp [chartCellDisplacement] <;> ring
  simp only [hDisp, y]
  ring

/-- The Fourier density of an ordered cell bilinear with all derivatives
on the coefficient side set to zero. The physical anchor counts both
checkerboard starts and the chart test includes the factorial `2!`. -/
@[expose] noncomputable def preparedParentQuadraticDensity (K : JetKernel chartCellFermi)
    (w : Fin 2) (k : Fin 2 → Momentum) : ℂ :=
  (printedPreparedFibreFactor 2 / 2) * ∑' x : RGAnchoredPositionTuple 1,
    K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x.val *
      ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))

/-- On the outgoing support the black-white cell row can be tested by
a conserving physical packet integral. The zero-colour probe in the
integral uses the same packets and the zero Fermi sum. -/
theorem preparedParent_quadratic_lowForm_eq_torusPairing (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi) (w : Fin 2)
    (hjet : ∀ (m : Fin 2 → JetMultiIndex), m ≠ (fun _ => JetMultiIndex.zero) → ∀ x,
      K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x = 0)
    (hK : Summable fun x : RGAnchoredPositionTuple 1 => ‖K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x.val‖)
    (q : Probe j 2) (hc : q.color = jetQuadraticLabels w) :
    K.lowForm 0 (preparedParentCellProbe D q) =
      torusPairing (⟨fun _ => 0, q.packet⟩ : Probe j 2) (preparedParentQuadraticDensity K w) := by
  classical
  let φ (i : Fin 2) := preparedParentCellPacket D (q.packet i) (q.color i)
  let ψ (i : Fin 2) := (φ i).latticeValue
  let F (x : Fin 2 → Position) := ∏ i : Fin 1, ψ i.succ (x i.succ)
  let α := jetQuadraticWord w JetMultiIndex.zero
  let Q : Probe j 2 := ⟨fun _ => 0, q.packet⟩
  let H (x : RGAnchoredPositionTuple 1) (k : Fin 2 → Momentum) :=
    K.value 2 α x.val * ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))
  have hForm : K.lowForm 0 (preparedParentCellProbe D q) =
      K.lowForm 0 (jetLowSelectLabels q.color φ) := by
    dsimp only [φ]
    simp only [K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm, preparedParentCellProbe_select_value D q]
  rw [hForm, JetKernel.lowForm_selectLabels]
  have hv (m : Fin 2 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 2 → Position) :
      K.value 2 (fun i => (q.color i, m i)) x = 0 := by
    rw [hc]
    exact hjet m hm x
  rw [Finset.sum_eq_single (fun _ : Fin 2 => JetMultiIndex.zero)]
  · have hψ₀ : Summable (fun b => ‖ψ 0 b‖) := by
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
    have hα : (fun i : Fin 2 => (q.color i, JetMultiIndex.zero)) = α := by
      rw [hc]
      funext i
      fin_cases i <;> rfl
    have hSector : (∑' x : Fin 2 → Position,
        K.value 2 (fun i => (q.color i, (fun _ : Fin 2 => JetMultiIndex.zero) i)) x *
          ∏ i, ((φ i).jet ((fun _ : Fin 2 => JetMultiIndex.zero) i)).latticeValue (x i)) =
        K.sectorForm 1 α (ψ 0) F := by
      unfold JetKernel.sectorForm
      apply tsum_congr
      intro x
      rw [Fin.prod_univ_succ]
      simp only [hα, JetLowFunction.jet_zero_latticeValue, ψ, F, mul_assoc]
    rw [hSector, K.sectorForm_eq_relative 1 α hK (ψ 0) hψ₀ F _ hF]
    have hInner (x : RGAnchoredPositionTuple 1) (b : Position) :
        renormalizedLatticeCharacter (jetWordMomentum chartCellFermi α) b * ψ 0 b *
          F (fun i => x.val i + b) =
        ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b)) := by
      rw [quadraticWord_cellMomentum w, Fin.prod_univ_succ]
      have hzero : renormalizedLatticeCharacter 0 b = 1 := by
        simp [renormalizedLatticeCharacter, sourceMomentumDot]
      rw [hzero, one_mul, x.property, show (0, 0) + b = b from zero_add b]
      simp only [F, ψ, φ, quadraticCellPacket_value D hj]
    simp_rw [hInner, quadratic_cellAnchors_eq_torus hj q]
    have hcont (x : RGAnchoredPositionTuple 1) : Continuous (H x) := by
      apply Continuous.const_mul
      apply continuous_finsetProd
      intro i _
      unfold positionCharacter
      fun_prop
    have hbound (x : RGAnchoredPositionTuple 1) (k : Fin 2 → Momentum) :
        ‖H x k‖ ≤ ‖K.value 2 α x.val‖ := by simp [H, norm_positionCharacter_eq_one]
    have hts := (torusPairing_hasSum_of_norm_bound Q H hcont hK hbound).tsum_eq
    have hp (x : RGAnchoredPositionTuple 1) : torusPairing Q (H x) =
        K.value 2 α x.val *
          torusPairing Q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) :=
      torusPairing_const_mul Q _ _
    change _ = torusPairing Q (fun k => (printedPreparedFibreFactor 2 / 2) * ∑' x, H x k)
    rw [torusPairing_const_mul, ← hts]
    simp_rw [hp, div_eq_mul_inv, ← mul_assoc, tsum_mul_right]
    change printedPreparedFibreFactor 2 * (_ * (2 : ℂ)⁻¹) =
      (printedPreparedFibreFactor 2 * (2 : ℂ)⁻¹) * _
    ring
  · intro m _ hm
    simp [hv m hm]
  · simp

private theorem quadraticCell_phase (p : Momentum) (x : Position) :
    positionCharacter (-chartCellMomentum p) (chartCellDisplacement x) =
      Complex.exp (Complex.I * ((-momentumPairing p (rgIntegerDisplacement x) : ℝ) : ℂ)) := by
  unfold positionCharacter
  congr 1
  simp only [chartCellMomentum, chartCellDisplacement, rgIntegerDisplacement, momentumPairing,
    Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- The conserving quadratic density reads the diagonal cell symbol.
The coordinate change here is the same one used in the receiving
stencil, and fixes which white momentum enters its phase. -/
theorem preparedParentQuadraticDensity_conserving (K : JetKernel chartCellFermi)
    (w : Fin 2) (p : Momentum)
    (hjet : ∀ (m : Fin 2 → JetMultiIndex), m ≠ (fun _ => JetMultiIndex.zero) → ∀ x,
      K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x = 0) :
    preparedParentQuadraticDensity K w ![-chartCellMomentum p, chartCellMomentum p] =
      (printedPreparedFibreFactor 2 / 2) * K.symbol 1 (jetQuadraticLabels w) (fun _ => p) := by
  classical
  unfold preparedParentQuadraticDensity JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ : Fin 2 => JetMultiIndex.zero)]
  · simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    apply congrArg ((printedPreparedFibreFactor 2 / 2) * ·)
    apply tsum_congr
    intro x
    have hα : (fun i : Fin 2 => (jetQuadraticLabels w i, JetMultiIndex.zero)) =
        jetQuadraticWord w JetMultiIndex.zero := by funext i; fin_cases i <;> rfl
    rw [hα, Fin.sum_univ_two, Fin.prod_univ_two]
    have hb : jetLabelSign (jetQuadraticLabels w 0) = 1 := by fin_cases w <;> rfl
    have hw : jetLabelSign (jetQuadraticLabels w 1) = -1 := by fin_cases w <;> rfl
    simp only [hb, hw, Matrix.cons_val_zero, Matrix.cons_val_one, x.property,
      show chartCellDisplacement (0, 0) = (0, 0) by simp [chartCellDisplacement],
      rgIntegerDisplacement, momentumPairing, Int.cast_zero, mul_zero, add_zero, zero_add,
      positionCharacter, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    have h := quadraticCell_phase p (x.val 1)
    unfold positionCharacter at h
    simpa [rgIntegerDisplacement, momentumPairing, neg_add_rev, add_comm] using
      congrArg (K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x.val * ·) h
  · intro m _ hm
    simp only [hjet m hm, zero_mul, tsum_zero]
  · simp

private theorem diagonalQuadratic_fermi_sum (c : Fin 4) :
    ∃ m : Position, (∑ _ : Fin 2, fermiPoint c) = momentumShift m := by
  fin_cases c
  · exact ⟨(0, 0), by simp [fermiPoint, momentumShift]⟩
  · exact ⟨(1, 0), by simp [fermiPoint, momentumShift]⟩
  · exact ⟨(1, 1), by simp [fermiPoint, momentumShift]⟩
  · exact ⟨(0, 1), by simp [fermiPoint, momentumShift]⟩

/-- On any positive-shell packet with a single Majorana colour, the
two-leg conserving torus integral unwraps to the central lift on the
whole active set. -/
theorem preparedParent_diagonal_torusPairing_eq_conservingPairing {j : ℕ}
    (q : Probe (j + 1) 2) (c : Fin 4) (hc : q.color = fun _ => c)
    (F : (Fin 2 → Momentum) → ℂ) :
    torusPairing q F = conservingPairing q (F ∘ conservingMomenta) := by
  obtain ⟨m, hm⟩ := diagonalQuadratic_fermi_sum c
  unfold torusPairing conservingPairing
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  have h₁ : conservingMomenta p 1 = p 0 := rfl
  by_cases hp : p 0 ∈ allowedModes (j + 1)
  · obtain ⟨hx, hy⟩ := inner_allowedModes_abs_lt j hp
    have h₀ : conservingMomenta p 0 = -p 0 := by simp [conservingMomenta]
    have hb : conservingMomenta p 0 ∈ centralCell := by
      rw [h₀]
      rcases abs_lt.mp hx with ⟨hx₁, hx₂⟩
      rcases abs_lt.mp hy with ⟨hy₁, hy₂⟩
      change _ ∈ Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi
      simp only [Set.mem_prod, Set.mem_Ioc, Prod.fst_neg, Prod.snd_neg]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [Real.pi_pos]
    have hm' : (∑ i, fermiPoint (q.color i)) = momentumShift m := by rw [hc]; exact hm
    rw [torusConservingMomenta_eq_of_mem hm' hb]
    rfl
  · have hz : (q.packet 1).density (p 0) = 0 := by
      by_contra h
      exact hp ((q.packet 1).supported h)
    have hk : torusConservingMomenta q.color p 1 = p 0 := rfl
    simp [conservingWeight, Fin.prod_univ_two, hk, h₁, hz]

/-- The diagonal quadratic low form defines a physical conserving germ
with the same normalization as its global packet formula. -/
theorem preparedParent_quadratic_hasConservingGerm (D : InfraredShellData) (j : ℕ)
    (K : JetKernel chartCellFermi) (w : Fin 2)
    (hjet : ∀ (m : Fin 2 → JetMultiIndex), m ≠ (fun _ => JetMultiIndex.zero) → ∀ x,
      K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x = 0)
    (hK : Summable fun x : RGAnchoredPositionTuple 1 => ‖K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x.val‖) :
    HasConservingGerm (fun q : Probe (j + 1) 2 => K.lowForm 0 (preparedParentCellProbe D q))
      (jetQuadraticLabels w) (preparedParentQuadraticDensity K w ∘ conservingMomenta) := by
  have hc : Continuous (preparedParentQuadraticDensity K w) := by
    unfold preparedParentQuadraticDensity
    apply Continuous.const_mul
    apply continuous_tsum (u := fun x : RGAnchoredPositionTuple 1 =>
      ‖K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x.val‖)
    · intro x
      apply Continuous.const_mul
      apply continuous_finsetProd
      intro i _
      unfold positionCharacter
      fun_prop
    · exact hK
    · intro x k
      simp [norm_positionCharacter_eq_one]
  refine ⟨1, zero_lt_one, (hc.comp continuous_conservingTuple).continuousOn, fun q hq _ => ?_⟩
  change K.lowForm 0 (preparedParentCellProbe D q) = _
  rw [preparedParent_quadratic_lowForm_eq_torusPairing D (by omega) K w hjet hK q hq]
  exact preparedParent_diagonal_torusPairing_eq_conservingPairing ⟨fun _ => 0, q.packet⟩ 0 rfl _

end TiltedIsing.Impl.Reference.GMT17Printed
