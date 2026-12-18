-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketSupport
import TiltedIsing.Impl.Reference.GMT17PrintedTopTestSum
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import Mathlib.Tactic

/-! # Conserving germs of quartic rows without derivative labels -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory

/-- The Fourier density of the ordered cell row in physical momenta,
with the two-start density factor and the chart packet factorial. -/
@[expose] noncomputable def preparedParentQuarticDensity (K : JetKernel chartCellFermi)
    (k : Fin 4 → Momentum) : ℂ :=
  (printedPreparedFibreFactor 4 / 2) *
    ∑' x : RGAnchoredPositionTuple 3,
      K.value 4 jetQuarticWord x.val * ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))

private theorem quarticWord_cellMomentum : jetWordMomentum chartCellFermi jetQuarticWord = 0 := by
  rw [jetWordMomentum, Fin.sum_univ_four]
  change ((0 : Momentum) + -0 + (Real.pi, Real.pi) + -(Real.pi, Real.pi)) = 0
  simp

private theorem quarticCellPacket_value (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (q : Probe j 4) (i : Fin 4) (x : Position) :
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

private theorem preparedParentCellProbe_select_value (D : InfraredShellData) {j n : ℕ}
    (q : Probe j n) (i : Fin n) (a : JetLeg) (x : Position) :
    (preparedParentCellProbe D q).jetValue i a x =
      (jetLowSelectLabels q.color (fun i => preparedParentCellPacket D (q.packet i) (q.color i))).jetValue i a x := by
  rcases a with ⟨α, m⟩
  rw [jetLowSelectLabels_jetValue]
  unfold JetLowFamily.jetValue
  by_cases h : α = q.color i
  · subst α
    simp only [preparedParentCellProbe, ite_true]
    rfl
  · have h' : q.color i ≠ α := Ne.symm h
    simp only [preparedParentCellProbe, h, h', ite_false]
    rw [JetLowFunction.jet_value_eq_integral_phase]
    simp [preparedParentCellPacket, JetLowFunction.ofSmoothDensity, preparedParentCellDensity]

private theorem quartic_cellAnchors_eq_torus {j : ℕ} (hj : 1 ≤ j)
    (q : Probe j 4) (hc : q.color = id) (x : RGAnchoredPositionTuple 3) :
    (∑' b : Position, ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b))) =
      torusPairing q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) / 2 := by
  let y (i : Fin 4) := chartCellDisplacement (x.val i)
  have h := (preparedParent_torusPairing_hasSum_anchors q y).tsum_eq
  have hphase (t : Position) : positionCharacter (∑ i, fermiPoint (q.color i)) t = 1 := by
    rw [hc, show (∑ i : Fin 4, fermiPoint (id i)) = momentumShift (1, 1) from sum_fermiPoint_quartic]
    exact positionCharacter_reciprocal (1, 1) t
  simp only [hphase, one_mul] at h
  have he := printedPrepared_packet_anchors_eq_two_even_of_le_four (n := 3) hj (by decide) q y
  dsimp only at he
  rw [← h, he]
  have hDisp (u v : Position) : chartCellDisplacement (u + v) =
      chartCellDisplacement u + chartCellDisplacement v := by
    apply Prod.ext <;> simp [chartCellDisplacement] <;> ring
  simp only [hDisp, y]
  ring

/-- On the outgoing support, the ordered cell row pairs with the physical
conserving density. The anchor Fourier sum gives the factor one half. -/
theorem preparedParent_quartic_lowForm_eq_torusPairing (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi)
    (hjet : ∀ (m : Fin 4 → JetMultiIndex), m ≠ (fun _ => JetMultiIndex.zero) → ∀ x,
      K.value 4 (fun i => (i, m i)) x = 0)
    (hK : Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 jetQuarticWord x.val‖)
    (q : Probe j 4) (hc : q.color = id) :
    K.lowForm 2 (preparedParentCellProbe D q) = torusPairing q (preparedParentQuarticDensity K) := by
  classical
  let φ (i : Fin 4) := preparedParentCellPacket D (q.packet i) (q.color i)
  let ψ (i : Fin 4) := (φ i).latticeValue
  let F (x : Fin 4 → Position) := ∏ i : Fin 3, ψ i.succ (x i.succ)
  let H (x : RGAnchoredPositionTuple 3) (k : Fin 4 → Momentum) :=
    K.value 4 jetQuarticWord x.val * ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))
  have hForm : K.lowForm 2 (preparedParentCellProbe D q) =
      K.lowForm 2 (jetLowSelectLabels q.color φ) := by
    dsimp only [φ]
    simp only [K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm, preparedParentCellProbe_select_value D q]
  rw [hForm, JetKernel.lowForm_selectLabels]
  have hv (m : Fin 4 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 4 → Position) :
      K.value 4 (fun i => (q.color i, m i)) x = 0 := by
    rw [hc]
    exact hjet m hm x
  rw [Finset.sum_eq_single (fun _ : Fin 4 => JetMultiIndex.zero)]
  · have hψ₀ : Summable (fun b => ‖ψ 0 b‖) := by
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
    have hc' (i : Fin 4) : q.color i = i := congrFun hc i
    have hSector : (∑' x : Fin 4 → Position,
        K.value 4 (fun i => (q.color i, (fun _ : Fin 4 => JetMultiIndex.zero) i)) x *
          ∏ i, ((φ i).jet ((fun _ : Fin 4 => JetMultiIndex.zero) i)).latticeValue (x i)) =
        K.sectorForm 3 jetQuarticWord (ψ 0) F := by
      unfold JetKernel.sectorForm
      apply tsum_congr
      intro x
      rw [Fin.prod_univ_succ]
      simp only [hc', JetLowFunction.jet_zero_latticeValue, ψ, F, mul_assoc]
      rfl
    rw [hSector, K.sectorForm_eq_relative 3 jetQuarticWord hK (ψ 0) hψ₀ F _ hF]
    have hInner (x : RGAnchoredPositionTuple 3) (b : Position) :
        renormalizedLatticeCharacter (jetWordMomentum chartCellFermi jetQuarticWord) b * ψ 0 b *
          F (fun i => x.val i + b) =
        ∏ i, packetAt (q.packet i) (chartCellDisplacement (x.val i + b)) := by
      rw [quarticWord_cellMomentum, Fin.prod_univ_succ]
      have hzero : renormalizedLatticeCharacter 0 b = 1 := by
        simp [renormalizedLatticeCharacter, sourceMomentumDot]
      rw [hzero, one_mul, x.property, show (0, 0) + b = b from zero_add b]
      simp only [F, ψ, φ, quarticCellPacket_value D hj]
    simp_rw [hInner, quartic_cellAnchors_eq_torus hj q hc]
    have hcont (x : RGAnchoredPositionTuple 3) : Continuous (H x) := by
      apply Continuous.const_mul
      apply continuous_finsetProd
      intro i _
      unfold positionCharacter
      fun_prop
    have hbound (x : RGAnchoredPositionTuple 3) (k : Fin 4 → Momentum) :
        ‖H x k‖ ≤ ‖K.value 4 jetQuarticWord x.val‖ := by
      simp [H, norm_prod, norm_positionCharacter_eq_one]
    have hts := (torusPairing_hasSum_of_norm_bound q H hcont hK hbound).tsum_eq
    have hp (x : RGAnchoredPositionTuple 3) : torusPairing q (H x) =
        K.value 4 jetQuarticWord x.val *
          torusPairing q (fun k => ∏ i, positionCharacter (-k i) (chartCellDisplacement (x.val i))) :=
      torusPairing_const_mul q _ _
    change _ = torusPairing q (fun k => (printedPreparedFibreFactor 4 / 2) * ∑' x, H x k)
    rw [torusPairing_const_mul, ← hts]
    simp_rw [hp, div_eq_mul_inv, ← mul_assoc, tsum_mul_right]
    change printedPreparedFibreFactor 4 * (_ * (2 : ℂ)⁻¹) =
      (printedPreparedFibreFactor 4 * (2 : ℂ)⁻¹) * _
    ring
  · intro m _ hm
    simp [hv m hm]
  · simp

/-- The germ of the four-leg chart packet pairing in the physical
conserving coordinates. At zero momentum it reads the ordered quartic. -/
theorem preparedParent_quartic_hasConservingGerm (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (K : JetKernel chartCellFermi)
    (hjet : ∀ (m : Fin 4 → JetMultiIndex), m ≠ (fun _ => JetMultiIndex.zero) → ∀ x,
      K.value 4 (fun i => (i, m i)) x = 0)
    (hK : Summable fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 jetQuarticWord x.val‖) :
    HasConservingGerm (fun q : Probe j 4 => K.lowForm 2 (preparedParentCellProbe D q))
      id (preparedParentQuarticDensity K ∘ conservingMomenta) := by
  apply hasConservingGerm_torusPairing_of_color (n := 3) sum_fermiPoint_quartic
  · unfold preparedParentQuarticDensity
    apply Continuous.const_mul
    apply continuous_tsum (u := fun x : RGAnchoredPositionTuple 3 => ‖K.value 4 jetQuarticWord x.val‖)
    · intro x
      apply Continuous.const_mul
      apply continuous_finsetProd
      intro i _
      unfold positionCharacter
      fun_prop
    · exact hK
    · intro x k
      simp [norm_prod, norm_positionCharacter_eq_one]
  · exact preparedParent_quartic_lowForm_eq_torusPairing D hj K hjet hK

/-- At zero momentum the physical germ and cell readout differ by
the chart factorial and the anchor density factor. -/
theorem preparedParentQuarticDensity_zero (K : JetKernel chartCellFermi) (s : ℝ) :
    preparedParentQuarticDensity K 0 =
      (printedPreparedFibreFactor 4 / 2) * (K.localReadout s).quartic := by
  change _ = _ * K.symbol 3 id 0
  rw [JetKernel.symbol_at_zero]
  simp only [preparedParentQuarticDensity, Pi.zero_apply, neg_zero, positionCharacter,
    Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, Complex.ofReal_zero, Complex.exp_zero,
    Finset.prod_const_one, mul_one]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
