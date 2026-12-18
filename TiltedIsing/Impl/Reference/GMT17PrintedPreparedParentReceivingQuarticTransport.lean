-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuartic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticJetGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
import TiltedIsing.Impl.RG.JetKernelTreeJointMoments
import Mathlib.Tactic

/-! # Signed transport of the quartic receiving subtraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG MeasureTheory Filter
open scoped ENNReal Topology

private theorem receiving_quartic_hasSum_readout
    {I : Type*} {p : Fin 2 → Momentum} (K : I → JetKernel p) {κ b s : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ b s) < ⊤) :
    HasSum (fun i => ((K i).localReadout s).quartic) (((JetKernel.tsum K).localReadout s).quartic) := by
  have hpin : Summable (fun ix : I × RGAnchoredPositionTuple 3 =>
      ‖(K ix.1).value 4 jetQuarticWord ix.2.val‖) := by
    apply (jetKernelTree_joint_weighted_summable K κ b s hb hs hK 2 jetQuarticWord).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro v
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  have hj : Summable (Function.uncurry fun i (x : RGAnchoredPositionTuple 3) =>
      (K i).value 4 jetQuarticWord x.val) := hpin.of_norm
  change HasSum (fun i => (K i).symbol 3 id 0) ((JetKernel.tsum K).symbol 3 id 0)
  simp_rw [JetKernel.symbol_at_zero]
  change HasSum (fun i => ∑' x : RGAnchoredPositionTuple 3, (K i).value 4 jetQuarticWord x.val)
    (∑' x : RGAnchoredPositionTuple 3, ∑' i, (K i).value 4 jetQuarticWord x.val)
  exact hj.tsum_comm ▸ hj.prod.hasSum

private theorem receiving_quartic_lowForm (D : InfraredShellData) {l : ℕ} (hl : 1 ≤ l)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (K : JetKernel chartCellFermi)
    (hK : K.FiniteAt κ b (infraredScale D l)) (q : Probe l 4) :
    let φ := preparedParentCellProbe D q
    (printedPreparedReceivingRepresentative D l K).lowForm 2 φ =
      K.lowForm 2 φ + (-(2 * (K.localReadout (infraredScale D l)).quartic)) *
        (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
          localQuartic l 1 1 (preparedParentChargeProbe q γ)) := by
  intro φ
  let κ' := κ / Real.sqrt 2
  have hκ' : 0 < κ' := by dsimp [κ']; positivity
  have hrate : Real.sqrt 2 * κ' = κ := by dsimp [κ']; field_simp
  have h := preparedParentInheritedQuartic_lowForm_of_finiteAt_rate κ' hκ' D l hl b hb
    K (hrate ▸ hK) le_rfl φ (preparedParentCellProbe_summableFirst D hl q)
  have hcorr := receivingQuadratic_value_eq_zero_of_ne_two D l K 4 (by decide)
  have hform : (printedPreparedReceivingRepresentative D l K).lowForm 2 φ =
      (((chartTwoStartUnitCandidate D).rem l K).add
        (preparedParentInheritedQuarticMark D l K)).lowForm 2 φ := by
    simp only [printedPreparedReceivingRepresentative, JetKernel.lowForm, JetKernel.add,
      show 2 + 2 = 4 by decide, hcorr, add_zero]
  rw [hform, h, preparedParentQuarticKernel_smul_unit, JetKernel.lowForm_smul,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm,
    printedPrepared_localQuartic_lowForm_eq D hl hl le_rfl]

private theorem receiving_quartic_zeroMode_of_packets (D : InfraredShellData) {l : ℕ} (hl : 1 ≤ l)
    (K : JetKernel chartCellFermi) {κ b t : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (F : (Fin 4 → Fin 4) → (Fin 4 → Momentum) → ℂ)
    (hF : ∀ γ, Continuous (F γ)) (hF₀ : preparedParentChargeDensity id F 0 = F id 0 / 4)
    (c : ℂ)
    (hform : ∀ q : Probe l 4, K.lowForm 2 (preparedParentCellProbe D q) =
      c * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (F γ))) :
    2 * (K.localReadout t).quartic = c * F id 0 := by
  obtain ⟨G, hG, hG₀⟩ := preparedParent_quarticJet_hasConservingGerm D hl K
    (fun m => hK.pinned_summable hκ hb ht 2 (fun i => (i, m i)))
  have hNative := preparedParent_charge_hasConservingGerm (j := l) (n := 3) id F hF
  have hg : HasConservingGerm (fun q : Probe l 4 => K.lowForm 2 (preparedParentCellProbe D q))
      id (fun p => (c * printedPreparedFibreFactor 4) * preparedParentChargeDensity id F (conservingMomenta p)) := by
    obtain ⟨δ, hδ, hcont, hpair⟩ := hNative
    refine ⟨δ, hδ, hcont.const_mul _, fun q hq hqs => ?_⟩
    change K.lowForm 2 (preparedParentCellProbe D q) = _
    have h := hpair q hq hqs
    dsimp only at h
    rw [hform q, h]
    unfold conservingPairing
    simp_rw [Function.comp_apply, mul_assoc, MeasureTheory.integral_const_mul]
    ring
  have h₀ := Filter.EventuallyEq.eq_of_nhds (hG.eventuallyEq hg)
  simp only [Function.comp_apply, conservingMomenta_zero, hG₀ t, hF₀,
    printedPreparedFibreFactor_four] at h₀
  linear_combination 96 * h₀

/-- A normally summable raw chart fibre that matches the printed four-leg
placement tests also matches after receiving preparation. The quartic
collapse is taken on the same signed family, in its outgoing field units. -/
theorem printedPreparedReceiving_quartic_hasSum_of_raw (D : InfraredShellData)
    (a z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    {I : Type*} (K : I → JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hK : (∑' i, (K i).normAt κ b (infraredScale D (j + 1))) < ⊤)
    (hraw : ∀ q : Probe (j + 1) 4,
      HasSum (fun i => (K i).lowForm 2 (preparedParentCellProbe D q))
        (rescaleEven z 1 * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
          torusPairing (preparedParentChargeProbe q γ) (printedPreparedTreeQuarticSymbol a j s τ γ))))
    (q : Probe (j + 1) 4) :
    HasSum (fun i => (printedPreparedReceivingRepresentative D (j + 1) (K i)).lowForm 2
      (preparedParentCellProbe D q))
      (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 1 γ)) := by
  let l := j + 1
  let t := infraredScale D l
  let U := JetKernel.tsum K
  let F := printedPreparedTreeQuarticSymbol a j s τ
  have hl : 1 ≤ l := by omega
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hU : U.FiniteAt κ b t := (JetKernel.tsum_normAt_le K κ b t).trans_lt hK
  have hform (q : Probe l 4) : U.lowForm 2 (preparedParentCellProbe D q) =
      rescaleEven z 1 * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (F γ)) :=
    (JetKernel.lowForm_tsum_of_norms K hκ.le hb' ht hK 2 _
      (preparedParentCellProbe_summableFirst D hl q)).trans (hraw q).tsum_eq
  obtain ⟨hF, hF₀⟩ := printedPreparedTreeQuarticSymbol_germData a j s τ hZ hD
  have hzero := receiving_quartic_zeroMode_of_packets D hl U hκ.le hb' ht hU F hF hF₀
    (rescaleEven z 1) hform
  let J := printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
    localQuartic l 1 1 (preparedParentChargeProbe q γ)
  have hread := receiving_quartic_hasSum_readout K hκ.le hb' ht hK
  have hsub := ((hread.mul_left (-2 : ℂ)).mul_right J)
  have hsum := (hraw q).add hsub
  have h :
      HasSum (fun i => (printedPreparedReceivingRepresentative D l (K i)).lowForm 2
        (preparedParentCellProbe D q))
        (rescaleEven z 1 * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
          torusPairing (preparedParentChargeProbe q γ) (F γ)) + (-2 * (U.localReadout t).quartic) * J) :=
    hsum.congr_fun fun i => by
      rw [receiving_quartic_lowForm D hl hκ hb (K i) ((ENNReal.le_tsum i).trans_lt hK) q]
      ring
  have hp (γ : Fin 4 → Fin 4) :
      (∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 1 γ)) =
        rescaleEven z 1 * (torusPairing (preparedParentChargeProbe q γ) (F γ) -
          F id 0 * localQuartic l 1 1 (preparedParentChargeProbe q γ)) :=
    (printedPreparedTree_quarticPlacement_hasSum D a z j s τ hZ hD
      (preparedParentChargeProbe q γ)).tsum_eq
  have htarget : (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
      ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 1 γ)) =
      rescaleEven z 1 * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (F γ)) + (-2 * (U.localReadout t).quartic) * J := by
    simp_rw [hp, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, neg_mul, hzero]
    unfold J
    ring
  exact htarget.symm ▸ h

end TiltedIsing.Impl.Reference.GMT17Printed
