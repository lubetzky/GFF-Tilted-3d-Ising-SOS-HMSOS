-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadraticPairing
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalRoot
import TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
import Mathlib.Tactic

/-! # Signed transport of the two-leg receiving subtraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem quadratic_stencil_add (D : InfraredShellData) (l : ℕ)
    (c c' : Fin 2 → ℂ) (v v' : Fin 2 → Fin 2 → ℂ) :
    preparedParentPrintedQuadraticStencil D l (c + c') (v + v') =
      (preparedParentPrintedQuadraticStencil D l c v).add
        (preparedParentPrintedQuadraticStencil D l c' v') := by
  unfold preparedParentPrintedQuadraticStencil
  rw [← preparedParentQuadraticRow_add]
  congr 1
  funext w x
  simp only [Pi.add_apply, preparedParentPrintedSineRow]
  ring

private noncomputable def receivingStencilTest (D : InfraredShellData) (l : ℕ)
    (φ : JetLowFamily (chartCellSamplingRadius D l) 2) (x : JetFlowLocalVector) : ℂ :=
  (preparedParentPrintedQuadraticStencil D l
    (fun w => (infraredScale D l : ℂ) * x.1 w) x.2.1).lowForm 0 φ

private theorem receivingStencilTest_add (D : InfraredShellData) (l : ℕ)
    (φ : JetLowFamily (chartCellSamplingRadius D l) 2) (hφ : φ.SummableFirst)
    (x y : JetFlowLocalVector) :
    receivingStencilTest D l φ (x + y) =
      receivingStencilTest D l φ x + receivingStencilTest D l φ y := by
  let t := infraredScale D l
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  obtain ⟨cap, hcap, hFin⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  let c (z : JetFlowLocalVector) (w : Fin 2) := (t : ℂ) * z.1 w
  let v (z : JetFlowLocalVector) := z.2.1
  have h (z : JetFlowLocalVector) :
      (preparedParentPrintedQuadraticStencil D l (c z) (v z)).FiniteAt cap 1 t :=
    hFin D l cap 1 hcap.le le_rfl _ _
  have hc : c (x + y) = c x + c y := by
    funext w
    exact mul_add _ _ _
  change (preparedParentPrintedQuadraticStencil D l (c (x + y)) (v x + v y)).lowForm 0 φ =
    (preparedParentPrintedQuadraticStencil D l (c x) (v x)).lowForm 0 φ +
      (preparedParentPrintedQuadraticStencil D l (c y) (v y)).lowForm 0 φ
  rw [hc, quadratic_stencil_add, (h x).lowForm_add (h y) hcap.le zero_lt_one ht 0 φ hφ]

private theorem receivingStencilTest_smul (D : InfraredShellData) (l : ℕ)
    (φ : JetLowFamily (chartCellSamplingRadius D l) 2) (m : ℂ) (x : JetFlowLocalVector) :
    receivingStencilTest D l φ (m • x) = m * receivingStencilTest D l φ x := by
  let c (w : Fin 2) := (infraredScale D l : ℂ) * x.1 w
  let v := x.2.1
  have hc : (fun w => (infraredScale D l : ℂ) * (m • x).1 w) = fun w => m * c w := by
    funext w
    change (infraredScale D l : ℂ) * (m * x.1 w) = m * ((infraredScale D l : ℂ) * x.1 w)
    ring
  change (preparedParentPrintedQuadraticStencil D l (fun w => (infraredScale D l : ℂ) * (m • x).1 w)
    (fun w e => m * v w e)).lowForm 0 φ = m *
      (preparedParentPrintedQuadraticStencil D l c v).lowForm 0 φ
  rw [hc, quadratic_stencil_smul, JetKernel.lowForm_smul]

private noncomputable def receivingStencilContinuousTest (D : InfraredShellData) (l : ℕ)
    (φ : JetLowFamily (chartCellSamplingRadius D l) 2) (hφ : φ.SummableFirst) :
    JetFlowLocalVector →L[ℂ] ℂ := by
  let F : JetFlowLocalVector →ₗ[ℂ] ℂ :=
    { toFun := receivingStencilTest D l φ
      map_add' := receivingStencilTest_add D l φ hφ
      map_smul' := receivingStencilTest_smul D l φ }
  exact ⟨F, F.continuous_of_finiteDimensional⟩

private theorem receiving_stencil_hasSum {I : Type*} (D : InfraredShellData) {l : ℕ}
    (K : I → JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hK : (∑' i, (K i).normAt κ b (infraredScale D l)) < ⊤)
    (φ : JetLowFamily (chartCellSamplingRadius D l) 2) (hφ : φ.SummableFirst) :
    let t := infraredScale D l
    let J (v : JetLocalCoefficients) :=
      preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * v.nu w) v.slope
    HasSum (fun i => (J ((K i).localReadout t)).lowForm 0 φ)
      ((J ((JetKernel.tsum K).localReadout t)).lowForm 0 φ) := by
  intro t J
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨κ, b, t, zero_lt_one.trans_le hb, ht⟩
  have hread := readout_tsum_of_normal_mass K Q hκ hb hK
  have H := (receivingStencilContinuousTest D l φ hφ).hasSum hread
  change HasSum (fun i => receivingStencilTest D l φ (jetFlowLocalEncode ((K i).localReadout t)))
    (receivingStencilTest D l φ (jetFlowLocalEncode ((JetKernel.tsum K).localReadout t))) at H
  simpa only [receivingStencilTest, jetFlowLocalEncode, J] using H

private theorem joinedPretrim_mono (V : JetKernel chartCellFermi)
    {κ κ' b t : ℝ} (ht : 0 ≤ t) (hκ : κ ≤ κ') :
    (wickJoinedReweight V κ t).pretrimNorm κ b t ≤
      (wickJoinedReweight V κ' t).pretrimNorm κ' b t := by
  unfold JetKernel.pretrimNorm
  gcongr with n
  rw [JetKernel.pretrimDegreeNorm_eq_at_zero, JetKernel.pretrimDegreeNorm_eq_at_zero]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  apply ENNReal.tsum_le_tsum
  intro x
  apply ENNReal.ofReal_le_ofReal
  have hfold (k : ℝ) : ‖(wickJoinedReweight V k t).value (n + 2) a x.val‖ *
      ((t / 2) ^ jetWordOrder a * jetPositionWeight k t x.val) =
      ((t / 2) ^ jetWordOrder a) *
        (‖V.value (n + 2) a x.val‖ * Real.exp (k * wickSpatialLength (wickSpatialSites t x.val))) := by
    rw [mul_left_comm, wickJoinedReweight_norm_mul]
  rw [hfold, hfold]
  have hlen := (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength (wickSpatialSites t x.val))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hlen))
      (norm_nonneg _)) (pow_nonneg (by positivity) _)

/-- A normally summable raw chart fibre that matches the printed
quadratic packets retains that identity after receiving preparation.
The joined pretrim mass supplies the subtraction on each address. -/
theorem printedPreparedReceiving_quadratic_hasSum_of_raw (D : InfraredShellData)
    (a z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    {I : Type*} (K : I → JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hpre : (∑' i, (wickJoinedReweight (K i) κ (infraredScale D j)).pretrimNorm κ b
      (infraredScale D j)) < ⊤)
    (hK : (∑' i, (K i).normAt κ b (infraredScale D (j + 1))) < ⊤)
    (hraw : ∀ q : Probe (j + 1) 2,
      HasSum (fun i => (K i).lowForm 0 (preparedParentCellProbe D q))
        (rescaleEven z 0 * (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          torusPairing (preparedParentChargeProbe q γ) (printedPreparedTreeQuadraticSymbol a j s τ γ))))
    (q : Probe (j + 1) 2) (hq : InfraredBalancedLabels q.color) :
    HasSum (fun i => (printedPreparedReceivingRepresentative D (j + 1) (K i)).lowForm 0
      (preparedParentCellProbe D q))
      (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 0 γ)) := by
  let t := infraredScale D (j + 1)
  let u := infraredScale D j
  let U := JetKernel.tsum K
  let J (V : JetKernel chartCellFermi) :=
    preparedParentPrintedQuadraticStencil D (j + 1)
      (fun w => (t : ℂ) * (V.localReadout t).nu w) (V.localReadout t).slope
  have hu : 0 < u := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hU : U.FiniteAt κ b t := (JetKernel.tsum_normAt_le K κ b t).trans_lt hK
  have hform (q : Probe (j + 1) 2) : U.lowForm 0 (preparedParentCellProbe D q) =
      rescaleEven z 0 * (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (printedPreparedTreeQuadraticSymbol a j s τ γ)) :=
    (JetKernel.lowForm_tsum_of_norms K hκ.le hb' ht hK 0 _
      (preparedParentCellProbe_summableFirst D (by omega) q)).trans (hraw q).tsum_eq
  have hpair := printedPreparedTree_quadraticStencil_pairing_of_raw D a z j s τ hZ hD U hκ.le hb' hU hform q hq
  change (J U).lowForm 0 (preparedParentCellProbe D q) = _ at hpair
  have hStencil := receiving_stencil_hasSum D K hκ hb hK (preparedParentCellProbe D q)
    (preparedParentCellProbe_summableFirst D (by omega) q)
  change HasSum (fun i => (J (K i)).lowForm 0 (preparedParentCellProbe D q))
    ((J U).lowForm 0 (preparedParentCellProbe D q)) at hStencil
  rw [hpair, hform q] at hStencil
  have H := (hraw q).sub hStencil
  rw [sub_sub_cancel] at H
  obtain ⟨cap, hcap, hR⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  let k := min κ cap
  obtain ⟨_, _, hR⟩ := hR k (lt_min hκ hcap) (min_le_right _ _)
  refine H.congr_fun fun i => ?_
  have hi : (wickJoinedReweight (K i) k u).pretrimNorm k b u < ⊤ :=
    (joinedPretrim_mono (K i) hu.le (min_le_left _ _)).trans_lt
      ((ENNReal.le_tsum i).trans_lt hpre)
  exact (hR b hb j (K i) hi).2.2 _ (preparedParentCellProbe_summableFirst D (by omega) q)

end TiltedIsing.Impl.Reference.GMT17Printed
