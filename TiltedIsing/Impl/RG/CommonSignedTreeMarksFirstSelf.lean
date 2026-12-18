-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelfSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainGram
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed

import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import Mathlib.Tactic

/-! # Covariance entry marks on the actual sine shell-zero endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

private theorem firstSelfInput_joinedMass_le (D : KernelChart) (hD : D.loc = .sine)
    (V : JetKernel D.p) (H : Hist 0) (hz : KernelChart.z H = 0) (κ b : ℝ) :
    let s := infraredScale D.shell 0
    let R := D.rootInput H (D.initialRoots V)
    (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤
      ∑' i, wickJoinedNormAt ((D.initialRoots V).term i) κ b s := by
  intro s R
  let Q := D.initialRoots V
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    rw [D.kin_sub_sine_value hD]
    simp [JetKernel.zero]
  have hnormalize : JetKernel.normalize (p := D.p) 1 = id := by
    funext K
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hR : R = Q.insert (JetKernel.zero D.p) := by
    change (Q.insert ((D.kin 0 (KernelChart.z H)).smul (-1))).map
      (JetKernel.normalize (1 + KernelChart.z H)) = _
    rw [hz, add_zero, hkin, hnormalize]
    rfl
  rw [hR]
  change (∑' i : Unit ⊕ Q.Ix, wickJoinedNormAt
    (Sum.elim (fun _ => JetKernel.zero D.p) Q.term i) κ b s) ≤ _
  have he : (fun i : Unit ⊕ Q.Ix => wickJoinedNormAt
      (Sum.elim (fun _ => JetKernel.zero D.p) Q.term i) κ b s) =
      Sum.elim (fun _ => 0) (fun i => wickJoinedNormAt (Q.term i) κ b s) := by
    funext i
    cases i <;> simp [wickJoinedNormAt, JetKernel.zero]
  rw [he, ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' _ : Unit, (0 : ENNReal)) + (∑' i, wickJoinedNormAt (Q.term i) κ b s) ≤
    ∑' i, wickJoinedNormAt (Q.term i) κ b s
  rw [tsum_zero, zero_add]

/-- The actual prepared sine endpoint has joined incoming activity
bounded by the endpoint budget with spatial reserve. -/
theorem KernelChart.sineFirst_preparedJoinedMass_of_endpoint
    (D : KernelChart) (hD : D.loc = .sine) (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ M : ℝ, 0 < M ∧
      ∀ ε : ConditionalRGDegreeParameter, b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
      conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
      ∀ (H : Hist 0), KernelChart.z H = 0 →
      let s := infraredScale D.shell 0
      let V : JetKernel D.p := hp ▸ W.toJetKernel
      let R := D.rootInput H (D.initialRoots V)
      (∑' i, wickJoinedNormAt (R.term i) κ.val b s) ≤ ENNReal.ofReal (M * δ) := by
  let θ : {x : ℝ // 0 < x} :=
    ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
  obtain ⟨M, hM, hseed⟩ := D.sineInitialRoots_joinedMass_of_endpoint hD θ b hb
  refine ⟨M, hM, ?_⟩
  intro ε hbε W hp δ hδ θ' hW H hz s V R
  have hκθ : κ.val ≤ θ.val := le_mul_of_one_le_left κ.property.le (by norm_num)
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hmono (K : JetKernel D.p) : wickJoinedNormAt K κ.val b s ≤ wickJoinedNormAt K θ.val b s := by
    unfold wickJoinedNormAt
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    apply ENNReal.tsum_le_tsum
    intro x
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hx : 0 ≤ wickSpatialLength (wickSpatialSites s x.val) :=
      (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκθ hx)) (pow_nonneg hs _)
  exact
    (firstSelfInput_joinedMass_le D hD V H hz κ.val b).trans
      ((ENNReal.tsum_le_tsum (fun i => hmono ((D.initialRoots V).term i))).trans
        (hseed ε hbε W hp δ hδ hW))

/-- The unary covariances at shell zero charge the original endpoint
activity. Both controls use the ordinary plain line and squared Gram
bounds. The fixed sine trim is applied directly to each signed term. -/
theorem KernelChart.sineFirstSelf_seed_of_endpoint
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∀ (b c₁ cΓ : ℝ), 1 ≤ b →
      1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, b ≤ ε.val⁻¹ →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
          (δ : ℝ), 0 ≤ δ →
        let θ : {x : ℝ // 0 < x} :=
          ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
        conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
        ∀ (H : Hist 0), KernelChart.z H = 0 →
        @JetSamplingKernel.Valid D.sampler D.shell 1 →
        ∀ (dg : JetKernelOneStepPairingData D.p) (η : ℝ), 0 < η →
        let s := infraredScale D.shell 0
        let t := infraredScale D.shell 1
        JetKernelTreeShellControl (D.pair H) θ.val s c₁ cΓ →
        JetKernelTreeShellControl dg θ.val s (η * c₁) (η * cΓ) →
        let V : JetKernel D.p := hp ▸ W.toJetKernel
        let R := D.rootInput H (D.initialRoots V)
        let K := wickFreshSelfRoot (D.pair H) dg s 1 R.term
        (∑' i, (K i).normAt κ.val b t) ≤ ENNReal.ofReal (C * η * δ) ∧
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤
          ENNReal.ofReal (C * η * δ) ∧
        (∑' i, wickJoinedNormAt (D.rem 1 (K i)) κ.val b t) ≤ ENNReal.ofReal (C * η * δ) := by
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_sineRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκcap b c₁ cΓ hb hreserve => ?_⟩
  obtain ⟨M, hM, hseed⟩ := D.sineFirst_preparedJoinedMass_of_endpoint hD κ b hb
  obtain ⟨L, hL, htrim⟩ := htrim κ.val κ.property hκcap
  have hCs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let A := 250 * (4 * jetKernelOneStepSelfConstant) * M
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨max 1 L * A, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hA, ?_⟩
  intro ε hbε W hp δ hδ θ' hW H hz hvalid dg η hη s t S T V R K
  letI samplingKernel : JetSamplingKernel := D.sampler
  have hline : κ.val * Real.sqrt (Real.sqrt 2) ≤ θ'.val := by
    change κ.val * Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 * κ.val
    rw [mul_comm κ.val]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num : Real.sqrt 2 ≤ 2))
      κ.property.le
  have hrate : 0 ≤ κ.val * Real.sqrt (Real.sqrt 2) := mul_nonneg κ.property.le (Real.sqrt_nonneg _)
  obtain ⟨S'⟩ := referencePlanar_shellControl_mono S hrate hline
  obtain ⟨T'⟩ := referencePlanar_shellControl_mono T hrate hline
  obtain ⟨P, hP⟩ := plainGram_exists_with_displacement S'
  obtain ⟨Q, hQ⟩ := plainGram_exists_with_displacement T'
  have hR := hseed ε hbε W hp δ hδ hW H hz
  have hfin (i : R.Ix) : wickJoinedNormAt (R.term i) κ.val b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
  have hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve
  have hpre := wickFreshSelf_pretrim_sum_of_shell D.shell 0 κ.property.le
    (zero_lt_one.trans_le hb) P Q hP hQ (by norm_num) hη R.term 1 (by norm_num) hres hfin
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  have hτ₀ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ : τ ≤ 1 := by
    change 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * τ ≤ 1 at hres
    linarith [show 0 ≤ 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) by positivity]
  let m := A * η * δ
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hmass : (∑' i, (wickJoinedReweight (K i) κ.val s).pretrimNorm κ.val b s) ≤ ENNReal.ofReal m := by
    refine hpre.trans ((mul_le_mul_right hR _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (250 * η * (4 * jetKernelOneStepSelfConstant * τ ^ 2)) * (M * δ) ≤ _
    calc
      _ = m * τ ^ 2 := by dsimp only [m, A]; ring
      _ ≤ m := mul_le_of_le_one_right hm (pow_le_one₀ hτ₀ hτ)
  obtain ⟨ha, hr, ht⟩ := htrim b hb 0 hvalid K m hmass
  have hOne : m ≤ max 1 L * A * η * δ := by
    rw [mul_assoc (max 1 L) A, mul_assoc (max 1 L)]
    exact le_mul_of_one_le_left hm (le_max_left _ _)
  have hMore : L * m ≤ max 1 L * A * η * δ := by
    rw [mul_assoc (max 1 L) A, mul_assoc (max 1 L)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm
  exact ⟨ha.trans (ENNReal.ofReal_le_ofReal hOne), hr.trans (ENNReal.ofReal_le_ofReal hMore),
    ht.trans (ENNReal.ofReal_le_ofReal hMore)⟩

end TiltedIsing.Impl.RG.Packet3
