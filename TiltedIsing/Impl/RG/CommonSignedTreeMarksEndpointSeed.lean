-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJoinedSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorFirst

import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorBranchPretrim
import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSeed
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import Mathlib.Tactic

/-! # The actual endpoint direction through the fixed chart trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The one-endpoint family has a common joined outgoing mass. This
bound uses the full positive degree and spatial budget on the actual
incoming direction, and comes before choosing a localization chart. -/
theorem KernelRoots.endpointMarkedContract_joinedPretrim_of_joined {p} (R : KernelRoots p)
    (g : JetKernelOneStepPairingData p) {I : Type} (K : I → JetKernel p)
    {κ b s c₁ cΓ x m : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hR : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x)
    (hK : (∑' i, wickJoinedNormAt (K i) κ b s) ≤ ENNReal.ofReal m) :
    (∑' a, (wickJoinedReweight (R.endpointMarkedContract g K a) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal ((4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * m) := by
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  let P (V : JetKernel p) := (wickJoinedReweight V κ s).pretrimNorm κ b s
  let A (V : JetKernel p) := wickJoinedNormAt V κ b s
  have hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve
  have hnorm (V : JetKernel p) : V.normalize 1 = V := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hfin i : A (K i) < ⊤ := (ENNReal.le_tsum i).trans_lt (hK.trans_lt ENNReal.ofReal_lt_top)
  have hcarry : (∑' i, P (K i)) ≤ 2 * ENNReal.ofReal m := by
    have hc (i : I) : P (K i) ≤ 2 * A (K i) := by
      unfold P A
      rw [← wickJoinedReweight_normAt _ _ _ _ S.scale_pos.le]
      exact (wickJoinedReweight (K i) κ s).pretrimNorm_le_twice_normAt κ b s hb S.scale_pos
    refine (ENNReal.tsum_le_tsum hc).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hK _
  have hself :
      (∑' a : JetKernelOneStepCanonicalSelfIndex × I, P (JetKernel.oneStepCanonicalSelf g a.1 (K a.2))) ≤
        ENNReal.ofReal (L * m) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
    have hf i := wickJoined_canonical_self_pretrim_estimate_of_finite S hb hκ 1
      (by simp) hres (K i) (hfin i)
    simp only [hnorm] at hf
    apply (ENNReal.tsum_le_tsum hf).trans
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hK _
  let B (a : SingleMarkBranchIx R.Ix I) := P ((JetKernel.oneStepColorContraction g
    (a.1 + 2) a.2.1 (singleMarkChildren R.term K a.2.2.1 a.2.2.2.1 a.2.2.2.2)).smul
      ((a.1 + 2).factorial : ℂ)⁻¹)
  have hbranch : (∑' a, B a) ≤ ENNReal.ofReal (2 * m) := by
    apply le_trans ?_ (ENNReal.ofReal_le_ofReal (show 2 * (c₁ / cΓ) * x * m ≤ 2 * m by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hm]))
    apply singleMarkBranchSeries_le_of_tuple_mass R.term K A (c₁ / cΓ) x m
      (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall hR hK B
    intro r slot mark siblings
    let u := singleMarkChildren R.term K slot mark siblings
    have hfin' i : A (u i) < ⊤ := by
      refine Fin.succAboveCases slot ?_ (fun a => ?_) i
      · have hp : u slot = K mark :=
          Fin.insertNth_apply_same (α := fun _ => JetKernel p) slot _ _
        rw [hp]
        exact hfin mark
      · have hp : u (slot.succAbove a) = R.term (siblings a) :=
          Fin.insertNth_apply_succAbove (α := fun _ => JetKernel p) slot _ _ a
        rw [hp]
        exact (ENNReal.le_tsum (siblings a)).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
    have h := wickJoined_canonical_branching_pretrim_estimate_of_finite
      S hb hκ 1 (r := r + 1) (by omega) one_ne_zero hres u hfin'
    simpa only [B, P, A, u, hnorm, show r + 1 + 1 = r + 2 from rfl,
      show r + 2 - 1 = r + 1 from by omega, one_div, inv_pow] using h
  change (∑' a, P (R.endpointMarkedContract g K a)) ≤ ENNReal.ofReal ((4 + L) * m)
  simp only [KernelRoots.endpointMarkedContract, ENNReal.summable.tsum_sum ENNReal.summable,
    Sum.elim_inl, Sum.elim_inr]
  refine (add_le_add hcarry (add_le_add hself hbranch)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← ENNReal.ofReal_add (mul_nonneg hL hm) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- At the first shell the actual distinguished endpoint direction,
including its own local and remainder root, pays its full endpoint
activity through the fixed chart trim. -/
theorem KernelChart.first_endpointMark_joinedMass_of_endpointNorm
    (D : KernelChart) (c₁ cΓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ cap →
      ∀ b : ℝ, 1 ≤ b → 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
        ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
          ∀ (W dW : RenormalizedQuasiparticleInteraction)
            (hp : W.fermiPoint = D.p) (hdp : dW.fermiPoint = D.p)
            (δ μ : ℝ), 0 ≤ δ → δ ≤ ε.val → 0 ≤ μ →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ dW.kernel ≤ ENNReal.ofReal μ →
            ∀ H : Hist 0, KernelChart.z H = 0 →
              @JetSamplingKernel.Valid D.sampler D.shell 1 →
              JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
              let V : JetKernel D.p := hp ▸ W.toJetKernel
              let L : JetKernel D.p := hdp ▸ dW.toJetKernel
              let R := D.rootInput H (D.initialRoots V)
              let O := R.endpointMarkedContract (D.pair H) (D.initialRoots L).term
              (∑' i, wickJoinedNormAt (D.rem 1 (O i)) κ.val b (infraredScale D.shell 1)) ≤
                ENNReal.ofReal (C * μ) := by
  have hchartTrim :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {I : Type} (K : I → JetKernel D.p) (m : ℝ),
        let s := infraredScale D.shell j
        let t := infraredScale D.shell (j + 1)
        (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m →
        (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal m ∧
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤ ENNReal.ofReal (C * m) ∧
        (∑' i, wickJoinedNormAt (D.rem (j + 1) (K i)) κ b t) ≤ ENNReal.ofReal (C * m) := by
    cases hD : D.loc with
    | taylor => exact D.markedFamilies_readout_and_taylorRem_of_pretrim hD
    | sine => exact D.markedFamilies_readout_and_sineRem_of_pretrim hD
  obtain ⟨cap, hcap, htrim⟩ := hchartTrim
  refine ⟨cap, hcap, ?_⟩
  intro κ hκcap b hb hres θ
  obtain ⟨C, hC, htrim⟩ := htrim κ.val κ.property hκcap
  have hprepared :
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
    cases hD : D.loc with
    | taylor => exact D.taylorFirst_preparedJoinedMass_of_endpoint hD κ b hb
    | sine => exact D.sineFirst_preparedJoinedMass_of_endpoint hD κ b hb
  obtain ⟨X, hX, hinput⟩ := hprepared
  have hroots (κ : {x : ℝ // 0 < x}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ConditionalRGDegreeParameter), b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
        conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
        let V : JetKernel D.p := hp ▸ W.toJetKernel
        let R := D.initialRoots V
        (∑' i, wickJoinedNormAt (R.term i) κ.val b (infraredScale D.shell 0)) ≤
          ENNReal.ofReal (C * δ) := by
    cases hD : D.loc with
    | taylor => exact D.taylorInitialRoots_joinedMass_of_endpoint hD κ b hb
    | sine => exact D.sineInitialRoots_joinedMass_of_endpoint hD κ b hb
  obtain ⟨M, hM, hdirection⟩ := hroots θ
  let ratio := c₁ / cΓ
  have hpRatio : 0 < ratio := div_pos hc₁ hcΓ
  let P := 4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hP : 0 < P := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    nlinarith only [mul_nonneg (show 0 ≤ 4 * jetKernelOneStepSelfConstant by linarith)
      (sq_nonneg (Real.sqrt cΓ / b))]
  let E := min b⁻¹ ((ratio * X)⁻¹)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  refine ⟨E, C * P * M, lt_min (inv_pos.mpr hb') (inv_pos.mpr (mul_pos hpRatio hX)), by positivity, ?_⟩
  intro ε hε W dW hp hdp δ μ hδ hδε hμ hW hdW H hz hv S V L R O
  have hbe : b ≤ ε.val⁻¹ := (le_inv_comm₀ hb' ε.property.1).mpr (hε.trans (min_le_left _ _))
  have hκθ : κ.val ≤ θ.val := le_mul_of_one_le_left κ.property.le (by norm_num)
  have hrate : κ.val * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
    have hh : Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    change κ.val * Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 * κ.val
    rw [mul_comm (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left hh κ.property.le
  have hsmall : ratio * (X * δ) ≤ 1 := by
    have h := hδε.trans (hε.trans (min_le_right _ _))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (mul_pos hpRatio hX).le).trans_eq (mul_inv_cancel₀ (mul_pos hpRatio hX).ne')
  let s := infraredScale D.shell 0
  have hmono (J : JetKernel D.p) : wickJoinedNormAt J κ.val b s ≤ wickJoinedNormAt J θ.val b s := by
    unfold wickJoinedNormAt
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    apply ENNReal.tsum_le_tsum
    intro z
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hL : 0 ≤ wickSpatialLength (wickSpatialSites s z.val) :=
      (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκθ hL)) (pow_nonneg S.scale_pos.le _)
  have hR := hinput ε hbe W hp δ hδ hW H hz
  have hL : (∑' i, wickJoinedNormAt ((D.initialRoots L).term i) κ.val b s) ≤ ENNReal.ofReal (M * μ) :=
    (ENNReal.tsum_le_tsum (fun i => hmono ((D.initialRoots L).term i))).trans (hdirection ε hbe dW hdp μ hμ hdW)
  have hh := R.endpointMarkedContract_joinedPretrim_of_joined (D.pair H) (D.initialRoots L).term
    (S.lowerRate (mul_nonneg κ.property.le (Real.sqrt_nonneg _)) hrate)
    κ.property.le hb' hres (mul_nonneg hX.le hδ) (mul_nonneg hM.le hμ) hsmall hR hL
  have h := (htrim b hb 0 hv O _ hh).2.2
  exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [P]; ring))

end TiltedIsing.Impl.RG.Packet3
