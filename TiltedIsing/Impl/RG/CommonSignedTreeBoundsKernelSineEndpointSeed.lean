-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelEndpointSeed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-! # The actual physical endpoint begins the sine induction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The physical endpoint, split with the literal sine embedding,
has incoming mass `O(δ)` at the fixed first scale. No positive-depth
local coordinate is used in this seed. -/
theorem KernelChart.sineInitialInput_mass_of_endpoint (D : KernelChart) (hD : D.loc = .sine)
    (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ConditionalRGDegreeParameter, b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
        conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
        ∀ H : Hist 0, KernelChart.z H = 0 →
          let V : JetKernel D.p := hp ▸ W.toJetKernel
          let r := D.rootInput H (D.initialRoots V)
          (∑' i, (r.term i).normAt κ.val b (infraredScale D.shell 0)) ≤ ENNReal.ofReal (C * δ) := by
  let T : KernelChart := {D with loc := .taylor}
  obtain ⟨B, hB, hseed⟩ := T.taylorInitialRoots_mass_of_endpoint rfl κ b hb
  obtain ⟨M, hM, hembed⟩ := D.sineEmbed_normAt_le_at_scale hD 0 κ.val b
  obtain ⟨Q, hQ, hread⟩ := jetLocalReadout_norm_bound κ.val κ.property
  let L := M * (Q * b⁻¹ ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨(1 + 2 * L) * B, by positivity, ?_⟩
  intro ε hbε W hp δ hδ hW H hz V r
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hV : V.normAt κ.val b s ≤ ENNReal.ofReal (B * δ) := by
    let a := T.initialRoots V
    have hv : JetKernel.tsum a.term = V := T.initialRoots_tsum V
    exact (hv ▸ JetKernel.tsum_normAt_le a.term κ.val b s).trans (hseed ε hbε W hp δ hδ hW)
  let K := D.embed 0 (V.localReadout s)
  have hK : K.normAt κ.val b s ≤ ENNReal.ofReal (L * (B * δ)) := by
    refine (hembed (V.localReadout s)).trans ?_
    rw [ENNReal.ofReal_mul hM.le]
    have hread' := hread D.p V b s hb hs (hV.trans_lt ENNReal.ofReal_lt_top)
    refine (mul_le_mul_right (hread'.trans (mul_le_mul_right hV _)) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul hL]
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    rw [D.kin_sub_sine_value hD]
    simp [JetKernel.zero]
  have hn (J : JetKernel D.p) : J.normalize 1 = J := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hr : r = (D.initialRoots V).insert (JetKernel.zero D.p) := by
    change ((D.initialRoots V).insert ((D.kin 0 (KernelChart.z H)).smul (-1))).map
      (JetKernel.normalize (1 + KernelChart.z H)) = _
    rw [hz, add_zero, hkin]
    simp only [KernelRoots.map,
      show JetKernel.normalize (p := D.p) 1 = id from funext hn, Function.id_comp]
  rw [hr, KernelRoots.insert_mass, JetKernel.zero_normAt, zero_add]
  change (∑' i : Bool, (if i then V.add (K.smul (-1)) else K).normAt κ.val b s) ≤ _
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have hneg : (K.smul (-1)).normAt κ.val b s = K.normAt κ.val b s := by
    rw [JetKernel.smul_normAt]
    simp
  have ha := V.add_normAt_le (K.smul (-1)) κ.val b s hs.le
  rw [hneg] at ha
  calc
    _ ≤ (ENNReal.ofReal (B * δ) + ENNReal.ofReal (L * (B * δ))) +
        ENNReal.ofReal (L * (B * δ)) :=
      add_le_add (ha.trans (add_le_add hV hK)) hK
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)

/-- At the first outgoing scale the absolute mass of the literal fixed
sine remainder is bounded by the input at the stronger spatial rate.
The local embedding here is measured at this one fixed scale. -/
theorem KernelChart.sineRem_first_normAt_of_finiteAt (D : KernelChart) (hD : D.loc = .sine)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hSh : D.shell = A.shell) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧
        ∀ K : JetKernel D.p,
          let θ := Real.sqrt 2 * κ
          let s := infraredScale D.shell 1
          K.FiniteAt θ b s → (D.rem 1 K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s := by
  letI sampler : JetSamplingKernel := jetF54SamplingKernel A
  obtain ⟨cS, κ₀, hcS, hκ₀, htrim⟩ := JetKernel.trim_normAt_le
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκ₀' b hb
  let θ := Real.sqrt 2 * κ
  let s := infraredScale D.shell 1
  have hθ : 0 < θ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := htrim κ hκ hκ₀'
  obtain ⟨M, hM, hloc⟩ := D.sineEmbed_normAt_le_at_scale hD 1 θ b
  obtain ⟨Q, hQ, hread⟩ := jetLocalReadout_norm_bound θ hθ
  let T := 6 * cS * max M₁ M₂
  let L := M * (Q * b⁻¹ ^ 2)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨T * (1 + L), by positivity, ?_⟩
  intro K θ' s' hK
  let U := (D.embed 1 (K.localReadout s)).smul (-1)
  have hU : U.normAt θ b s ≤ ENNReal.ofReal L * K.normAt θ b s := by
    have hl := hloc (K.localReadout s)
    rw [ENNReal.ofReal_mul hM.le] at hl
    have hr := hread D.p K b s hb hs hK
    dsimp only [U]
    rw [JetKernel.smul_normAt, norm_neg, norm_one, ENNReal.ofReal_one, one_mul]
    refine (hl.trans (mul_le_mul_right hr _)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
  have hsum : (K.add U).normAt θ b s ≤ ENNReal.ofReal (1 + L) * K.normAt θ b s := by
    refine ((K.add_normAt_le U θ b s hs.le).trans (add_le_add le_rfl hU)).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one hL, add_mul, ENNReal.ofReal_one, one_mul]
  have hrem : D.rem 1 K = (K.add U).trim A.shell 1 := by
    unfold KernelChart.rem
    rw [hD]
    dsimp only [U, s]
    rw [hS, hSh]
  have htrim' := htrim A.shell 0 (jetF54SamplingKernel_valid A 1) b D.p (K.add U)
  rw [(K.add U).pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ A.shell 0] at htrim'
  rw [hrem]
  change ((K.add U).trim A.shell 1).normAt κ b s ≤ _
  have hsA : s = infraredScale A.shell 1 := congrArg (fun D => infraredScale D 1) hSh
  have htrim'' : ((K.add U).trim A.shell 1).normAt κ b s ≤
      ENNReal.ofReal T * (K.add U).normAt θ b s := by simpa only [hsA] using htrim'
  refine (htrim''.trans (mul_le_mul_right hsum _)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hT.le]

/-- The actual first shell seeds both the unrestricted and the
initial-tagged remainder sums at `O(δ)`, with the physical endpoint
inserted once and the ratio at shell zero equal to one. -/
theorem KernelChart.sineFirst_remainderMass_of_endpoint (D : KernelChart) (hD : D.loc = .sine)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hSh : D.shell = A.shell) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ ≤ κ₀ →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ, mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ⟩
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
          ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
            (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
            ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
              let H : Hist 0 := fun i => h i.val
              JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
              let V : JetKernel D.p := hp ▸ W.toJetKernel
              let out := D.rootOut V h 0
              let R := out.map (D.rem 1)
              let s := infraredScale D.shell 1
              JetKernel.tsum out.term = D.step H V ∧
                (∑' i, (out.term i).normAt θ.val b s) ≤ ENNReal.ofReal (C * δ) ∧
                (∑' i, (R.term i).normAt κ b s) ≤ ENNReal.ofReal (C * δ) ∧
                R.initialMass κ b s ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨κ₀, hκ₀, htrim⟩ := D.sineRem_first_normAt_of_finiteAt hD A hS hSh
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκcap b c₁ cΓ hb hres θ
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨C₀, hC₀, hin⟩ := D.sineInitialInput_mass_of_endpoint hD θ b hb
  obtain ⟨T, hT, htrim⟩ := htrim κ hκ hκcap b hb
  let L := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hself : 0 ≤ jetKernelOneStepSelfConstant := by
    have hm := jetKernelOneStep_le_self_constant 0
    norm_num at hm
    linarith
  have hL : 0 < L := by dsimp only [L]; positivity
  let M := max 1 ((c₁ / cΓ) * C₀)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min b⁻¹ M⁻¹, (1 + T) * (L * C₀), lt_min (inv_pos.mpr hbpos) (inv_pos.mpr hM),
    by positivity, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H P V out R s
  have hbε : b ≤ ε.val⁻¹ :=
    (le_inv_comm₀ hbpos ε.property.1).mpr (hε.trans (min_le_left _ _))
  have hsmall : (c₁ / cΓ) * (C₀ * δ) ≤ 1 := by
    have hδM := hδε.trans (hε.trans (min_le_right _ _))
    rw [← mul_assoc]
    exact (mul_le_mul (le_max_right _ _) hδM hδ hM.le).trans_eq (mul_inv_cancel₀ hM.ne')
  let r := D.rootInput H (D.initialRoots V)
  have hin' := hin ε hbε W hp δ hδ hW H hz
  obtain ⟨hsum, hmass⟩ := D.preparedFamilyRootMajorant_of_shellControl H V r P hbpos hres
    (mul_nonneg hC₀.le hδ) (D.initialRootInput_tsum V H) hin' hsmall
  rw [← infraredScale_succ D.shell 0] at hmass
  have hout : (∑' i, (out.term i).normAt θ.val b s) ≤ ENNReal.ofReal (L * (C₀ * δ)) := hmass
  have hR : (∑' i, (R.term i).normAt κ b s) ≤ ENNReal.ofReal ((T * (L * C₀)) * δ) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal T * (out.term i).normAt θ.val b s := by
        apply ENNReal.tsum_le_tsum
        intro i
        exact htrim (out.term i) ((ENNReal.le_tsum i).trans_lt (hout.trans_lt ENNReal.ofReal_lt_top))
      _ ≤ ENNReal.ofReal T * ENNReal.ofReal (L * (C₀ * δ)) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hout _
      _ = _ := by rw [← ENNReal.ofReal_mul hT.le]; congr 1; ring
  have hR' : (∑' i, (R.term i).normAt κ b s) ≤ ENNReal.ofReal (((1 + T) * (L * C₀)) * δ) :=
    hR.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (mul_nonneg hL.le hC₀.le) hδ]))
  refine ⟨hsum, hout.trans (ENNReal.ofReal_le_ofReal ?_), hR',
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hR'⟩
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hT.le hL.le) hC₀.le) hδ]

end TiltedIsing.Impl.RG.Packet3
