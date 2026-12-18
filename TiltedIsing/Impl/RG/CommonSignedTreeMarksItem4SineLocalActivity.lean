-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineLocalBirthMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineLocalCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLocalSeed
import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainPairingPretrim
import Mathlib.Tactic

/-! # The full dimensionless activity of a prescribed sine local birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_sineLocalBirth_selfPretrim (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist (j + 1)) (g : JetKernelOneStepPairingData D.p)
    (κ b c₁ cΓ ε : ℝ) (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (q : ℂ) (v : JetFlowLocalVector × ℂ) (hq : ‖q‖ ≤ ε) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
    ‖ζ - 1‖ ≤ 1 / 96 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    let K (i : Bool) := if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
      else D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩
    let A := 4 * b ^ 4 * (‖v.1‖ + ε * ‖v.2‖)
    (∑' a : JetKernelOneStepCanonicalSelfIndex × Bool,
      (wickJoinedReweight ((JetKernel.oneStepCanonicalSelf g a.1 (K a.2)).normalize ζ) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * A) := by
  intro s ζ S hz hGram K A
  let K' (i : Bool) := if i then K true else JetKernel.zero D.p
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have h := norm_add_le (ζ - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith only [h, hz]
  have hqv : ‖v.1.2.2‖ ≤ ‖v.1‖ := (norm_snd_le _).trans (norm_snd_le _)
  have hq' : ‖ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2‖ ≤ 4 * (‖v.1‖ + ε * ‖v.2‖) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have h₁ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ₂ 2) hqv (norm_nonneg _) (by norm_num)
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hζ₂ (by norm_num : 0 ≤ (2 : ℝ))) hq
      (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ) * 2)
    have h₂ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg v.2)
    nlinarith only [h₁, h₂]
  have hK' : (∑' i, wickJoinedNormAt (K' i) κ b s) ≤ ENNReal.ofReal A := by
    have hF : wickJoinedNormAt (K' false) κ b s = 0 := by simp [K', wickJoinedNormAt, JetKernel.zero]
    rw [tsum_fintype, Fintype.sum_bool, hF, add_zero]
    refine (wickJoinedNormAt_jetLocalQuartic_le _ _ κ b s S.scale_pos).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hq' (show 0 ≤ b ^ 4 by positivity)
    dsimp only [A]
    linarith only [h]
  have hDg (n : ℕ) (hn : 2 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      (K false).value n a x = 0 := by
    have he : n ≠ 2 := by omega
    simp [K, KernelChart.embed, hD, JetKernel.localize, JetKernel.add, JetKernel.finSum, JetKernel.smul,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, he, sineSlope_value_eq_zero_of_ne_two]
  have hSelf (z : JetKernelOneStepCanonicalSelfIndex) (i : Bool) :
      JetKernel.oneStepCanonicalSelf g z (K i) = JetKernel.oneStepCanonicalSelf g z (K' i) := by
    cases i
    · exact (canonicalSelf_eq_zero_of_quadratic g z (K false) hDg).trans
        (canonicalSelf_eq_zero_of_quadratic g z (JetKernel.zero D.p) (fun _ _ _ _ => rfl)).symm
    · rfl
  let R : KernelRoots D.p := ⟨Bool, K', fun _ => false⟩
  have hfin (i : Bool) : wickJoinedNormAt (K' i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hK'.trans_lt ENNReal.ofReal_lt_top)
  have hL : 0 ≤ 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 := by
    have he := jetKernelOneStep_le_self_constant 0
    norm_num at he
    exact mul_nonneg (by linarith only [he]) (sq_nonneg _)
  simp_rw [hSelf]
  refine (R.self_joinedPretrimMass_of_joined S hκ (zero_lt_one.trans_le hb) ζ hz hGram hfin).trans ?_
  rw [ENNReal.ofReal_mul hL]
  exact mul_le_mul_right hK' _

/-- The positive sine local birth pays its carried local readout,
contracted quartic unary row and signed branching mass with one
coefficient. The coefficient is independent of the shell and direction. -/
theorem KernelChart.item4_sineLocalBirth_activity_of_split (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b cΓ M : ℝ, 1 ≤ b → 0 < cΓ → 1 ≤ M →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) {c₁ : ℝ},
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        let s := infraredScale D.shell (j + 1)
        let ζ := 1 + KernelChart.z H
        ∀ (S : SineBranchShellControl g κ s c₁ cΓ M),
        ‖ζ - 1‖ ≤ 1 / 96 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
        ∀ x : ℝ, 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
        (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ w : sineAddressComponents a,
          D.sineInputActivity H R a w κ b s S.radius) ≤ ENNReal.ofReal x →
        ∀ (ε : ℝ) (q : ℂ) (v : JetFlowLocalVector × ℂ), 0 ≤ ε → ‖q‖ ≤ ε →
        let K (i : Bool) := if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
          else D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩
        let U := D.taylorMarkInput H R
        let F (i : EndpointMarkStepIx U.Ix Bool) := (U.endpointMarkedContract g K i).normalize ζ
        (∑' i, D.item4OutputActivity (j + 1) κ b (F i)) ≤
          ENNReal.ofReal (C * (‖v.1‖ + ε * ‖v.2‖)) := by
  obtain ⟨cap₀, hcap₀, hBranch⟩ := D.item4_sineLocalBirth_branchPretrim_of_split hD
  obtain ⟨cap₁, hcap₁, hOut⟩ := D.item4_outputActivity_sum_le_of_joinedPretrim
  refine ⟨min cap₀ cap₁, lt_min hcap₀ hcap₁, fun κ hκ hκcap => ?_⟩
  obtain ⟨L, hL, hOut⟩ := hOut κ hκ (hκcap.trans (min_le_right _ _))
  intro b cΓ M hb hcΓ hM
  let A := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * (4 * b ^ 4)
  let B := 2 * ((2 + 4 * M) * b ^ 2 + 4 * b ^ 4)
  have hA : 0 ≤ A := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    have hc : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [h]
    dsimp only [A]
    positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C := 8 + L * A + L * B
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro j H R g c₁ hv s ζ S hz hGram hR x hx hsmall hS ε q v hε hq K U F
  let d := ‖v.1‖ + ε * ‖v.2‖
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hCarry := D.item4_sineLocalBirth_carryActivity hD j κ b ε hε ζ q hz hq v
  have hSelf := item4_sineLocalBirth_selfPretrim D hD H g κ b c₁ cΓ ε hb hκ.le hε q v hq
    S.shell hz hGram
  have hSelf' := hOut b hb (j + 1) hv (fun a : JetKernelOneStepCanonicalSelfIndex × Bool => F (.inr (.inl a)))
    (A * d) (mul_nonneg hA hd) (hSelf.trans_eq (congrArg ENNReal.ofReal (by dsimp only [A, d]; ring)))
  have hBr := hBranch κ hκ (hκcap.trans (min_le_left _ _)) H R g hv S hb hM hz hGram hR x hx hsmall hS ε q v hε hq
  have hBr' := hOut b hb (j + 1) hv (fun a : SingleMarkBranchIx U.Ix Bool => F (.inr (.inr a)))
    (B * d) (mul_nonneg hB hd) (hBr.trans (ENNReal.ofReal_le_ofReal (by
      have h := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hB hd)
      dsimp only [B, d] at h ⊢
      nlinarith only [h])))
  simp only [ENNReal.summable.tsum_sum ENNReal.summable]
  refine (add_le_add hCarry (add_le_add hSelf' hBr')).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by dsimp only [C]; ring)

end TiltedIsing.Impl.RG.Packet3
