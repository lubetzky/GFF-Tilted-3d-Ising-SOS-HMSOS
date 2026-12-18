-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4BulkOneSupport
public import TiltedIsing.Impl.RG.JetKernelSharpCanonical
public import TiltedIsing.Impl.Reference.W4OrdinaryBulkCap
public import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import Mathlib.Tactic

/-! # The norm of the physical bulk input at shell one

One application of the sharp step `jetCanonicalIrrelevant_step` to the actual canonical integration
of the selected endpoint, started at the irrelevant sampled seed, bounds `bulk` at shell one by the
local quartic part plus the sharp step bound, given the norm of `bulk` at shell zero, the norm of
the sampled seed, the first-shell ratio bound, and the tree shell control at shell zero. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

/-- The actual input `bulk` is the flow input of the canonical integration with the reference
sampler, started at the sampled seed. -/
theorem bulk_eq_flowInput_reference
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ) (k : ℕ) :
    bulk G ν g k =
      @JetKernelIntegration.flowInput coefficientRgReferenceSampler _
        (sourceRGIntegration G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true))
        G.shell (packet7C3NativeOrdinaryHistory G g)
        (packet7C3SampledOrdinarySeed G (ν g) (1 + packet7C3SelectedNativeRatios G g 0)) k := by
  unfold bulk
  simp only [JetKernelIntegration.flowInput]
  congr 1
  exact (coefficientRgReferenceSampler_flow G _ _ _ k).symm

/-- **One sharp step from shell zero to shell one for the actual `bulk`.**  Given the first-shell
ratio bound, the degree reserve, the tree shell control at shell zero, the norm of the sampled seed
and of `bulk` at shell zero, and a bound on the local quartic part at shell one, the norm of `bulk`
at shell one is the local part plus the sharp step bound.  The constants `c` and `cR` are those of
`jetCanonicalIrrelevant_step` and are fixed before the chart. -/
theorem bulk_one_normAt_le_of_step :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c → ∃ cR : ℝ, 1 ≤ cR ∧
      ∀ (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ)
        (ρ c₁ cΓ i x l : ℝ), 0 < ρ → 0 < c₁ → 0 < cΓ → 0 ≤ i → 0 ≤ x → 0 ≤ l →
        ‖packet7C3SelectedNativeRatios G g 1‖ ≤ 1 / 96 →
        (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
          (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
        Nonempty (JetKernelTreeShellControl (sourceRGShellPairing G
          (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0))
          κ (infraredScale G.shell 0) c₁ cΓ) →
        (packet7C3SampledOrdinarySeed G (ν g)
          (1 + packet7C3SelectedNativeRatios G g 0)).normAt κ ρ (infraredScale G.shell 0) ≤
            ENNReal.ofReal i →
        (bulk G ν g 0).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal x →
        c₁ / cΓ * x ≤ 1 →
        (JetKernel.localize G.shell.p (infraredScale G.shell 1)
          (⟨0, 0, packet7C3ComplexQuartic G 1 g⟩ : JetLocalCoefficients)).normAt κ ρ
            (infraredScale G.shell 1) ≤ ENNReal.ofReal l →
        (bulk G ν g 1).normAt κ ρ (infraredScale G.shell 1) ≤
          ENNReal.ofReal (l + (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
            4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) * i +
            2 * cR * (c₁ / cΓ) * x ^ 2)) := by
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨c, hc, hstep⟩ := jetCanonicalIrrelevant_step
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨cR, hcR, hstep⟩ := hstep κ hκ hκc
  refine ⟨cR, hcR, ?_⟩
  intro G ν g ρ c₁ cΓ i x l hρ hc₁ hcΓ hi hx hl hz1 hreserve S hseed hV0 hsmall hloc
  let z := packet7C3SelectedNativeRatios G g
  let shells := criticalComplexShells G z true
  let A := sourceRGIntegration G shells
  let H := packet7C3NativeOrdinaryHistory G g
  let V₀ := packet7C3SampledOrdinarySeed G (ν g) (1 + z 0)
  have hirr := packet7C3SampledOrdinarySeed_isIrrelevant G (ν g) (1 + z 0)
  have hH : H.normalization 0 = 1 + z 1 := rfl
  have hζ : ‖H.normalization 0 - 1‖ ≤ 1 / 96 := by
    rw [hH, add_sub_cancel_left]
    exact hz1
  have hI0 : (A.irrelevantFlow G.shell H V₀ 0).normAt κ ρ (infraredScale G.shell 0) ≤
      ENNReal.ofReal i := by
    change (V₀.trim G.shell 0).normAt κ ρ (infraredScale G.shell 0) ≤ _
    rw [JetKernel.IsIrrelevant.trim_eq hirr]
    exact hseed
  have hX0 : (A.flowInput G.shell H V₀ 0).normAt κ ρ (infraredScale G.shell 0) ≤
      ENNReal.ofReal x := by
    rw [← bulk_eq_flowInput_reference]
    exact hV0
  obtain ⟨T⟩ := S
  letI := T.normedGroup
  letI := T.innerSpace
  have hI1 := hstep G.shell.p T.gramSpace
    (fun k => sourceRGShellPairing G (shells k)) G.shell H V₀ 0 ρ c₁ cΓ (1 / 96) i x
    hρ hc₁ hcΓ hi hx (coefficientRgReferenceSampler_valid G (0 + 1)) le_rfl hζ
    (by rw [hH]; exact hreserve _ (by rw [add_sub_cancel_left]; exact hz1))
    ⟨T.left, T.right, T.gram, T.left_bound, T.right_bound, T.line_summable, T.line_bound⟩
    hI0 hX0 hsmall
  have hs : 0 ≤ infraredScale G.shell 1 := (div_pos G.shell.dStar.property (by positivity)).le
  rw [bulk_eq_flowInput_reference]
  change ((JetKernel.localize G.shell.p (infraredScale G.shell 1)
    (H.localCoefficients 1)).add (A.irrelevantFlow G.shell H V₀ 1)).normAt κ ρ
      (infraredScale G.shell 1) ≤ _
  refine (JetKernel.add_normAt_le _ _ κ ρ _ hs).trans ?_
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  have hY : 0 ≤ ((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) * i +
      2 * cR * (c₁ / cΓ) * x ^ 2 := by
    have : 0 ≤ cR := zero_le_one.trans hcR
    positivity
  rw [ENNReal.ofReal_add hl hY]
  exact add_le_add hloc hI1

/-- Elementary smallness choice: the two scalar guards of the shell-one cap hold for all small
coupling sizes and quartic sizes. -/
theorem packet7W4_smallness_choice (E a Cs C₀ cR L : ℝ) (hE : 0 ≤ E) (ha : 0 ≤ a) (hCs : 0 ≤ Cs)
    (hC₀ : 0 ≤ C₀) (hcR : 0 ≤ cR) (hL : 0 ≤ L) :
    ∃ r ε : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < ε ∧ ∀ t e : ℝ, 0 ≤ t → t ≤ r → 0 ≤ e → e ≤ ε →
      E * (C₀ * t) ≤ 1 ∧
      E * (L * e + (a * (Cs * t) + 2 * cR * E * (C₀ * t) ^ 2)) ≤ 1 := by
  set A₁ := E * C₀ with hA₁
  set A₂ := E * a * Cs with hA₂
  set A₃ := 2 * cR * E ^ 2 * C₀ ^ 2 with hA₃
  have h1 : 0 ≤ A₁ := by positivity
  have h2 : 0 ≤ A₂ := by positivity
  have h3 : 0 ≤ A₃ := by positivity
  have hD : 0 < 3 * (A₁ + A₂ + A₃ + 1) := by positivity
  refine ⟨1 / (3 * (A₁ + A₂ + A₃ + 1)), 1 / (3 * (E * L + 1)), by positivity, ?_, by positivity, ?_⟩
  · rw [div_le_one hD]
    linarith
  · intro t e ht htr he heε
    have hr1 : 1 / (3 * (A₁ + A₂ + A₃ + 1)) ≤ 1 := by
      rw [div_le_one hD]
      linarith
    have ht1 : t ≤ 1 := htr.trans hr1
    have hAr : (A₁ + A₂ + A₃) * (1 / (3 * (A₁ + A₂ + A₃ + 1))) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have hAt : (A₁ + A₂ + A₃) * t ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left htr (by positivity)).trans hAr
    have hEL : (E * L) * e ≤ 1 / 3 := by
      have hD' : 0 < 3 * (E * L + 1) := by positivity
      have : (E * L) * (1 / (3 * (E * L + 1))) ≤ 1 / 3 := by
        rw [mul_one_div, div_le_div_iff₀ hD' (by norm_num : (0 : ℝ) < 3)]
        nlinarith [mul_nonneg hE hL]
      exact (mul_le_mul_of_nonneg_left heε (mul_nonneg hE hL)).trans this
    have ht2 : A₃ * t ^ 2 ≤ A₃ * t := by
      apply mul_le_mul_of_nonneg_left _ h3
      nlinarith
    have hq : A₁ * t ≤ 1 / 3 := by nlinarith [mul_nonneg h2 ht, mul_nonneg h3 ht, mul_nonneg h1 ht]
    refine ⟨?_, ?_⟩
    · calc E * (C₀ * t) = A₁ * t := by rw [hA₁]; ring
        _ ≤ 1 := by linarith
    · calc E * (L * e + (a * (Cs * t) + 2 * cR * E * (C₀ * t) ^ 2))
          = (E * L) * e + A₂ * t + A₃ * t ^ 2 := by rw [hA₂, hA₃]; ring
        _ ≤ 1 := by
          nlinarith [mul_nonneg h1 ht, mul_nonneg h2 ht, mul_nonneg h3 ht]

section Physical

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **The ratio bound implies the shell controls.** Let `z k` be the selected native ratios. For the selected chart there are
spatial exponent `κ`, degree weight `ρ`, shell constants `c₁ cΓ`, a quartic guard `ε` and a coupling
radius `r`, with the degree reserve, such that for every coupling of modulus below `r` with first-shell
quartic at most `ε` and first-shell ratio at most `1 / 96` (taken as a hypothesis)
the tree shell controls hold at shells zero and one and the norm of `bulk` at both shells is at most
one number `x` with `c₁ / cΓ * x ≤ 1` (together with the shell-zero cap). The shell-zero cap
is `packet7W4_ordinaryBulkZero_normAt_le`; the shell-one cap is one application of the sharp step. -/
theorem packet7W4_bulkOne_shellBounds
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    ∃ κ ρ c₁ cΓ ε r : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < ε ∧ 0 < r ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) ∧
      ∀ g ∈ Metric.ball (0 : ℂ) r,
        ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
        ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 1‖ ≤ 1 / 96 →
        ∃ x : ℝ, 0 ≤ x ∧ c₁ / cΓ * x ≤ 1 ∧
          (∀ k ≤ 1, ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g k‖ < 1) ∧
          (∀ k ≤ 1, Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing (packet7C3SelectedChart P i)
              (criticalComplexShells (packet7C3SelectedChart P i)
                (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g) true k))
            κ (infraredScale (packet7C3SelectedChart P i).shell k) c₁ cΓ)) ∧
          ∀ k ≤ 1, (bulk (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z) g k).normAt
            κ ρ (infraredScale (packet7C3SelectedChart P i).shell k) ≤ ENNReal.ofReal x := by
  classical
  let G := packet7C3SelectedChart P i
  let M := 1 + ‖G.A.toContinuousLinearMap‖
  let I := 1 + ‖G.A.symm.toContinuousLinearMap‖
  let S := 1 + G.shell.dStar.val
  have hM : 0 < M := by dsimp [M]; positivity
  have hI : 0 < I := by dsimp [I]; positivity
  have hS : 0 < S := by dsimp [S]; linarith [G.shell.dStar.property]
  have hmap : ∀ _ : Unit, ‖G.A.toContinuousLinearMap‖ ≤ M := by
    intro _; dsimp [M]; linarith [norm_nonneg G.A.toContinuousLinearMap]
  have hinv : ∀ _ : Unit, ‖G.A.symm.toContinuousLinearMap‖ ≤ I := by
    intro _; dsimp [I]; linarith [norm_nonneg G.A.symm.toContinuousLinearMap]
  have hscale : ∀ _ : Unit, G.shell.dStar.val ≤ S := by
    intro _; dsimp [S]; linarith [G.shell.dStar.property]
  obtain ⟨κ₀, c₁, cΓ, hκ₀, hc₁, hcΓ, hTree⟩ :=
    coefficientRgComplexReferencePairing_uniform_of_chart (fun _ : Unit => G) G.shell.chi
      G.shell.chi_gevreyTwo (fun _ => rfl) M I S hM hI hS hmap hinv hscale
  let ρ : ℝ := 16 * Real.sqrt cΓ + 1
  have hρ : 0 < ρ := by positivity
  have hreserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    intro ζ hζ
    have h1 := jetSharp_normalization_reserve ζ hζ
    have h2 : 4 * (Real.sqrt cΓ / ρ) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hρ]
      nlinarith [Real.sqrt_nonneg cΓ]
    linarith
  obtain ⟨η₀, r₀, C₀, hη₀, hr₀, hC₀, hZero⟩ := packet7W4_ordinaryBulkZero_normAt_le P i ρ hρ
  obtain ⟨ηs, Rs, Cs, hηs, hRs, hCs, hSeed⟩ := selectedOrdinarySeed_normAt_le P i ρ hρ
  obtain ⟨c, hc, hStep⟩ := bulk_one_normAt_le_of_step
  let κ : ℝ := min κ₀ (min c (min η₀ ηs))
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hc (lt_min hη₀ hηs))
  have hκ₀' : κ ≤ κ₀ := min_le_left _ _
  have hκc : κ ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hκη₀ : κ ≤ η₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκηs : κ ≤ ηs := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨cR, hcR, hStep'⟩ := hStep κ hκ hκc
  obtain ⟨rz, hrz, hratio⟩ := packet7W4_selectedInitialRatio_le_on_disc G
  have hCsc : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  let E : ℝ := c₁ / cΓ
  let a : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
    4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
  let L : ℝ := 6 * ρ ^ 2 + ρ ^ 4
  have hE : 0 ≤ E := div_nonneg hc₁.le hcΓ.le
  have ha : 0 ≤ a := by
    have : 0 ≤ cR := zero_le_one.trans hcR
    dsimp [a]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨rs, ε, hrs, hrs1, hε, hSmall⟩ := packet7W4_smallness_choice E a Cs C₀ cR L hE ha hCs.le
    hC₀.le (zero_le_one.trans hcR) hL
  refine ⟨κ, ρ, c₁, cΓ, ε, min (min r₀ rz) (min Rs rs), hκ, hρ, hc₁, hcΓ, hε,
    lt_min (lt_min hr₀ hrz) (lt_min hRs hrs), hreserve, ?_⟩
  intro g hg hq hz1
  have hg1 : ‖g‖ < r₀ := by
    have := (mem_ball_zero_iff.mp hg).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact this
  have hg2 : g ∈ Metric.ball (0 : ℂ) rz := Metric.ball_subset_ball
    ((min_le_left _ _).trans (min_le_right _ _)) hg
  have hg3 : ‖g‖ ≤ Rs := (mem_ball_zero_iff.mp hg).le.trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hg4 : ‖g‖ ≤ rs := (mem_ball_zero_iff.mp hg).le.trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let z := packet7C3SelectedNativeRatios G g
  have hz0 : ‖z 0‖ ≤ 1 / 96 := hratio g hg2
  have hζ0 : ‖(1 + z 0) - 1‖ ≤ 1 / 2 := by
    rw [add_sub_cancel_left]
    exact hz0.trans (by norm_num)
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have hX0 : (bulk G (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt κ ρ
      (infraredScale G.shell 0) ≤ ENNReal.ofReal (C₀ * ‖g‖) :=
    hZero κ hκ.le hκη₀ g (mem_ball_zero_iff.mpr hg1)
  have hSd : (packet7C3SampledOrdinarySeed G (selectedOrdinaryUVEndpoint P i g) (1 + z 0)).normAt κ ρ
      (infraredScale G.shell 0) ≤ ENNReal.ofReal (Cs * ‖g‖) := by
    obtain ⟨_, hS'⟩ := hSeed g hg3 _ hζ0
    exact ((packet7C3SampledOrdinarySeed G (selectedOrdinaryUVEndpoint P i g)
      (1 + z 0)).normAt_le_of_spatialWeight_le hσ.le hκηs).trans hS'
  have hTree' (k : ℕ) (hk : k ≤ 1) :
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing G (criticalComplexShells G z true k)) κ
        (infraredScale G.shell k) c₁ cΓ) := by
    have hzk : ‖z k‖ ≤ 1 / 96 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · exact hz0
      · exact hz1
    have he : criticalComplexShells G z true k =
        criticalComplexShells G (fun _ => z k) true k := by
      funext w q
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
    rw [he]
    obtain ⟨T⟩ := hTree () (z k) hzk k
    exact coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκ₀'
  have ht0 : 0 ≤ ‖g‖ := norm_nonneg g
  obtain ⟨hs1, hs2⟩ := hSmall ‖g‖ ε ht0 hg4 hε.le le_rfl
  have hLq : (JetKernel.localize G.shell.p (infraredScale G.shell 1)
      (⟨0, 0, packet7C3ComplexQuartic G 1 g⟩ : JetLocalCoefficients)).normAt κ ρ
        (infraredScale G.shell 1) ≤ ENNReal.ofReal (L * ε) := by
    have hσ1 : 0 < infraredScale G.shell 1 := div_pos G.shell.dStar.property (by positivity)
    refine (JetKernel.localize_normAt_le_of_coefficients_le G.shell.p κ ρ _ hσ1
      ⟨0, 0, packet7C3ComplexQuartic G 1 g⟩ ‖packet7C3ComplexQuartic G 1 g‖ (norm_nonneg _)
      (fun w => by simp) (fun w a => by simp) le_rfl).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq hL)
  have hX0' : E * (C₀ * ‖g‖) ≤ 1 := hs1
  have hone := hStep' G (fun z => selectedOrdinaryUVEndpoint P i z) g ρ c₁ cΓ (Cs * ‖g‖)
    (C₀ * ‖g‖) (L * ε) hρ hc₁ hcΓ (mul_nonneg hCs.le ht0) (mul_nonneg hC₀.le ht0)
    (mul_nonneg hL hε.le) hz1 hreserve (hTree' 0 (Nat.zero_le _)) hSd hX0 hX0' hLq
  refine ⟨max (C₀ * ‖g‖) (L * ε + (a * (Cs * ‖g‖) + 2 * cR * E * (C₀ * ‖g‖) ^ 2)),
    le_max_of_le_left (mul_nonneg hC₀.le ht0), ?_, ?_, hTree', ?_⟩
  · rw [mul_max_of_nonneg _ _ hE]
    exact max_le hX0' hs2
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact hz0.trans_lt (by norm_num)
    · exact hz1.trans_lt (by norm_num)
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact hX0.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact hone.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end Physical

/-- **Exact momentum support of `bulk` at shell one, from the shell-one ratio bound.**  For
members with `s.val ≤ S` (the restriction of `selectedOrdinaryUVSeed_exactMomentumSupport`, with
`S` depending only on the support constant), every chart has a quartic guard `ε` and a coupling
radius `r` such that, for every coupling of modulus below `r` whose first-shell quartic is at most
`ε` and whose first-shell ratio is at most `1 / 96`, the actual input `bulk` of the selected endpoint
has exact momentum support on the plateau of depth one.  The first-shell ratio bound is the
hypothesis; it is not proved here. -/
theorem bulk_exactMomentumSupport_one_of_ratioOne (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ i : W.weights × DressedSourceParameter s.val b,
        ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ g ∈ Metric.ball (0 : ℂ) r,
          ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 1‖ ≤ 1 / 96 →
          (bulk (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z) g
            1).ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart P i) 1) := by
  obtain ⟨S, hS, H⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  refine ⟨S, hS, ?_⟩
  intro W s b P hsS i
  obtain ⟨η, R, C, hη, hR, hC, Hi⟩ := H W s b P hsS
  obtain ⟨κ, ρ, c₁, cΓ, ε, r, hκ, hρ, hc₁, hcΓ, hε, hr, hreserve, HM⟩ :=
    packet7W4_bulkOne_shellBounds P i
  refine ⟨ε, min r R, hε, lt_min hr hR, ?_⟩
  intro g hg hq hz1
  have hgr : g ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (min_le_left _ _) hg
  have hgR : ‖g‖ ≤ R := (mem_ball_zero_iff.mp hg).le.trans (min_le_right _ _)
  obtain ⟨x, hx, hsmall, hz, hSh, hV⟩ := HM g hgr hq hz1
  have hI := (Hi i g hgR).2.2.1
  exact bulk_exactMomentumSupport_one_of_shellBounds (packet7C3SelectedChart P i)
    (fun z => selectedOrdinaryUVEndpoint P i z) g hκ hρ hx hsmall hI hz hz1 hreserve hSh hV

end TiltedIsing.Impl.Reference.Packet7R1
