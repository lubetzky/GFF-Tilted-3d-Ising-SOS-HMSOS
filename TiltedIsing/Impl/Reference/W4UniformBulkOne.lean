-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4UniformFirstShell
public import TiltedIsing.Impl.Reference.W4BulkOneNorm
public import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import Mathlib.Tactic

/-! # Chart-uniform constants of the shell-one norm of the physical bulk input

`packet7W4_bulkOne_shellBounds` with the tree constants, the spatial exponent, the quartic guard
and the coupling radius all chosen before the chart index of the member.  The degree weight `ρ` is
any number at least `16 √cΓ + 1`, and the spatial exponent any number below a threshold depending
on `ρ`; the guard and the radius depend on both. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **The ratio bound implies the shell controls, uniformly in the chart.** There are shell constants `c₁ cΓ` of the member.
For every degree weight `ρ` at least `16 √cΓ + 1` there is a spatial threshold `η` such that for
every spatial exponent `κ ≤ η` there are a quartic guard `ε` and a coupling radius `r`, all before
the chart, with the following property. For every chart, every coupling of modulus below `r` whose
first-shell quartic is at most `ε` and whose first-shell ratio is at most `1 / 96` (a
hypothesis) the tree shell controls hold at shells zero and one and the norm of `bulk` at both
shells is at most one number `x` with `c₁ / cΓ * x ≤ 1` (with the shell-zero cap). -/
theorem packet7W4_bulkOne_shellBounds_uniform
    (P : VacuumPacketOneMember W support s b) :
    ∃ c₁ cΓ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ ∀ ρ : ℝ, 16 * Real.sqrt cΓ + 1 ≤ ρ →
      ∃ η : ℝ, 0 < η ∧ ∀ κ : ℝ, 0 < κ → κ ≤ η →
      ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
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
  let M : ℝ := 1 + 2 * |support|
  let I : ℝ := 1 + 8 * |support|
  let S : ℝ := 1 + s.val
  have hM : 0 < M := by dsimp [M]; positivity
  have hI : 0 < I := by dsimp [I]; positivity
  have hS : 0 < S := by dsimp [S]; linarith [s.property]
  have hmap : ∀ i : W.weights × DressedSourceParameter s.val b,
      ‖(packet7C3SelectedChart P i).A.toContinuousLinearMap‖ ≤ M := by
    intro i
    have h := (packet7C3SelectedChart_A_norm_le P i).2
    dsimp [M]
    linarith [le_abs_self support]
  have hinv : ∀ i : W.weights × DressedSourceParameter s.val b,
      ‖(packet7C3SelectedChart P i).A.symm.toContinuousLinearMap‖ ≤ I := by
    intro i
    have h := (packet7C3SelectedChart_A_norm_le P i).1
    dsimp [I]
    linarith [le_abs_self support]
  have hscale : ∀ i : W.weights × DressedSourceParameter s.val b,
      (packet7C3SelectedChart P i).shell.dStar.val ≤ S := by
    intro i
    have h := congrArg (fun a => a.val / 2) (P.chart i.1 i.2).1
    change (packet7C3SelectedChart P i).shell.dStar.val = s.val / 2 at h
    dsimp [S]
    linarith [s.property]
  obtain ⟨κ₀, c₁, cΓ, hκ₀, hc₁, hcΓ, hTree⟩ :=
    coefficientRgComplexReferencePairing_uniform_of_chart (packet7C3SelectedChart P)
      TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl) M I S hM hI hS
      hmap hinv hscale
  refine ⟨c₁, cΓ, hc₁, hcΓ, fun ρ hρ₀ => ?_⟩
  have hρ : 0 < ρ := by linarith [Real.sqrt_nonneg cΓ]
  have hreserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    intro ζ hζ
    have h1 := jetSharp_normalization_reserve ζ hζ
    have h2 : 4 * (Real.sqrt cΓ / ρ) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hρ]
      nlinarith [Real.sqrt_nonneg cΓ]
    linarith
  obtain ⟨η₀, r₀, C₀, hη₀, hr₀, hC₀, hZero⟩ := packet7W4_ordinaryBulkZero_normAt_le_uniform P ρ hρ
  obtain ⟨ηs, Rs, Cs, hηs, hRs, hCs, hSeed⟩ := selectedOrdinarySeed_normAt_le_uniform P ρ hρ
  obtain ⟨c, hc, hStep⟩ := bulk_one_normAt_le_of_step
  refine ⟨min κ₀ (min c (min η₀ ηs)), lt_min hκ₀ (lt_min hc (lt_min hη₀ hηs)), ?_⟩
  intro κ hκ hκη
  have hκ₀' : κ ≤ κ₀ := hκη.trans (min_le_left _ _)
  have hκc : κ ≤ c := hκη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκη₀ : κ ≤ η₀ := hκη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκηs : κ ≤ ηs := hκη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cR, hcR, hStep'⟩ := hStep κ hκ hκc
  obtain ⟨rz, hrz, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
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
  refine ⟨ε, min (min r₀ rz) (min Rs rs), hε,
    lt_min (lt_min hr₀ hrz) (lt_min hRs hrs), hreserve, ?_⟩
  intro i g hg hq hz1
  let G := packet7C3SelectedChart P i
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
  have hz0 : ‖z 0‖ ≤ 1 / 96 := hratio i g hg2
  have hζ0 : ‖(1 + z 0) - 1‖ ≤ 1 / 2 := by
    rw [add_sub_cancel_left]
    exact hz0.trans (by norm_num)
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have hX0 : (bulk G (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt κ ρ
      (infraredScale G.shell 0) ≤ ENNReal.ofReal (C₀ * ‖g‖) :=
    hZero i κ hκ.le hκη₀ g (mem_ball_zero_iff.mpr hg1)
  have hSd : (packet7C3SampledOrdinarySeed G (selectedOrdinaryUVEndpoint P i g) (1 + z 0)).normAt κ ρ
      (infraredScale G.shell 0) ≤ ENNReal.ofReal (Cs * ‖g‖) := by
    obtain ⟨_, hS'⟩ := hSeed i g hg3 _ hζ0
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
    obtain ⟨T⟩ := hTree i (z k) hzk k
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

/-- **Exact momentum support of `bulk` at shell one, from the depth-one ratio bound, uniformly in the chart.** For
members with `s.val ≤ S` (the restriction of `selectedOrdinaryUVSeed_exactMomentumSupport`, with
`S` depending only on the support constant) there are a quartic guard `ε` and a coupling radius
`r`, both before the chart, such that for every chart, every coupling of modulus below `r` whose
first-shell quartic is at most `ε` and whose first-shell ratio is at most `1 / 96` the actual input
`bulk` of the selected endpoint has exact momentum support on the plateau of depth one. The
first-shell ratio bound is a hypothesis; the quartic guard is the `k = 1` conjunct of `Prefix`. -/
theorem bulk_exactMomentumSupport_one_of_ratioOne_uniform (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b), ∀ g ∈ Metric.ball (0 : ℂ) r,
          ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 1‖ ≤ 1 / 96 →
          (bulk (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z) g
            1).ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart P i) 1) := by
  obtain ⟨S, hS, H⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  refine ⟨S, hS, ?_⟩
  intro W s b P hsS
  obtain ⟨η, R, C, hη, hR, hC, Hi⟩ := H W s b P hsS
  obtain ⟨c₁, cΓ, hc₁, hcΓ, HM⟩ := packet7W4_bulkOne_shellBounds_uniform P
  have hρ : 0 < 16 * Real.sqrt cΓ + 1 := by positivity
  obtain ⟨η', hη', HM'⟩ := HM (16 * Real.sqrt cΓ + 1) le_rfl
  obtain ⟨ε, r, hε, hr, hreserve, HM''⟩ := HM' η' hη' le_rfl
  refine ⟨ε, min r R, hε, lt_min hr hR, ?_⟩
  intro i g hg hq hz1
  have hgr : g ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (min_le_left _ _) hg
  have hgR : ‖g‖ ≤ R := (mem_ball_zero_iff.mp hg).le.trans (min_le_right _ _)
  obtain ⟨x, hx, hsmall, hz, hSh, hV⟩ := HM'' i g hgr hq hz1
  have hI := (Hi i g hgR).2.2.1
  exact bulk_exactMomentumSupport_one_of_shellBounds (packet7C3SelectedChart P i)
    (fun z => selectedOrdinaryUVEndpoint P i z) g hη' hρ hx hsmall hI hz hz1 hreserve hSh hV

end TiltedIsing.Impl.Reference.Packet7R1
