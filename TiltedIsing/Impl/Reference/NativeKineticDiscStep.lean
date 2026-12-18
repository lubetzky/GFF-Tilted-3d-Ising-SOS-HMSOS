-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeKineticHolomorphy
import TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy
import TiltedIsing.Impl.Reference.C3QuarticLocalUniform
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Fixed-disc holomorphy for the kinetic induction -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On an open disc each coupling can be surrounded by a smaller disc.
Applying the local uniform convergence estimate there gives holomorphy of
the native divisor on the entire original disc. -/
theorem nativeDivisor_differentiableOn_ball_of_boundedKineticTests
    (D : AdaptedInfraredCutoffData) (j : ℕ) {d M : ℝ} (hM : 0 ≤ M) :
    let c := packet7InitialRadius D
    let V (g : ℂ) := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let K (L : ℝ) (g : ℂ) := nativeKineticTestTwo c L (V g j L)
    (∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (K L) (ball 0 d) ∧
      ∀ g ∈ ball (0 : ℂ) d, ‖K L g‖ ≤ M) →
    (∀ g ∈ ball (0 : ℂ) d, ∃ k, Tendsto (fun L => K L g) atTop (𝓝 k)) →
    DifferentiableOn ℂ (fun g => nativeDivisor D g j) (ball 0 d) := by
  intro c V K hFinite hLimits g hg
  let J (t : ℂ) := limUnder atTop (fun L => K L t)
  let r := d - ‖g‖
  have hr : 0 < r := sub_pos.mpr (mem_ball_zero_iff.mp hg)
  have hSub (u : ℂ) (hu : u ∈ ball 0 r) : g + u ∈ ball 0 d := by
    rw [mem_ball_zero_iff] at hu ⊢
    exact (norm_add_le g u).trans_lt (by dsimp [r] at hu; linarith)
  let F (L : ℝ) (u : ℂ) := K L (g + u)
  let f (u : ℂ) := J (g + u)
  have hF : ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (F L) (ball 0 r) ∧
      ∀ u ∈ ball (0 : ℂ) r, ‖F L u‖ ≤ M := by
    refine hFinite.mono fun L hL => ⟨?_, fun u hu => hL.2 _ (hSub u hu)⟩
    have hAdd : DifferentiableOn ℂ (fun u : ℂ => g + u) (ball 0 r) :=
      (differentiableOn_const (c := g)).add differentiableOn_id
    exact hL.1.comp hAdd hSub
  have hf : ∀ u ∈ ball (0 : ℂ) r, Tendsto (fun L => F L u) atTop (𝓝 (f u)) := by
    intro u hu
    obtain ⟨k, hk⟩ := hLimits (g + u) (hSub u hu)
    simpa only [f, J, hk.limUnder_eq] using hk
  have hDiff := (packet7C3_tendstoLocallyUniformlyOn_halfBall_of_bounded hr hM hF hf).differentiableOn
    (hF.mono fun _ h => h.1.mono (ball_subset_ball (half_le_self hr.le))) isOpen_ball
  have hf₀ := hDiff.differentiableAt (ball_mem_nhds (0 : ℂ) (half_pos hr))
  have hJ : DifferentiableAt ℂ J g := by
    have hShift : DifferentiableAt ℂ (fun t : ℂ => t - g) g :=
      differentiableAt_id.sub_const g
    have hf' : DifferentiableAt ℂ f (g - g) := by simpa only [sub_self] using hf₀
    have h := hf'.comp (f := fun t : ℂ => t - g) g hShift
    convert h using 1
    funext t
    dsimp only [Function.comp_apply, f]
    congr 1
    ring
  have hEq (t : ℂ) : nativeDivisor D t j = 1 + (-J t) / ((packet7C3Parameters D).sqrtDisc : ℂ) := by
    simp only [nativeDivisor, scalarRatio, limitLocalValues, J, K, nativeKineticTestTwo_eq_grad]
    rfl
  have h := (differentiableAt_const (c := (1 : ℂ))).add
    (hJ.neg.div_const ((packet7C3Parameters D).sqrtDisc : ℂ))
  exact h.differentiableWithinAt.congr (fun t _ => hEq t) (hEq g)

/-- The finite-period analytic step uses the actual incoming ratio and
Wick vacuum. Smallness of the ratio clears both field and cutoff denominators. -/
theorem nativePotential_succ_analyticAt_of_receivingVacuum
    (D : AdaptedInfraredCutoffData) (L : ℝ) (j : ℕ) {g : ℂ} :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V (j : ℕ) (t : ℂ) := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian t j L
    (∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => l (V j t)) g) →
    AnalyticAt ℂ (fun t => nativeStepRatio D t j) g →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    nativeReceivingVacuum D g L j ≠ 0 →
    ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => l (V (j+1) t)) g := by
  intro c P V hV hz hSmall hVac l
  let z (t : ℂ) := nativeStepRatio D t j
  have hField : 1 + z g ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left]
    exact hSmall.trans_lt (by norm_num)
  have hCov (q : ℝ × ℝ) : 1 + z g * (P.irCutoff c j q : ℂ) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (P.irCutoff_mem c j q).1]
    exact (mul_le_mul hSmall (P.irCutoff_mem c j q).2 (P.irCutoff_mem c j q).1
      (by norm_num)).trans_lt (by norm_num)
  exact packet7C3Shell_readout_analyticAt_of_guards P c L j hV hz hField hCov hVac l

/-- If the finite-period vacuum and kinetic bounds hold on one disc, the
native finite-volume potentials and plane ratios are holomorphic on that
disc at every fixed depth. The period threshold can depend on the depth. -/
theorem nativeKinetic_holomorphy_of_uniformVacua_and_bounds
    (D : AdaptedInfraredCutoffData) (d : ℝ) :
    let c := packet7InitialRadius D
    let V (j : ℕ) (L : ℝ) (g : ℂ) := gmt20NativePotential (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g j L
    let K j L g := nativeKineticTestTwo c L (V j L g)
    (∀ᶠ L : ℝ in atTop, ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => l (V 0 L g)) (ball 0 d)) →
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, nativeReceivingVacuum D g L j ≠ 0) →
    (∀ j g, g ∈ ball (0 : ℂ) d → ‖nativeStepRatio D g j‖ ≤ 1/2) →
    (∀ j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ‖K j L g‖ ≤ M) →
    (∀ j g, g ∈ ball (0 : ℂ) d → ∃ k, Tendsto (fun L => K j L g) atTop (𝓝 k)) →
    ∀ j, (∀ᶠ L : ℝ in atTop, ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => l (V j L g)) (ball 0 d)) ∧
      AnalyticOnNhd ℂ (fun g => nativeStepRatio D g j) (ball 0 d) := by
  intro c V K hBase hVac hSmall hBounds hLimits
  have hRatio (j : ℕ) (hV : ∀ᶠ L : ℝ in atTop, ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => l (V j L g)) (ball 0 d)) :
      AnalyticOnNhd ℂ (fun g => nativeStepRatio D g j) (ball 0 d) := by
    obtain ⟨M, hM, hB⟩ := hBounds j
    have hFinite : ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (K j L) (ball 0 d) ∧
        ∀ g ∈ ball (0 : ℂ) d, ‖K j L g‖ ≤ M := by
      filter_upwards [hV, hB] with L hVL hBL
      exact ⟨(hVL (nativeKineticTestTwo c L)).differentiableOn, hBL⟩
    have hDiv := nativeDivisor_differentiableOn_ball_of_boundedKineticTests D j hM hFinite (hLimits j)
    have hDiff : DifferentiableOn ℂ (fun g => nativeStepRatio D g j) (ball 0 d) := by
      refine (hDiv.sub_const 1).congr ?_
      intro g hg
      simp only [nativeDivisor, nativeStepRatio, add_sub_cancel_left]
    exact fun g hg => hDiff.analyticAt (isOpen_ball.mem_nhds hg)
  intro j
  induction j with
  | zero => exact ⟨hBase, hRatio 0 hBase⟩
  | succ j ih =>
    have hStep : ∀ᶠ L : ℝ in atTop, ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
        AnalyticOnNhd ℂ (fun g => l (V (j+1) L g)) (ball 0 d) := by
      filter_upwards [ih.1, hVac j] with L hL hVL l g hg
      exact nativePotential_succ_analyticAt_of_receivingVacuum D L j
        (fun read => hL read g hg) (ih.2 g hg) (hSmall j g hg) (hVL g hg) l
    exact ⟨hStep, hRatio (j+1) hStep⟩

end TiltedIsing.Impl.Reference.Packet7R1
