-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeDivisorReflection
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.C3QuarticLocalUniform
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.SelectedCarryHalfRate
import Mathlib.Tactic

/-! # The all-depth comparison from kinetic limits and finite-period bounds -/

public section

open Metric Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- A fixed-depth bound for the holomorphic finite-period kinetic probes
upgrades pointwise volume convergence to holomorphy of the native divisor. -/
theorem nativeDivisor_differentiableOn_of_boundedKineticTests
    (D : AdaptedInfraredCutoffData) (j : ℕ) {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M) :
    let c := packet7InitialRadius D
    let V (g : ℂ) := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let K (L : ℝ) (g : ℂ) := nativeKineticTestTwo c L (V g j L)
    (∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (K L) (ball 0 d) ∧
      ∀ g ∈ ball (0 : ℂ) d, ‖K L g‖ ≤ M) →
    (∀ g ∈ ball (0 : ℂ) d, ∃ k, Tendsto (fun L => K L g) atTop (𝓝 k)) →
    DifferentiableOn ℂ (fun g => nativeDivisor D g j) (ball 0 (d/2)) := by
  intro c V K hFinite hLimits
  let J (g : ℂ) := limUnder atTop (fun L => K L g)
  have hJ : ∀ g ∈ ball (0 : ℂ) d, Tendsto (fun L => K L g) atTop (𝓝 (J g)) := by
    intro g hg
    obtain ⟨k, hk⟩ := hLimits g hg
    simpa only [J, hk.limUnder_eq] using hk
  have hDiff := (packet7C3_tendstoLocallyUniformlyOn_halfBall_of_bounded hd hM hFinite hJ).differentiableOn
    (hFinite.mono fun _ h => h.1.mono (ball_subset_ball (half_le_self hd.le))) isOpen_ball
  have hone : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 (d/2)) := differentiableOn_const (1 : ℂ)
  have h := hone.add (hDiff.neg.div_const ((packet7C3Parameters D).sqrtDisc : ℂ))
  have hEq (g : ℂ) : nativeDivisor D g j = 1 + (-J g) / ((packet7C3Parameters D).sqrtDisc : ℂ) := by
    simp only [nativeDivisor, scalarRatio, limitLocalValues, J, K, nativeKineticTestTwo_eq_grad]
    rfl
  exact h.congr (fun g _ => hEq g)

/-- The exact carry comparison used by the signed-lag export follows on
the half disc from the quantitative estimates and the actual kinetic probes. -/
theorem nativeAllDepthComparison_of_boundedKineticTests
    (D : AdaptedInfraredCutoffData) {d A : ℝ} (hd : 0 < d) :
    let c := packet7InitialRadius D
    let V (g : ℂ) := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let K (j : ℕ) (L : ℝ) (g : ℂ) := nativeKineticTestTwo c L (V g j L)
    (∀ j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (K j L) (ball 0 d) ∧
      ∀ g ∈ ball (0 : ℂ) d, ‖K j L g‖ ≤ M) →
    (∀ j g, g ∈ ball (0 : ℂ) d → ∃ k, Tendsto (fun L => K j L g) atTop (𝓝 k)) →
    (∀ j g, g ∈ ball (0 : ℂ) d →
      ‖nativeDivisor D g j - 1‖ < 1 ∧
      ‖nativeCarry D j g - 1‖ ≤ A * ‖g‖ ∧
      ‖nativeCarry D (j+1) g - nativeCarry D j g‖ ≤ A * ‖g‖ * decay (1/2)^j) →
    (∀ g : ℝ, |g| < d/2 → ∀ j, (nativeDivisor D g j).im = 0 ∧
      ‖nativeDivisor D g j - 1‖ < 1) ∧
    (∀ j, DifferentiableOn ℂ (nativeCarry D j) (ball 0 (d/2))) ∧
    ∀ j g, g ∈ ball (0 : ℂ) (d/2) →
      ‖nativeCarry D j g - 1‖ ≤ A * ‖g‖ ∧
      ‖nativeCarry D (j+1) g - nativeCarry D j g‖ ≤ A * ‖g‖ * decay (1/2)^j := by
  intro c V K hFinite hLimits hBound
  have hsub : ball (0 : ℂ) (d/2) ⊆ ball 0 d := ball_subset_ball (half_le_self hd.le)
  have hDiff j : DifferentiableOn ℂ (fun g => nativeDivisor D g j) (ball 0 (d/2)) := by
    obtain ⟨M, hM, h⟩ := hFinite j
    exact nativeDivisor_differentiableOn_of_boundedKineticTests D j hd hM h (hLimits j)
  refine ⟨?_, ?_, fun j g hg => (hBound j g (hsub hg)).2⟩
  · intro g hg j
    have hg' : (g : ℂ) ∈ ball (0 : ℂ) (d/2) := by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact hg
    refine ⟨nativeDivisor_im_eq_zero_on_disc_of_kinetic_limits D j (half_pos hd) (hDiff j) ?_ g hg,
      (hBound j g (hsub hg')).1⟩
    filter_upwards [ball_mem_nhds (0 : ℝ) hd] with x hx k _
    have hx' : (x : ℂ) ∈ ball (0 : ℂ) d := by
      simpa only [mem_ball_zero_iff, Complex.norm_real] using hx
    simpa only [K, V, c, nativeKineticTestTwo_eq_grad] using hLimits k x hx'
  · intro j
    exact (hDiff (j+1)).inv (fun g hg => ne_zero_of_norm_sub_one_lt_one (hBound (j+1) g (hsub hg)).1)

/-- On selected charts the endpoint comparison and bounded finite-period
kinetic probes supply the carry comparison on one common smaller disc. -/
theorem selectedNativeAllDepthComparison_of_scalarEndpoint_and_boundedKineticTests
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (d F Q H : ℝ), 0 < d → 0 ≤ F → 0 ≤ Q → 0 ≤ H →
        let D := packet7C3SelectedChart P
        let K i (j : ℕ) (L : ℝ) (g : ℂ) := nativeKineticTestTwo (packet7InitialRadius (D i)) L
          (gmt20NativePotential (packet7C3Parameters (D i)) packet7C3UVProfile
            (packet7InitialRadius (D i)) packet7Gaussian g j L)
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖nativeStepRatio (D i) g j‖ ≤ H * ‖g‖) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖packet7C3ComplexQuartic (D i) j g‖ ≤ Q * ‖g‖) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖packet7C3ComplexQuartic (D i) (j+1) g -
          packet7C3ComplexQuartic (D i) j g‖ ≤ Q * ‖g‖ * decay (1/2)^j) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖nativeStepRatio (D i) g (j+1) -
          criticalComplexPrefixScalar (D i) j
            (fun k => packet7C3ComplexQuartic (D i) k.val g, fun k => nativeStepRatio (D i) g k.val)‖ ≤
              F * ‖g‖ * decay (3/4)^j) →
        (∀ i j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (K i j L) (ball 0 d) ∧
          ∀ g ∈ ball (0 : ℂ) d, ‖K i j L g‖ ≤ M) →
        (∀ i j g, g ∈ ball (0 : ℂ) d → ∃ k, Tendsto (fun L => K i j L g) atTop (𝓝 k)) →
        ∃ δ A : ℝ, 0 < δ ∧ δ ≤ d ∧ 0 < A ∧ ∀ i,
          (∀ g : ℝ, |g| < δ → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
            ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
          (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 δ)) ∧
          ∀ j g, g ∈ ball (0 : ℂ) δ →
            ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
            ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j := by
  obtain ⟨S, hS, hQnt⟩ := selectedNativeCarry_halfRate_of_scalarEndpoint support hsupport
  refine ⟨S, hS, ?_⟩
  intro W b s P hcap d F Q H hd hF hQ hH D K hz hq hInc hEndpoint hFinite hLimit
  obtain ⟨r, A, hr, hrd, hA, hCarry⟩ := hQnt P hcap d F Q H hd hF hQ hH hz hq hInc hEndpoint
  have hSub : ball (0 : ℂ) r ⊆ ball 0 d := ball_subset_ball hrd
  refine ⟨r/2, A, half_pos hr, (half_le_self hr.le).trans hrd, hA, fun i => ?_⟩
  exact nativeAllDepthComparison_of_boundedKineticTests (D i) hr
    (fun j => by
      obtain ⟨M, hM, h⟩ := hFinite i j
      exact ⟨M, hM, h.mono fun _ hL => ⟨hL.1.mono hSub, fun g hg => hL.2 g (hSub hg)⟩⟩)
    (fun j g hg => hLimit i j g (hSub hg)) (fun j g hg => hCarry i g hg j)

end TiltedIsing.Impl.Reference.Packet7R1
