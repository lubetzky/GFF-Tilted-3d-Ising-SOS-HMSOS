-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedSeedNormBound
public import TiltedIsing.Impl.Reference.W4MarkedPlaneMassUniform
public import TiltedIsing.Impl.Reference.W4UniformChartBounds
public import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import Mathlib.Tactic

/-! # A member-uniform raw marked seed norm cap

The compact Gaussian-width interval, the common shell scale and discriminant floor, and the
position bounds of the selected charts make the shell-zero raw marked seed cap uniform in the
chart index of one member. -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

private structure Packet7W1MarkedOrdersMassBoundAt
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (κBase a Cm : ℝ) (u : ℂ) : Prop where
  massBound : (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
    ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
      ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
          (markedUVOrders G w f hf.1 β (r+1)).variation
    else 0) ≤ ENNReal.ofReal (Cm * ‖u‖)

/-- The marked sampler row estimate with constants exposed uniformly over all adapted charts.
The polynomial factor converting the exponential row into the Steiner weight uses the physical
scale `σ`; the kernel row itself is the common circular Gevrey estimate. -/
private theorem markedUV_f54Sampler_steinerRow_uniform
    (G : AdaptedInfraredCutoffData) (CS cS : ℝ)
    (hCS : 0 < CS) (hcS : 0 < cS)
    (hCirc : ∀ (s d : ℝ), 0 ≤ s → s ≤ d → 0 < d → d ≤ Real.pi / 2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ cS → ∀ z : ℝ × ℝ,
        (∑' y : ℤ × ℤ,
          ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
            (z - rgIntegerDisplacement y)‖ₑ *
            ENNReal.ofReal (Real.exp (κ * Real.sqrt
              (s * ‖z - rgIntegerDisplacement y‖)))) ≤ ENNReal.ofReal CS)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hκS : κ ≤ cS * Real.sqrt (infraredScale G.shell 0) / 4) :
    ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤
      ENNReal.ofReal ((2 + 48 /
        (cS * Real.sqrt (infraredScale G.shell 0) / 2) ^ 4) * CS) := by
  intro x
  let s₀ := infraredScale G.shell 0
  let d := jetEnlargedSamplingRadius G 0
  have hs₀ : 0 < s₀ := div_pos G.shell.dStar.property (by positivity)
  obtain ⟨hd, hvalid⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0
  have hsd : s₀ ≤ d := by
    dsimp [d, jetEnlargedSamplingRadius]
    have h := mul_le_mul_of_nonneg_right
      (le_max_left (1 : ℝ) ‖jetAdaptedMomentumInverse G‖)
      (show 0 ≤ 2 * s₀ by positivity)
    dsimp [s₀] at h ⊢
    linarith
  have hdpi : d ≤ Real.pi / 2 := by linarith
  let β := cS * Real.sqrt s₀ / 2
  let A := 2 + 48 / β ^ 4
  have hβ : 0 < β := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hweight (z : ℤ × ℤ) :
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) ≤
        ENNReal.ofReal A * ENNReal.ofReal
          (Real.exp (cS * Real.sqrt (s₀ * ‖x - rgIntegerDisplacement z‖))) := by
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    let r := ‖x - rgIntegerDisplacement z‖
    let u := Real.sqrt r
    have hr : 0 ≤ r := norm_nonneg _
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hur : u ^ 2 = r := Real.sq_sqrt hr
    have hscale : Real.sqrt (s₀ * r) = Real.sqrt s₀ * u := by
      rw [Real.sqrt_mul hs₀.le]
    have hκu : 2 * κ * u ≤ β * u := by
      apply mul_le_mul_of_nonneg_right _ hu
      dsimp [β]
      nlinarith
    unfold referenceUV_steinerEdgeWeight
    rw [dist_eq_norm]
    change (1 + r) ^ 2 * Real.exp (2 * κ * Real.sqrt r) ≤
      A * Real.exp (cS * Real.sqrt (s₀ * r))
    rw [← hur, Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
    have hsquare : Real.sqrt (s₀ * u ^ 2) = Real.sqrt s₀ * u := by
      rw [Real.sqrt_mul hs₀.le, Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
    rw [hsquare]
    change (1 + u ^ 2) ^ 2 * Real.exp (2 * κ * u) ≤
      A * Real.exp (cS * (Real.sqrt s₀ * u))
    calc
      _ ≤ (A * Real.exp (β * u)) * Real.exp (β * u) := by
        exact mul_le_mul (referenceTorus_sq_one_add_sq_le_exp β hβ u hu)
          (Real.exp_le_exp.mpr hκu) (by positivity) (by positivity)
      _ = A * Real.exp (cS * (Real.sqrt s₀ * u)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [β]
        ring
  have hrow := hCirc s₀ d hs₀.le hsd hd hdpi cS (le_of_lt hcS) le_rfl x
  have hkernel (z : ℤ × ℤ) :
      (jetF54SamplingKernel G).kernel G.shell 0 (x - rgIntegerDisplacement z) =
        shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (x - rgIntegerDisplacement z) := rfl
  calc
    _ ≤ ∑' z : ℤ × ℤ, ENNReal.ofReal A *
        (‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (cS * Real.sqrt
            (s₀ * ‖x - rgIntegerDisplacement z‖)))) := by
      apply ENNReal.tsum_le_tsum
      intro z
      rw [hkernel z]
      calc
        _ ≤ (ENNReal.ofReal A * ENNReal.ofReal
            (Real.exp (cS * Real.sqrt (s₀ * ‖x - rgIntegerDisplacement z‖)))) *
            ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
              (x - rgIntegerDisplacement z)‖ₑ :=
          mul_le_mul' (hweight z) le_rfl
        _ = _ := by ac_rfl
    _ = ENNReal.ofReal A * ∑' z : ℤ × ℤ,
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (cS * Real.sqrt
            (s₀ * ‖x - rgIntegerDisplacement z‖))) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal CS := by
      apply mul_le_mul' le_rfl
      change (∑' z : ℤ × ℤ,
        ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (x - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (cS * Real.sqrt
            (s₀ * ‖x - rgIntegerDisplacement z‖)))) ≤ ENNReal.ofReal CS
      exact hrow
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]

private theorem markedUVRaw_selectedEquiv_norm_le
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (σ : ℝ) (hσ : 0 < σ)
    (hSigma : σ = s.val / 2) (L : ℝ) (hL : 1 ≤ L)
    (hLratio : 4 * support / σ ≤ L) :
    ‖((nativeUVC3PositionEquiv (packet7C3Parameters (packet7C3SelectedChart P i))
      (packet7InitialRadius (packet7C3SelectedChart P i) / 2)
      (packet7C3PositionScale_pos (packet7C3SelectedChart P i))).symm).toContinuousLinearMap‖ ≤ L := by
  let G := packet7C3SelectedChart P i
  let s₀ := packet7InitialRadius G / 2
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) s₀
    (packet7C3PositionScale_pos G)).symm
  have hscale : infraredScale G.shell 0 = σ := by
    rw [packet7W4_selectedChart_infraredScale_zero P i]
    exact hSigma.symm
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one hL)
  intro x
  have hscaled : packet7C3ScaledPhysicalPosition G x = infraredScale G.shell 0 • e x := rfl
  have hpos := packet7W4_selectedChart_position_norm_le P i
  have hx : ‖packet7C3ScaledPhysicalPosition G x‖ ≤ (4 * support) * ‖x‖ :=
    (packet7C3ScaledPhysicalPosition G).toContinuousLinearMap.le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right hpos (norm_nonneg _))
  have hsx : ‖σ • e x‖ = σ * ‖e x‖ := by rw [norm_smul, Real.norm_of_nonneg hσ.le]
  rw [hscaled, hscale, hsx] at hx
  have hquot : ‖e x‖ ≤ (4 * support / σ) * ‖x‖ := by
    calc
      ‖e x‖ ≤ ((4 * support) * ‖x‖) / σ :=
        (le_div_iff₀ hσ).2 (by simpa [mul_comm] using hx)
      _ = (4 * support / σ) * ‖x‖ := by field_simp [hσ.ne']
  exact hquot.trans (mul_le_mul_of_nonneg_right hLratio (norm_nonneg _))

private theorem markedUVRaw_selectedChart_geometry
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (σ : ℝ) (hσ : 0 < σ)
    (hSigma : σ = s.val / 2) (lo : ℝ) (hlo : 0 < lo)
    (hloDef : lo = s.val / (4 * (1 + b * s.val))) (Kwidth : Set ℝ)
    (hKwidth : Kwidth = Icc lo (1 / 2)) (L : ℝ) (hL : 1 ≤ L)
    (hLratio : 4 * support / σ ≤ L) (d : ℝ) (hd : 0 < d)
    (g : ℂ) (hg : g ∈ ball (0 : ℂ) (d * s.val ^ 2)) :
    packet7InitialRadius (packet7C3SelectedChart P i) / 2 ∈ Kwidth ∧
    0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 ∧
    infraredScale (packet7C3SelectedChart P i).shell 0 = σ ∧
    s.val ^ 2 ≤ (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant ∧
    0 < (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant ∧
    ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ ≤ d ∧
    ‖((nativeUVC3PositionEquiv (packet7C3Parameters (packet7C3SelectedChart P i))
      (packet7InitialRadius (packet7C3SelectedChart P i) / 2)
      (packet7C3PositionScale_pos (packet7C3SelectedChart P i))).symm).toContinuousLinearMap‖ ≤ L := by
  let G := packet7C3SelectedChart P i
  let s₀ := packet7InitialRadius G / 2
  have hs₀mem : s₀ ∈ Kwidth := by
    rw [hKwidth]
    simpa only [s₀, hloDef] using (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hs₀memIcc : s₀ ∈ Icc lo (1 / 2) := by rw [← hKwidth]; exact hs₀mem
  have hs₀ : 0 < s₀ := hlo.trans_le hs₀memIcc.1
  have hscale : infraredScale G.shell 0 = σ := by
    rw [packet7W4_selectedChart_infraredScale_zero P i]
    exact hSigma.symm
  have hdisc : s.val ^ 2 ≤ (packet7C3Parameters G).discriminant :=
    packet7W4_selectedChart_discriminant_ge P i
  have hdiscPos : 0 < (packet7C3Parameters G).discriminant :=
    (pow_pos s.property 2).trans_le hdisc
  have hu : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ d := by
    have hgn : ‖g‖ < d * s.val ^ 2 := mem_ball_zero_iff.mp hg
    rw [norm_div, Complex.norm_of_nonneg hdiscPos.le, div_le_iff₀ hdiscPos]
    exact hgn.le.trans (mul_le_mul_of_nonneg_left hdisc hd.le)
  refine ⟨hs₀mem, hs₀, hscale, hdisc, hdiscPos, hu, ?_⟩
  exact markedUVRaw_selectedEquiv_norm_le P i σ hσ hSigma L hL hLratio

private theorem markedUVRaw_bareComponent_normAt_le
    (G : AdaptedInfraredCutoffData) (bare : MarkedMeasures)
    (Kbare : ℝ≥0∞) (κBase : ℝ)
    (hbare : ∀ f β, IsFiniteMeasure (bare f β).variation ∧
      ∀ᵐ x ∂(bare f β).variation, x (.inr 0) = 0)
    (hbmass : ∀ f β, ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
      (bare f β).variation ≤ if f = 2 then Kbare else 0)
    (κSt κ σ ρ L : ℝ) (hκSt : 0 ≤ κSt) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hL : 1 ≤ L)
    (hLchart : ‖((nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm).toContinuousLinearMap‖ ≤ L)
    (hExp : Real.sqrt L * κSt ≤ κBase) (hJet : κ * Real.sqrt σ ≤ 2 * κSt)
    (B0 : ℝ) (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κSt x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal B0)
    :
    (markedUVRead G bare).normAt κ ρ σ ≤
      ENNReal.ofReal (ρ ^ (0 + 2) * σ ^ ((((0 : ℕ) : ℝ) + 2) / 2 - 2)) *
        (‖(packet7C3SeedPhysicalFactor G (0 + 1 + 1) : ℂ)‖ₑ *
          (ENNReal.ofReal B0 ^ (0 + 1 + 2) * ENNReal.ofReal (L ^ 2) *
            ((Fintype.card (Fin (0 + 1 + 1) → Bool × Bool) : ℝ≥0∞) * Kbare))) := by
  exact markedUVRead_normAt_le_of_degreeTwo G bare (fun f β => (hbare f β).1)
    (fun f β => (hbare f β).2) κSt κBase κ σ ρ L hκSt hκ hσ hL hLchart
    hExp hJet (ENNReal.ofReal B0) ENNReal.ofReal_ne_top hrow Kbare
    hbmass

private theorem markedUVRaw_addComponent_normAt_le
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (κ ρ σ : ℝ)
    (bare : MarkedMeasures) (hdecomp : markedUVRaw G g w =
      (markedUVRead G bare).add (JetKernel.tsum fun r : ℕ => markedUVRead G
        (markedUVOrderMeasures G w (g / ((packet7C3Parameters G).discriminant : ℂ)) r)))
    (Bare Ordinary : ℝ≥0∞) (Cm M : ℝ)
    (hbare : (markedUVRead G bare).normAt κ ρ σ ≤ Bare)
    (horders : (∑' r : ℕ, (markedUVRead G
      (markedUVOrderMeasures G w (g / ((packet7C3Parameters G).discriminant : ℂ)) r)).normAt
        κ ρ σ) ≤ Ordinary * ENNReal.ofReal (Cm *
          ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖))
    (hbudget : Bare + Ordinary * ENNReal.ofReal (Cm *
      ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) ≤ ENNReal.ofReal M)
    (hσ : 0 ≤ σ) :
    (markedUVRaw G g w).normAt κ ρ σ ≤ ENNReal.ofReal M := by
  rw [hdecomp]
  exact (JetKernel.add_normAt_le _ _ κ ρ σ hσ).trans
    ((add_le_add hbare ((JetKernel.tsum_normAt_le _ κ ρ σ).trans horders)).trans hbudget)

private theorem markedUVRaw_normAt_bound_uniform_combine
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (g : ℂ)
    (κ ρ σ κSt κBase : ℝ) (hκ : 0 ≤ κ) (hκSt : 0 ≤ κSt)
    (hσ : 0 < σ) (L : ℝ) (hL : 1 ≤ L)
    (hLchart : ‖((nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm).toContinuousLinearMap‖ ≤ L)
    (hExp : Real.sqrt L * κSt ≤ κBase)
    (hJet : κ * Real.sqrt σ ≤ 2 * κSt)
    (hJetG : κ * Real.sqrt (infraredScale G.shell 0) ≤ 2 * κSt)
    (B0 a Cm d : ℝ) (hB0 : 0 ≤ B0) (hρ : 0 < ρ) (hCm : 0 < Cm)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κSt x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal B0)
    (s₀ : ℝ) (hs₀eq : s₀ = packet7InitialRadius G / 2)
    (hs₀ : 0 < s₀) (hs₀le : s₀ ≤ 1 / 2) (lo : ℝ) (hlo : 0 < lo)
    (hwidth : lo ≤ s₀) (haWidth : ρ * σ * B0 / lo ≤ a)
    (hu : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ d)
    (hMass : Packet7W1MarkedOrdersMassBoundAt G w κBase a Cm
      (g / ((packet7C3Parameters G).discriminant : ℂ)))
    (src Bare Ordinary : ℝ≥0∞) (M : ℝ)
    (hSourceNorm : ‖markedUVSeedSourceFactor G‖ₑ = src)
    (hsrc : src ≠ ⊤) (hBare : Bare ≠ ⊤) (hOrdinary : Ordinary ≠ ⊤)
    (hOrdinaryMass : Ordinary * ENNReal.ofReal (Cm * d) ≠ ⊤)
    (hBareDef : Bare = ENNReal.ofReal (ρ ^ 2 * σ ^ (((2 : ℝ) / 2) - 2)) *
      (‖(σ : ℂ)‖ₑ * (ENNReal.ofReal B0 ^ 3 * ENNReal.ofReal (L ^ 2) *
        ((Fintype.card (Fin (2 : ℕ) → Bool × Bool) : ℝ≥0∞) *
          (src * referencePlanar_steinerWeight κBase
            (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ))))))
    (hOrdinaryDef : Ordinary = ENNReal.ofReal (B0 * (1 / 2) ^ 2 / σ ^ 2) *
      ENNReal.ofReal (L ^ 2) * src)
    (hMDef : M = Bare.toReal + (Ordinary * ENNReal.ofReal (Cm * d)).toReal)
    (hscale : infraredScale G.shell 0 = σ)
    (haG : ρ * infraredScale G.shell 0 * B0 / (packet7InitialRadius G / 2) ≤ a) :
    (markedUVRaw G g w).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal M := by
  obtain ⟨bare, hbare, hbmass, heq⟩ := markedUVRaw_decomp G g w
  rw [hscale]
  let Kbare : ℝ≥0∞ := src * referencePlanar_steinerWeight κBase
    (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
  have hKbare : Kbare ≠ ⊤ := by
    dsimp [Kbare]
    exact ENNReal.mul_ne_top hsrc ENNReal.ofReal_ne_top
  let T0 : ℝ≥0∞ := ENNReal.ofReal (ρ ^ (0 + 2) * σ ^ ((((0 : ℕ) : ℝ) + 2) / 2 - 2)) *
    (‖(packet7C3SeedPhysicalFactor G (0 + 1 + 1) : ℂ)‖ₑ *
      (ENNReal.ofReal B0 ^ (0 + 1 + 2) * ENNReal.ofReal (L ^ 2) *
        ((Fintype.card (Fin (0 + 1 + 1) → Bool × Bool) : ℝ≥0∞) * Kbare)))
  let Ko : ℝ≥0∞ := ENNReal.ofReal (B0 * s₀ ^ 2 / σ ^ 2) *
    ENNReal.ofReal (L ^ 2) * ‖markedUVSeedSourceFactor G‖ₑ
  have hT0 : T0 ≠ ⊤ := by
    dsimp [T0]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top enorm_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top (by simp) hKbare)))
  have hKo : Ko ≠ ⊤ := by
    dsimp [Ko]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      enorm_ne_top
  have hKoBound : Ko ≤ Ordinary := by
    rw [hOrdinaryDef]
    dsimp only [Ko]
    have hfactor : B0 * s₀ ^ 2 / σ ^ 2 ≤ B0 * (1 / 2) ^ 2 / σ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg σ)
      have hsquare : s₀ ^ 2 ≤ (1 / 2) ^ 2 := by
        calc
          s₀ ^ 2 = s₀ * s₀ := by ring
          _ ≤ s₀ * (1 / 2) := mul_le_mul_of_nonneg_left hs₀le hs₀.le
          _ ≤ (1 / 2) * (1 / 2) := mul_le_mul_of_nonneg_right hs₀le (by positivity)
          _ = (1 / 2) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_left hsquare hB0
    rw [hSourceNorm]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor) le_rfl) le_rfl
  have ha : ρ * σ * B0 / s₀ ≤ a := by
    have hnum : 0 ≤ ρ * σ * B0 := by positivity
    exact (div_le_div_of_nonneg_left hnum hlo hwidth).trans haWidth
  have hbareMass : ∀ f β, ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
      (bare f β).variation ≤ if f = 2 then Kbare else 0 := by
    intro f β
    simpa only [Kbare, hSourceNorm] using hbmass κBase f β
  have hbareBoundT0 := markedUVRaw_bareComponent_normAt_le G bare Kbare κBase
    hbare hbareMass κSt κ σ ρ L hκSt hκ hσ.le hL hLchart
    hExp hJet B0 hrow
  have hordBound := markedUVOrders_normAt_tsum_le G w
    (g / ((packet7C3Parameters G).discriminant : ℂ)) κSt κBase κ ρ L B0 a Cm
    hκSt hκ hL hLchart hExp hJetG hB0 hρ.le hrow haG hMass.massBound
  have hFactorTwo : packet7C3SeedPhysicalFactor G 2 = σ := by
    rw [packet7C3SeedPhysicalFactor_two, ← packet7C3SeedScale_eq G, hscale]
  have hbareConst : T0 = Bare := by
    rw [hBareDef]
    dsimp only [T0, Kbare]
    simp only [Nat.cast_zero, zero_add, hFactorTwo]
  have hT0G : T0 ≤ Bare := le_of_eq hbareConst
  have hbareBound : (markedUVRead G bare).normAt κ ρ σ ≤ Bare := by
    rw [← hbareConst]
    exact hbareBoundT0
  have hordBoundσ : ∑' r : ℕ,
      (markedUVRead G (markedUVOrderMeasures G w
        (g / ((packet7C3Parameters G).discriminant : ℂ)) r)).normAt κ ρ σ ≤
      ENNReal.ofReal (B0 * (packet7InitialRadius G / 2) ^ 2 / σ ^ 2) *
        ENNReal.ofReal (L ^ 2) * ‖markedUVSeedSourceFactor G‖ₑ *
          ENNReal.ofReal (Cm * ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) := by
    rw [← hscale]
    exact hordBound
  have hordBoundOrdinary : (∑' r : ℕ,
      (markedUVRead G (markedUVOrderMeasures G w
        (g / ((packet7C3Parameters G).discriminant : ℂ)) r)).normAt κ ρ σ) ≤
      Ordinary * ENNReal.ofReal (Cm *
        ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) := by
    calc
      _ ≤ Ko * ENNReal.ofReal (Cm *
          ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) := by
        simpa only [Ko, hs₀eq] using hordBoundσ
      _ ≤ Ordinary * ENNReal.ofReal (Cm *
          ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) :=
        mul_le_mul' hKoBound le_rfl
  have hOrdinarySmall : Ordinary * ENNReal.ofReal (Cm *
      ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) ≤
      Ordinary * ENNReal.ofReal (Cm * d) :=
    mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu hCm.le))
  have hbudget : Bare + Ordinary * ENNReal.ofReal (Cm *
      ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ Bare + Ordinary * ENNReal.ofReal (Cm * d) := add_le_add le_rfl hOrdinarySmall
      _ = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_toReal hBare, ← ENNReal.ofReal_toReal hOrdinaryMass,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hMDef]
  exact markedUVRaw_addComponent_normAt_le G g w κ ρ σ bare heq Bare Ordinary Cm M
    hbareBound hordBoundOrdinary hbudget hσ.le

private theorem markedUVRaw_normAt_bound_uniform_chart
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support) (w : ℤˣ)
    (ρ : ℝ) (hρ : 0 < ρ) (σ : ℝ) (hσ : 0 < σ) (hSigma : σ = s.val / 2)
    (lo : ℝ) (hlo : 0 < lo)
    (hloDef : lo = s.val / (4 * (1 + b * s.val))) (Kwidth : Set ℝ)
    (hKwidth : Kwidth = Icc lo (1 / 2))
    (κm d Cm : ℝ) (hd : 0 < d) (hCm : 0 < Cm)
    (κBase : ℝ) (hκBase : κBase = κm / 2)
    (CS cS B0 : ℝ) (hB0 : 0 ≤ B0)
    (hB0eq : B0 = (2 + 48 / (cS * Real.sqrt σ / 2) ^ 4) * CS)
    (L a : ℝ) (hL : 1 ≤ L) (hLratio : 4 * support / σ ≤ L)
    (haWidth : ρ * σ * B0 / lo ≤ a)
    (src Bare Ordinary : ℝ≥0∞) (M : ℝ)
    (hSrcDef : src = ‖((σ : ℝ) : ℂ)⁻¹‖ₑ)
    (hBareDef : Bare = ENNReal.ofReal (ρ ^ 2 * σ ^ (((2 : ℝ) / 2) - 2)) *
      (‖(σ : ℂ)‖ₑ * (ENNReal.ofReal B0 ^ 3 * ENNReal.ofReal (L ^ 2) *
        ((Fintype.card (Fin (2 : ℕ) → Bool × Bool) : ℝ≥0∞) *
          (src * referencePlanar_steinerWeight κBase
            (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ))))))
    (hOrdinaryDef : Ordinary = ENNReal.ofReal (B0 * (1 / 2) ^ 2 / σ ^ 2) *
      ENNReal.ofReal (L ^ 2) * src)
    (hMDef : M = Bare.toReal + (Ordinary * ENNReal.ofReal (Cm * d)).toReal)
    (hsrc : src ≠ ⊤) (hBare : Bare ≠ ⊤) (hOrdinary : Ordinary ≠ ⊤)
    (hOrdinaryMass : Ordinary * ENNReal.ofReal (Cm * d) ≠ ⊤)
    (i : W.weights × DressedSourceParameter s.val b)
    (G : AdaptedInfraredCutoffData)
    (hG : G = packet7C3SelectedChart P i)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hκη : κ ≤ min (cS / 2) (κm / (Real.sqrt L * Real.sqrt σ)))
    (g : ℂ) (hg : g ∈ ball (0 : ℂ) (d * s.val ^ 2))
    (κSt : ℝ) (hκSt : 0 ≤ κSt) (hκStEq : κSt = κ * Real.sqrt σ / 2)
    (hrowAt : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κSt x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal B0)
    (hMassGAt : Packet7W1MarkedOrdersMassBoundAt G w κBase a Cm
      (g / ((packet7C3Parameters G).discriminant : ℂ))) :
    (markedUVRaw G g w).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal M := by
  subst G
  let G := packet7C3SelectedChart P i
  let s₀ := packet7InitialRadius G / 2
  obtain ⟨hs₀mem, hs₀, hscale, hdisc, hdiscPos, hu, hLchart⟩ :=
    markedUVRaw_selectedChart_geometry P i σ hσ hSigma lo hlo hloDef Kwidth hKwidth
      L hL hLratio d hd g hg
  have hs₀memIcc : s₀ ∈ Icc lo (1 / 2) := by rw [← hKwidth]; exact hs₀mem
  have hκS : κ ≤ cS / 2 := hκη.trans (min_le_left _ _)
  have hκm : κ * (Real.sqrt L * Real.sqrt σ) ≤ κm := by
    have h := hκη.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hrow' : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κSt x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal B0 := by
    simpa only [hκStEq] using hrowAt
  have hExp : Real.sqrt L * κSt ≤ κBase := by
    rw [hκBase, hκStEq]
    have hk : κ * (Real.sqrt L * Real.sqrt σ) ≤ κm := hκm
    nlinarith [hk]
  have hJet : κ * Real.sqrt σ ≤ 2 * κSt :=
    le_of_eq (by rw [hκStEq]; ring)
  have hJetG : κ * Real.sqrt (infraredScale G.shell 0) ≤ 2 * κSt := by
    rw [hscale]
    exact hJet
  have hSourceNorm : ‖markedUVSeedSourceFactor G‖ₑ = src := by
    unfold markedUVSeedSourceFactor
    rw [← packet7C3SeedScale_eq G, hscale]
    exact hSrcDef.symm
  have hwidth : lo ≤ s₀ := hs₀memIcc.1
  have ha : ρ * σ * B0 / s₀ ≤ a := by
    have hnum : 0 ≤ ρ * σ * B0 := by positivity
    exact (div_le_div_of_nonneg_left hnum hlo hwidth).trans haWidth
  have haG : ρ * infraredScale G.shell 0 * B0 / (packet7InitialRadius G / 2) ≤ a := by
    rw [hscale]
    simpa only [s₀] using ha
  have hMass : (∑' r : ℕ, ENNReal.ofReal
      (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖^(r+1)) *
        ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
              (markedUVOrders G w f hf.1 β (r+1)).variation
        else 0) ≤ ENNReal.ofReal (Cm *
          ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) := by
    exact hMassGAt.massBound
  exact markedUVRaw_normAt_bound_uniform_combine
    G w g κ ρ σ κSt κBase hκ hκSt hσ L hL hLchart hExp hJet hJetG B0 a Cm d
    hB0 hρ hCm hrow' s₀ rfl hs₀ hs₀memIcc.2 lo hlo hwidth haWidth hu ⟨hMass⟩
    src Bare Ordinary M hSourceNorm hsrc hBare hOrdinary
    hOrdinaryMass hBareDef hOrdinaryDef hMDef hscale haG

/-- The shell-zero marked raw seed has one coupling radius and one spatial exponent for every
chart of a selected member. The cap is the uniform version of
`markedUVRaw_normAt_bound`; it uses the member's compact width interval, discriminant floor,
common scale, two-sided chart bounds and the same unit circular profile. -/
theorem markedUVRaw_normAt_bound_uniform
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support) (w : ℤˣ)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η R M : ℝ, 0 < η ∧ 0 < R ∧ 0 ≤ M ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ η → ∀ g ∈ ball (0 : ℂ) R,
        (markedUVRaw (packet7C3SelectedChart P i) g w).normAt κ ρ
          (infraredScale (packet7C3SelectedChart P i).shell 0) ≤ ENNReal.ofReal M := by
  classical
  let σ : ℝ := s.val / 2
  have hσ : 0 < σ := by dsimp [σ]; exact half_pos s.property
  let lo : ℝ := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))
  let Kwidth : Set ℝ := Icc lo (1 / 2)
  have hKwidth : IsCompact Kwidth := isCompact_Icc
  have hKpos : Kwidth ⊆ Ioi 0 := fun _ hx => hlo.trans_le hx.1
  obtain ⟨CS, cS, hCS, hcS, hCirc⟩ := jetCircularSampling_row_bound
  let B0 : ℝ := (2 + 48 / (cS * Real.sqrt σ / 2) ^ 4) * CS
  have hB0 : 0 ≤ B0 := by positivity
  let L : ℝ := max 1 (4 * support / σ)
  have hL : 1 ≤ L := le_max_left _ _
  let a : ℝ := max 1 (ρ * σ * B0 / lo)
  have ha1 : 1 ≤ a := le_max_left _ _
  obtain ⟨κm, d, Cm, hκm, hd, hCm, hMass⟩ :=
    markedUVOrders_jointPlaneMass_degreePriced_uniform Kwidth hKwidth hKpos w a ha1
  let κBase : ℝ := κm / 2
  let κCommon : ℝ := min (cS / 2) (κm / (Real.sqrt L * Real.sqrt σ))
  have hκCommon : 0 < κCommon := lt_min (by positivity) (by positivity)
  let src : ℝ≥0∞ := ‖((σ : ℝ) : ℂ)⁻¹‖ₑ
  let Bare : ℝ≥0∞ := ENNReal.ofReal (ρ ^ 2 * σ ^ (((2 : ℝ) / 2) - 2)) *
    (‖(σ : ℂ)‖ₑ * (ENNReal.ofReal B0 ^ 3 * ENNReal.ofReal (L ^ 2) *
      ((Fintype.card (Fin (2 : ℕ) → Bool × Bool) : ℝ≥0∞) *
        (src * referencePlanar_steinerWeight κBase
          (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)))))
  let Ordinary : ℝ≥0∞ := ENNReal.ofReal (B0 * (1 / 2) ^ 2 / σ ^ 2) *
    ENNReal.ofReal (L ^ 2) * src
  have hsrc : src ≠ ⊤ := by
    dsimp [src]
    exact enorm_ne_top
  have hBare : Bare ≠ ⊤ := by
    dsimp [Bare]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top enorm_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top (by simp)
            (ENNReal.mul_ne_top hsrc ENNReal.ofReal_ne_top))))
  have hOrdinary : Ordinary ≠ ⊤ := by
    dsimp [Ordinary]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top) (ENNReal.ofReal_ne_top)) hsrc
  have hOrdinaryMass : Ordinary * ENNReal.ofReal (Cm * d) ≠ ⊤ :=
    ENNReal.mul_ne_top hOrdinary ENNReal.ofReal_ne_top
  let M : ℝ := Bare.toReal + (Ordinary * ENNReal.ofReal (Cm * d)).toReal
  have hSigma : σ = s.val / 2 := rfl
  have hloDef : lo = s.val / (4 * (1 + b * s.val)) := rfl
  have hKwidthEq : Kwidth = Icc lo (1 / 2) := rfl
  have hSrcDef : src = ‖((σ : ℝ) : ℂ)⁻¹‖ₑ := rfl
  refine ⟨κCommon, d * s.val ^ 2, M, hκCommon, mul_pos hd (pow_pos s.property 2),
    by dsimp [M]; positivity, ?_⟩
  intro i κ hκ hκη g hg
  let G := packet7C3SelectedChart P i
  let κSt : ℝ := κ * Real.sqrt σ / 2
  have hκSt : 0 ≤ κSt := by positivity
  have hκStEq : κSt = κ * Real.sqrt σ / 2 := rfl
  have hSigma : σ = s.val / 2 := rfl
  have hscale : infraredScale G.shell 0 = σ := by
    rw [packet7W4_selectedChart_infraredScale_zero P i]
  have hrowS := markedUV_f54Sampler_steinerRow_uniform G CS cS hCS hcS hCirc κSt hκSt (by
    have hsqrt : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg _
    have hκS : κ ≤ cS / 2 := hκη.trans (min_le_left _ _)
    rw [hscale]
    dsimp [κSt]
    nlinarith [mul_le_mul_of_nonneg_right hκS hsqrt])
  have hrowAt : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κSt x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal B0 := by
    simpa only [B0, hscale] using hrowS
  have hMassGAt : Packet7W1MarkedOrdersMassBoundAt G w κBase a Cm
      (g / ((packet7C3Parameters G).discriminant : ℂ)) := by
    have hu : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ d := by
      have hdisc := packet7W4_selectedChart_discriminant_ge P i
      have hdiscPos : 0 < (packet7C3Parameters G).discriminant :=
        (pow_pos s.property 2).trans_le hdisc
      have hgn : ‖g‖ < d * s.val ^ 2 := mem_ball_zero_iff.mp hg
      rw [norm_div, Complex.norm_of_nonneg hdiscPos.le, div_le_iff₀ hdiscPos]
      exact hgn.le.trans (mul_le_mul_of_nonneg_left hdisc hd.le)
    have hs0mem : packet7InitialRadius G / 2 ∈ Kwidth := by
      simpa only [G] using (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    refine ⟨?_⟩
    simpa only [κBase] using
      hMass G hs0mem (g / ((packet7C3Parameters G).discriminant : ℂ)) hu
  have hloDef : lo = s.val / (4 * (1 + b * s.val)) := rfl
  have hKwidthEq : Kwidth = Icc lo (1 / 2) := rfl
  have hSrcDef : src = ‖((σ : ℝ) : ℂ)⁻¹‖ₑ := rfl
  have hB0eq : B0 = (2 + 48 / (cS * Real.sqrt σ / 2) ^ 4) * CS := rfl
  have hLratio : 4 * support / σ ≤ L := le_max_right _ _
  have haWidth : ρ * σ * B0 / lo ≤ a := le_max_right _ _
  have hκBase : κBase = κm / 2 := rfl
  have hBareDef : Bare = ENNReal.ofReal (ρ ^ 2 * σ ^ (((2 : ℝ) / 2) - 2)) *
      (‖(σ : ℂ)‖ₑ * (ENNReal.ofReal B0 ^ 3 * ENNReal.ofReal (L ^ 2) *
        ((Fintype.card (Fin (2 : ℕ) → Bool × Bool) : ℝ≥0∞) *
          (src * referencePlanar_steinerWeight κBase
            (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ))))) := rfl
  have hOrdinaryDef : Ordinary = ENNReal.ofReal (B0 * (1 / 2) ^ 2 / σ ^ 2) *
      ENNReal.ofReal (L ^ 2) * src := rfl
  have hMDef : M = Bare.toReal + (Ordinary * ENNReal.ofReal (Cm * d)).toReal := rfl
  exact markedUVRaw_normAt_bound_uniform_chart
    P hsupport w ρ hρ σ hσ hSigma lo hlo hloDef Kwidth hKwidthEq
    κm d Cm hd hCm κBase hκBase CS cS B0 hB0 hB0eq L a hL hLratio haWidth
    src Bare Ordinary M hSrcDef hBareDef hOrdinaryDef hMDef hsrc hBare hOrdinary hOrdinaryMass
    i G rfl κ hκ hκη g hg κSt hκSt hκStEq hrowAt hMassGAt

end TiltedIsing.Impl.Reference.Packet7R1

