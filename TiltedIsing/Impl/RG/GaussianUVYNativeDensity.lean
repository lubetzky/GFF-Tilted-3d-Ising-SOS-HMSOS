-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYFourierInversion
public import TiltedIsing.Impl.RG.GaussianUVFractionalNativeTop
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedReadout
import TiltedIsing.Impl.RG.GaussianUVYWeightComparison
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSmoothing
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # Fourier identification of the finite quadratic density -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The output of the bare logarithm, cumulant transport and smoothed character
readout, with the native period and Gaussian width fixed by the datum. -/
@[expose] def Packet8UVYNativeCharacterReadout (D : AdaptedInfraredCutoffData) : Prop :=
  ∀ (L : ℝ) (hL : 0 < L) (N : ℤ) (j r : ℕ) (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1),
    (j : ℝ) + θ = (N : ℝ) - Real.logb 2 (packet8UVLengthUnit D) →
    ∀ (a b : ℤˣ) (n : ℤ × ℤ),
      let s := packet8UVLengthUnit D
      let hs : 0 < s := div_pos D.shell.dStar.property
        (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
      let T := s * L
      let hT := mul_pos hs hL
      letI : Fact (0 < T) := ⟨hT⟩
      let t := packet8GaussianUVFractionalTopDilation θ h₀ h₁
      let μ := nativeUVC3TopSmoothed T s hT hs t j r ![decide (a = 1), decide (b = 1)]
      packet8UVYcoeff D r L N a b n =
        2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ) *
          (∫ᵛ y, referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T y)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ])

/-- A smoothed top measure at period at least one has a measurable,
integrable density on its centered cell. -/
theorem packet8UV_nativeSmoothed_cellDensity
    (T s : ℝ) [Fact (0 < T)] (hT : 0 < T) (hs : 0 < s) (hside : 1 ≤ T)
    (t : NativeUVC3TopDilation) (j r : ℕ) (χ : Fin 2 → Bool) :
    ∃ f : ReferenceUVSquareTorus T → ℂ, Measurable f ∧ Integrable f ∧
      nativeUVC3TopSmoothed T s hT hs t j r χ =
        (volume.withDensityᵥ f).map (referenceUV_squareCellLift T) := by
  have hpos : ({s} : Set ℝ) ⊆ Ioi 0 := by simpa using hs
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds_on_compact
    {s} isCompact_singleton hpos 0 le_rfl
  have hv := (H s (mem_singleton s) T hT hside).continuous
  let U := nativeUVC3TopCoefficient T s hT hs t 0 j r χ Fin.elim0 (.inr 1)
  let μ := U.map (referenceUV_torusScalarDisplacement T)
  letI : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  haveI : IsFiniteMeasure U.variation :=
    topCoefficient_finiteVariation T hT s hs hv t 0 j χ Fin.elim0 (.inr 1)
  haveI : IsFiniteMeasure μ.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let g := referenceUV_torusSmoothScalarMeasure T (nativeUVTorusPotential T s hT hs) μ
  have hi : Integrable g := referenceUV_torusSmoothScalarMeasure_integrable T _ hv μ
  let f := hi.aestronglyMeasurable.mk g
  have he : g =ᵐ[volume] f := hi.aestronglyMeasurable.ae_eq_mk
  exact ⟨f, hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hi.congr he,
    congrArg (fun m => m.map (referenceUV_squareCellLift T)) (WithDensityᵥEq.congr_ae he)⟩

/-- On the native cell, Fourier inversion identifies the kernel with
the density of the actual smoothed top measure. -/
theorem packet8UVYkernel_ae_of_nativeCharacterReadout
    (D : AdaptedInfraredCutoffData) (hCharacter : Packet8UVYNativeCharacterReadout D)
    {L : ℝ} (hL : 0 < L) (hside : 1 ≤ packet8UVTorusSize D L)
    (N : ℤ) (j r : ℕ) (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (hd : (j : ℝ) + θ = (N : ℝ) - Real.logb 2 (packet8UVLengthUnit D))
    (a b : ℤˣ) :
    let s := packet8UVLengthUnit D
    let hs : 0 < s := div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
    let T := s * L
    let hT := mul_pos hs hL
    letI : Fact (0 < T) := ⟨hT⟩
    let t := packet8GaussianUVFractionalTopDilation θ h₀ h₁
    let μ := nativeUVC3TopSmoothed T s hT hs t j r ![decide (a = 1), decide (b = 1)]
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T / 2))
    ∃ f : ℝ × ℝ → ℂ, Measurable f ∧ Integrable f m ∧ μ = m.withDensityᵥ f ∧
      ∀ᵐ y ∂m, packet8UVYkernel D r L N a b ((-s⁻¹) • y) =
        (2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ)) * (s : ℂ)^2 * f y := by
  intro s hs T hT t μ m
  letI : Fact (0 < T) := ⟨hT⟩
  obtain ⟨g, hg, hgi, hμ⟩ := packet8UV_nativeSmoothed_cellDensity T s hT hs hside t j r
    ![decide (a = 1), decide (b = 1)]
  let f := g ∘ referenceUV_toSquareTorus T
  have hf : Measurable f := hg.comp (referenceUV_toSquareTorus_continuous T).measurable
  have hfi : Integrable f m := by
    change Integrable f (volume.restrict (Metric.closedBall 0 (T / 2)))
    rw [← (referenceUV_squareCellLift_preserving T).map_eq,
      integrable_map_measure hf.aestronglyMeasurable
        (referenceUV_squareCellLift_measurable T).aemeasurable]
    simpa [f, Function.comp_def, referenceUV_squareCellLift_quotient] using hgi
  refine ⟨f, hf, hfi, hμ.trans (packet8UV_liftedTorusDensity_eq_cellDensity T g hg hgi), ?_⟩
  exact packet8UVYkernel_ae_nativeCell_of_liftedCharacterReadouts D r hL N a b
    g hg hgi μ hμ (hCharacter L hL N j r θ h₀ h₁ hd a b)

