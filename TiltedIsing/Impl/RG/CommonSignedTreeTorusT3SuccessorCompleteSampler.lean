-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorSource
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import TiltedIsing.Impl.RG.JetKernelTaylorFiniteSampling
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

/-! # Complete rows at a finite singleton preparation cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The ordered Fourier test of one sample in the source-anchored row. -/
@[expose] noncomputable def singletonSampleValue [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (x : Fin 2 → ℤ × ℤ) (i a : Fin 2) (u : ℤ × ℤ) : ℂ :=
  sourceBilinearRow D k x i a u *
    (jetSymbolPhase α q (sourceBilinearSample x i u) *
      jetWordMultiplier α (sourceBilinearUnit i a) q)

/-- A retained primitive carries an absolutely summable sample at each
ordered leg and first derivative, before any receiving site is selected. -/
theorem singletonSampleValue_summable_norm [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (x : Fin 2 → ℤ × ℤ) (i a : Fin 2) :
    Summable (fun u => ‖singletonSampleValue D k α q x i a u‖) := by
  have hnorm (u : ℤ × ℤ) :
      ‖singletonSampleValue D k α q x i a u‖ =
        (‖jetTaylorMonomial (x i) (JetMultiIndex.unit a)‖ *
          ‖jetWordMultiplier α (sourceBilinearUnit i a) q‖) *
          ‖jetTaylorSampling D k 1 (x i) u‖ := by
    simp only [singletonSampleValue, sourceBilinearRow, norm_mul, phase_norm, one_mul]
    ring
  simpa only [hnorm] using (jetTaylorSampling_summable_norm D k 1 hd (x i)).mul_left
    (‖jetTaylorMonomial (x i) (JetMultiIndex.unit a)‖ *
      ‖jetWordMultiplier α (sourceBilinearUnit i a) q‖)

/-- The complete sampled remainder for one zero-jet primitive. -/
@[expose] noncomputable def singletonSampledRemainder [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (x : Fin 2 → ℤ × ℤ) : ℂ :=
  ∑ i, ∑ a, ∑' u, singletonSampleValue D k α q x i a u

/-- Complete-row cutoff compatibility at a single primitive. Relative
positions are tested at the ordered slow momenta. The unit is the local
at the source anchor, before its absolute phase and incoming divisor. -/
theorem singletonSampledRemainder_add_local [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    {R : ℝ} (hR : R ≤ JetSamplingKernel.plateau D k) (hπ : R ≤ Real.pi)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (hq : ∀ i, momentumNorm (q i) ≤ R)
    (x : Fin 2 → ℤ × ℤ) :
    singletonSampledRemainder D k α q x + 1 = jetSymbolPhase α q x := by
  have h := sourceBilinearRow_symbol D k hd hR hπ α q hq x
  change singletonSampledRemainder D k α q x = jetSymbolPhase α q x - 1 at h
  rw [h, sub_add_cancel]

/-- The Fourier pair with the same ordered flavors as the primitive. -/
@[expose] noncomputable def singletonGridMomentum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (α : Fin 2 → Fin 4) (χ : Fin 2 → AddChar Q[T] ℂ) : Fin 2 → ℝ × ℝ :=
  fun b => finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
    (infraredLabelFlavor (α b), χ b)

/-- Inverse Fourier transport to one receiving site pair. The multiplier
keeps the actual slow projection and the single conversion into the
receiving field units. Use `z = 0` for an already converted coefficient. -/
@[expose] noncomputable def singletonReceivingMultiplier {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (α : Fin 2 → Fin 4) (χ : Fin 2 → AddChar Q[T] ℂ) (y : Fin 2 → Q[T]) : ℂ :=
  ∏ b, (Fintype.card Q[T] : ℂ)⁻¹ *
    physicalT3PreparationMultiplier G A k z (G.grid.symm (infraredLabelFlavor (α b), χ b)) *
    finiteVolumeBBFCharge (α b) (χ b) (-y b)

/-- Test a complete symbol on the shifted grid before selecting
receiving sites. The absolute source anchor supplies both charged
phases, including at a seam. -/
@[expose] noncomputable def singletonReceivingCoefficient {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) (α : Fin 2 → Fin 4) (y : Fin 2 → Q[T])
    (symbol : (Fin 2 → ℝ × ℝ) → ℂ) : ℂ :=
  ∑ χ : Fin 2 → AddChar Q[T] ℂ,
    let q := singletonGridMomentum G A α χ
    singletonReceivingMultiplier G A k z α χ y *
      (jetSymbolPhase α q (fun _ => anchor e) * symbol q)

private theorem retainedMomentum_le_samplingRadius (A : AdaptedInfraredCutoffData)
    (k : ℕ) (q : ℝ × ℝ) (hq : adaptedInfraredCutoff A k q ≠ 0) :
    momentumNorm q ≤ jetEnlargedSamplingRadius A k := by
  apply (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt A k q _).le
  by_contra! h
  apply hq
  apply A.shell.chi_zero
  let s := infraredScale A.shell k
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  change 2 ≤ momentumNorm (A.A (s⁻¹ • q))
  rw [A.A.map_smul]
  have hScale : s⁻¹ • A.A q = ((A.A q).1 / s, (A.A q).2 / s) := by
    ext <;> simp [div_eq_mul_inv, mul_comm]
  rw [hScale, momentumNorm_div _ _ hs]
  exact (le_div_iff₀ hs).mpr h

private theorem singletonReceivingMomentum_le_samplingRadius {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (α : Fin 2 → Fin 4) (χ : Fin 2 → AddChar Q[T] ℂ) (y : Fin 2 → Q[T])
    (h : singletonReceivingMultiplier G A k z α χ y ≠ 0) (b : Fin 2) :
    momentumNorm (singletonGridMomentum G A α χ b) ≤ jetEnlargedSamplingRadius (physicalNativeShellChart A) k := by
  apply retainedMomentum_le_samplingRadius
  intro hb
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  change adaptedInfraredCutoff (physicalNativeShellChart A) k
    (singletonGridMomentum G A α χ b) = 0 at hb
  unfold singletonGridMomentum at hb
  simp [physicalT3PreparationMultiplier, hb]

/-- At each receiving word the independent full-row test plus the
prescribed local is the direct test of the original ordered primitive.
The row sum is formed before any receiving mask. -/
theorem singletonReceivingCoefficient_sampled_add_local {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) (α : Fin 2 → Fin 4)
    (x : Fin 2 → ℤ × ℤ) (y : Fin 2 → Q[T]) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    singletonReceivingCoefficient G A k z e α y (fun q => singletonSampledRemainder D.shell k α q x) +
      singletonReceivingCoefficient G A k z e α y (fun _ => 1) =
      singletonReceivingCoefficient G A k z e α y (fun q => jetSymbolPhase α q x) := by
  intro D
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hπ : jetEnlargedSamplingRadius D k ≤ Real.pi := by
    have h := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k
    linarith [h.1, h.2]
  simp only [singletonReceivingCoefficient, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases h : singletonReceivingMultiplier G A k z α χ y = 0
  · simp [h]
  · rw [← mul_add, ← mul_add]
    apply congrArg (fun s : ℂ => singletonReceivingMultiplier G A k z α χ y *
      (jetSymbolPhase α (singletonGridMomentum G A α χ) (fun _ => anchor e) * s))
    exact singletonSampledRemainder_add_local D.shell k (jetF54SamplingKernel_valid D k)
      (R := jetEnlargedSamplingRadius D k) le_rfl hπ α (singletonGridMomentum G A α χ)
      (singletonReceivingMomentum_le_samplingRadius G A k z α χ y h) x

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

