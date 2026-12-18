-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedWindows
import Mathlib.Tactic

/-! # The signed actual kernel retains the first-step weights

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The sign is applied to each actual
summand before taking the infinite sum. Its modulus is exactly one.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

/-- Coordinate sign converting a containing first-step window to the
fixed physical occurrence order. -/
@[expose] noncomputable def initialEndpoint_supportSign
    (sites : ℕ ≃ (ℤ × ℤ)) (S : Finset FieldOccurrence) : ℂ :=
  initialEndpoint_orderingSign (initialEndpoint_windowTuple sites
    (firstTreeSupportWindowSize sites S)
    (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S))

/-- The signed global summand is the original complex summand multiplied
by its exact output-coordinate sign, independent of the input tuple. -/
theorem initialEndpoint_signedGlobalCoefficient_eq
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) :
    initialEndpoint_signedGlobalCoefficient input coefficient L T D ζ radius c sites i S =
      firstSourceGlobalCoefficient input coefficient L T D ζ radius c sites i S *
        initialEndpoint_supportSign sites S := by
  unfold initialEndpoint_signedGlobalCoefficient firstSourceGlobalCoefficient
  split_ifs with h
  · have him := firstTreeWindowLabels_image sites (firstTreeSupportWindowSize sites S) S
      (firstTreePhysicalSupport_subset_window sites S h)
    have he := initialEndpoint_windowInteraction_coordinate sites
      (firstTreeSupportWindowSize sites S)
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c
        (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i)
      (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
    rw [him] at he
    exact he
  · simp

/-- The same exact sign survives the full infinite sum, with no new
summability hypothesis and with the original cumulant factorials. -/
theorem initialEndpoint_signedEffectiveKernel_eq
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (S : Finset FieldOccurrence) :
    initialEndpoint_signedEffectiveKernel input coefficient L T D ζ radius sites S =
      firstSourceEffectiveKernel input coefficient L T D ζ radius sites S *
        initialEndpoint_supportSign sites S := by
  simp only [initialEndpoint_signedEffectiveKernel, initialEndpoint_signedGlobalCoefficient_eq,
    tsum_mul_right, firstSourceEffectiveKernel, firstTreeEffectiveKernel]

/-- No support magnitude is changed by transporting the actual infinite
kernel into the fixed physical exterior basis. -/
theorem initialEndpoint_signedEffectiveKernel_norm
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (S : Finset FieldOccurrence) :
    ‖initialEndpoint_signedEffectiveKernel input coefficient L T D ζ radius sites S‖ =
      ‖firstSourceEffectiveKernel input coefficient L T D ζ radius sites S‖ := by
  rw [initialEndpoint_signedEffectiveKernel_eq, norm_mul]
  have hinj : Function.Injective (initialEndpoint_windowTuple sites
      (firstTreeSupportWindowSize sites S)
      (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
    (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
  obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
  have hn : ‖initialEndpoint_supportSign sites S‖ = 1 := by
    unfold initialEndpoint_supportSign
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hn, mul_one]

/-- The complete anchored support norm, including both positive weights,
is exactly the first-step output norm. -/
theorem initialEndpoint_signedEffectiveKernel_anchoredNorm
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (a c : {x : ℝ // 0 < x}) :
    anchoredKernelNorm
      (initialEndpoint_signedEffectiveKernel input coefficient L T D ζ radius sites) a c =
      anchoredKernelNorm
        (firstSourceEffectiveKernel input coefficient L T D ζ radius sites) a c := by
  simp only [anchoredKernelNorm, initialEndpoint_signedEffectiveKernel_norm]

end TiltedIsing.Impl.RG
