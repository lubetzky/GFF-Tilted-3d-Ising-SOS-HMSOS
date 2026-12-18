/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
Released under Apache 2.0 license as described in the file LICENSE of the source repository.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti @ b31dc62b,
TauCeti/Analysis/Distribution/TestFunction/Schwartz.lean (Apache-2.0);
adapted to the pinned Mathlib and modified for this formalization.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap

namespace TiltedIsing.V2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def supportedTestToSchwartzLM (K : Compacts E) : 𝓓_{K}(E, F) →ₗ[ℝ] 𝓢(E, F) where
  toFun f := f.hasCompactSupport.toSchwartzMap f.contDiff
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- The compact-stage map in TauCeti's `ContDiffMapSupportedIn.toSchwartzMapCLM`.
On a compact set of radius at most `R`, the extra weight costs at most `R ^ k`. -/
private def supportedTestToSchwartzCLM (K : Compacts E) : 𝓓_{K}(E, F) →L[ℝ] 𝓢(E, F) where
  toLinearMap := supportedTestToSchwartzLM K
  cont := by
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
    refine (schwartz_withSeminorms ℝ E F).continuous_of_continuous_comp
      (supportedTestToSchwartzLM K) fun ⟨k, l⟩ ↦ ?_
    set C : NNReal := (max R 0 ^ k).toNNReal
    refine Seminorm.continuous_of_le (q := C • N[ℝ; F]_{K, l}) ?_ fun f ↦ ?_
    · exact ((ContDiffMapSupportedIn.withSeminorms ℝ E F ⊤ K).continuous_seminorm l).const_smul C
    · change SchwartzMap.seminorm ℝ k l (f.hasCompactSupport.toSchwartzMap f.contDiff) ≤ _
      rw [smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity)]
      refine SchwartzMap.seminorm_le_bound ℝ k l _ (by positivity) fun x ↦ ?_
      change ‖x‖ ^ k * ‖iteratedFDeriv ℝ l f x‖ ≤ _
      by_cases hx : x ∈ K
      · gcongr
        · exact (show ‖x‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx).trans
            (le_max_left _ _)
        · exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
      · rw [f.iteratedFDeriv_zero_on_compl hx, Pi.zero_apply, norm_zero, mul_zero]
        positivity

/-- TauCeti's `TestFunction.toSchwartzMapCLM`, specialized to real linearity. -/
def testToSchwartzCLM {Ω : Opens E} : 𝓓(Ω, F) →L[ℝ] 𝓢(E, F) :=
  TestFunction.limitCLM ℝ (fun f ↦ f.hasCompactSupport.toSchwartzMap f.contDiff)
    (fun K _ ↦ supportedTestToSchwartzCLM K) fun _ _ _ ↦ by ext; rfl

@[simp]
theorem testToSchwartzCLM_apply {Ω : Opens E} (f : 𝓓(Ω, F)) (x : E) :
    testToSchwartzCLM f x = f x := (rfl)

end TiltedIsing.V2
