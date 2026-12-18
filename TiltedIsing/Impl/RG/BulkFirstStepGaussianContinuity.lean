-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSlowGaussian
import Mathlib.Tactic

/-! # Covariance limits inside actual finite Gaussian integrals

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Wick determinants give continuity of the actual
normalized Berezin integral at every covariance, including singular ones.
-/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Grassmann

/-- A fixed exterior insertion has a polynomial Gaussian moment as a
function of the covariance. No invertibility hypothesis is needed. -/
theorem firstBulkGaussian_covariance_continuous {n : ℕ} (F : Algebra n) :
    Continuous (fun C : Matrix (Fin n) (Fin n) ℂ => gaussianCovarianceFunctional C F) := by
  have hF : F ∈ Submodule.span ℂ (gaussianColourWords n) := by
    rw [gaussianColourWords_span]
    trivial
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨⟨r,s,b,w⟩,rfl⟩ := hF
    by_cases h : r = s
    · subst s
      simp only [gaussianCovarianceFunctional_colourWord]
      fun_prop
    · simp only [gaussianCovarianceFunctional_unbalanced _ _ _ h]
      exact continuous_const
  | zero => simpa only [map_zero] using (continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) ℂ => (0 : ℂ)))
  | add x y _ _ hx hy => simpa only [map_add] using (show Continuous (fun C => gaussianCovarianceFunctional C x + gaussianCovarianceFunctional C y) from hx.add hy)
  | smul c x _ hx => simpa only [map_smul] using (show Continuous (fun C => c • gaussianCovarianceFunctional C x) from hx.const_smul c)

/-- Entrywise convergence of actual covariances implies convergence of
all Gaussian moments, including exponential insertions in a finite
Grassmann algebra. -/
theorem firstBulkGaussian_tendsto_of_covariance {n : ℕ} {ι : Type*}
    {l : Filter ι} (C : ι → Matrix (Fin n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, Tendsto (fun t => C t i j) l (𝓝 (G i j)))
    (F : Algebra n) :
    Tendsto (fun t => gaussianCovarianceFunctional (C t) F) l
      (𝓝 (gaussianCovarianceFunctional G F)) := by
  exact (firstBulkGaussian_covariance_continuous F).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hC i)))

end TiltedIsing.Impl.RG
