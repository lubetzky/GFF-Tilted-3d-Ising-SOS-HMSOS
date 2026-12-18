-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeEndpointTests
import Mathlib.Tactic

/-!
# Stability of the coupled test space under ordered localization

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. At a nested vertex R acts on a coupled test. Smooth
temperate tests are stable under this operation, including the
position-dependent first derivative in quadratic localization. These
lemmas preserve every derivative order, rather than only Fourier tests.
-/

public section
open Classical
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- All derivatives of a temperate function remain temperate. This is
used to retain the coupled-test derivatives at nested R insertions. -/
theorem renormalizedTemperate_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨r, C, h⟩ := hf.2 (n + 1)
  exact ⟨r, C, fun x => by simpa only [norm_iteratedFDeriv_fderiv] using h x⟩

/-- Continuous linear collapse onto the first field position. -/
@[expose] def renormalizedCollapseCLM (k : ℕ) :
    RenormalizedPositions (k + 1) →L[ℝ] RenormalizedPositions (k + 1) :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.proj 0)

@[simp] theorem renormalizedCollapseCLM_apply (k : ℕ)
    (x : RenormalizedPositions (k + 1)) :
    renormalizedCollapseCLM k x = renormalizedCollapsed x := rfl

/-- The first-order Taylor insertion preserves the full temperate test
space, including its position-dependent direction. -/
theorem renormalizedTaylorDerivative_temperate {k : ℕ}
    (F : RenormalizedTest (k + 1)) (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth
      (fun x => deriv (fun t => F (renormalizedTaylorPath x t)) 0) := by
  let C := renormalizedCollapseCLM k
  let D : RenormalizedPositions (k + 1) →L[ℝ] RenormalizedPositions (k + 1) :=
    ContinuousLinearMap.id ℝ _ - C
  have hleft : Function.HasTemperateGrowth (fun x => fderiv ℝ F (C x)) :=
    (renormalizedTemperate_fderiv hF).comp C.hasTemperateGrowth
  have hh := (ContinuousLinearMap.flip
    (ContinuousLinearMap.apply ℝ ℂ : RenormalizedPositions (k + 1) →L[ℝ]
      (RenormalizedPositions (k + 1) →L[ℝ] ℂ) →L[ℝ] ℂ)).bilinear_hasTemperateGrowth
        hleft D.hasTemperateGrowth
  have heq : (fun x => deriv (fun t => F (renormalizedTaylorPath x t)) 0) =
      (fun x => fderiv ℝ F (C x) (D x)) := by
    funext x
    exact renormalizedTaylorPath_deriv F (hF.1.differentiable (by simp)) x
  rw [heq]
  exact hh

/-- Ordered L preserves smooth temperate tests at every degree and in
every ordering. There is no assumed bound on any contracted kernel. -/
theorem renormalizedTestLocalization_temperate {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n)
    (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (renormalizedTestLocalization n α F) := by
  have hcol {k : ℕ} (G : RenormalizedTest (k + 1))
      (hG : Function.HasTemperateGrowth G) :
      Function.HasTemperateGrowth (fun x => G (renormalizedCollapsed x)) :=
    hG.comp (renormalizedCollapseCLM k).hasTemperateGrowth
  rcases n with (_ | (_ | (_ | (_ | (_ | n)))))
  · exact Function.HasTemperateGrowth.zero
  · exact Function.HasTemperateGrowth.zero
  · by_cases hα : InfraredQuadraticLabels α
    · convert (hcol F hF).add (renormalizedTaylorDerivative_temperate F hF) using 1
      funext x
      simp [renormalizedTestLocalization, hα]
    · convert (Function.HasTemperateGrowth.zero : Function.HasTemperateGrowth
          (fun _ : RenormalizedPositions 2 => (0 : ℂ))) using 1
      funext x
      simp [renormalizedTestLocalization, hα]
  · exact Function.HasTemperateGrowth.zero
  · by_cases hα : Function.Injective α
    · simpa only [renormalizedTestLocalization, hα, ite_true] using hcol F hF
    · convert (Function.HasTemperateGrowth.zero : Function.HasTemperateGrowth
          (fun _ : RenormalizedPositions 4 => (0 : ℂ))) using 1
      funext x
      simp [renormalizedTestLocalization, hα]
  · exact Function.HasTemperateGrowth.zero

/-- The actual dual R preserves the coupled test space at every internal
vertex. Subsequent derivative insertions can therefore still use every
finite endpoint moment (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedTestRemainder_temperate {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n)
    (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (renormalizedTestRemainder n α F) :=
  hF.sub (renormalizedTestLocalization_temperate α F hF)

end TiltedIsing.Impl.RG
