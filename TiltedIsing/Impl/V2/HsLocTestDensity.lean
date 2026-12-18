/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
Released under Apache 2.0 license as described in the file LICENSE of the source repository.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti @ b31dc62b,
TauCeti/Analysis/Distribution/SchwartzSpace/CompactSupport.lean and
TauCeti/Analysis/Distribution/TemperedDistribution/Cutoff.lean (Apache-2.0);
adapted to the pinned Mathlib and modified for this formalization.
-/
module

public import TiltedIsing.Impl.V2.HsLocInterfaces
import TiltedIsing.Impl.V2.HsLocTestSchwartz
import TiltedIsing.Impl.V2.HsLocCutoff
import TiltedIsing.Impl.V2.HsLocBesselPotential

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The real plane test embedding, using TauCeti's `TestFunction.toSchwartzMapCLM`. -/
def planeTestToSchwartzCLM : PlaneTest →L[ℝ] 𝓢(Plane, ℂ) :=
  (SchwartzMap.postcompCLM Complex.ofRealCLM).comp testToSchwartzCLM

@[simp]
theorem planeTestToSchwartzCLM_apply (φ : PlaneTest) (x : Plane) :
    planeTestToSchwartzCLM φ x = (φ x : ℂ) := by
  simp [planeTestToSchwartzCLM, SchwartzMap.postcompCLM_apply]

/-- TauCeti's `SchwartzMap.dense_span_ofReal_hasCompactSupport` for the plane test embedding. -/
theorem dense_span_planeTestToSchwartzCLM :
    Dense (Submodule.span ℂ (range planeTestToSchwartzCLM) : Set 𝓢(Plane, ℂ)) := by
  apply (dense_compactSupportSchwartz (E := Plane) (F := ℂ)).mono
  intro f hf
  have hcompact (L : ℂ →L[ℝ] ℝ) : HasCompactSupport (L ∘ f) :=
    hf.comp_left (map_zero L)
  let re : PlaneTest := ⟨Complex.reCLM ∘ f, Complex.reCLM.contDiff.comp (f.smooth ⊤),
    hcompact Complex.reCLM, subset_univ _⟩
  let im : PlaneTest := ⟨Complex.imCLM ∘ f, Complex.imCLM.contDiff.comp (f.smooth ⊤),
    hcompact Complex.imCLM, subset_univ _⟩
  have hsplit : f = planeTestToSchwartzCLM re + Complex.I • planeTestToSchwartzCLM im := by
    ext x
    simp only [add_apply, smul_apply, planeTestToSchwartzCLM_apply,
      smul_eq_mul]
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hsplit]
  exact add_mem (Submodule.subset_span (mem_range_self re))
    (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self im)))

/-- The uniqueness argument of TauCeti's `Distribution.eq_cutoffTempered_of_forall`
for the project's real-test localization predicate. -/
theorem eq_of_isTemperedLocalization {u : PlaneDistribution} {η : PlaneTest} {v w : 𝓢'(Plane, ℂ)}
    (hv : IsTemperedLocalization u η v) (hw : IsTemperedLocalization u η w) : v = w := by
  apply ContinuousLinearMap.ext_on dense_span_planeTestToSchwartzCLM
  rintro _ ⟨φ, rfl⟩
  let ηφ : PlaneTest := ⟨fun x ↦ η x * φ x, η.contDiff.mul φ.contDiff,
    η.hasCompactSupport.mul_right (f' := φ), subset_univ _⟩
  have hp : ∀ x, ηφ x = η x * φ x := fun _ ↦ rfl
  exact (hv φ ηφ _ hp (planeTestToSchwartzCLM_apply φ)).trans
    (hw φ ηφ _ hp (planeTestToSchwartzCLM_apply φ)).symm

/-- The real test embedding, uniqueness of localization, and the Sobolev approximation
properties needed by the standard local Sobolev topology. -/
theorem hsLocS1Interface : HsLocS1Interface :=
  ⟨⟨planeTestToSchwartzCLM, planeTestToSchwartzCLM_apply⟩,
    fun _ _ _ _ ↦ eq_of_isTemperedLocalization,
    fun s ↦ ⟨continuous_besselPotential_toDistr_apply (-s),
      exists_schwartz_tendsto_besselPotential (-s)⟩⟩

end TiltedIsing.V2
