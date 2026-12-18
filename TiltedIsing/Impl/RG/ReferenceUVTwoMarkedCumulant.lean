-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCumulantPositionIntegral
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # Fubini for the two marked density positions -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The two marked words of a cumulant can be integrated independently.
All other words are kept fixed. -/
theorem referenceUV_gaussianCumulant_integral_twoMarked
    {n d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y]
    (m : Measure X) (ν : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure ν]
    (C : Matrix (Fin n) (Fin n) ℂ) (W : I → GaussianExternalAlgebra n d)
    (p q : I) (hpq : p ≠ q) (A : X → GaussianExternalAlgebra n d) (B : Y → GaussianExternalAlgebra n d)
    (hA : Continuous A) (hB : Continuous B) :
    let K := fun a b => gaussianCovarianceJointCumulant C (Function.update (Function.update W p a) q b)
    K (∫ x, A x ∂m) (∫ y, B y ∂ν) =
      ∫ z : X × Y, K (A z.1) (B z.2) ∂(m.prod ν) := by
  intro K
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := I)
  let U := fun a b => Function.update (Function.update W p a) q b
  have hF (a b : GaussianExternalAlgebra n d) : F (U a b) = K a b :=
    firstSourceCumulantMultilinear_gaussian _ _
  have hiA : Integrable A m := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiB : Integrable B ν := hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap (a b : GaussianExternalAlgebra n d) :
      U a b = Function.update (Function.update W q b) p a := by
    funext i
    by_cases hi : i = p
    · subst i
      simp [U, Function.update_of_ne hpq]
    · by_cases hqi : i = q
      · subst i
        simp [U, Function.update_of_ne hpq.symm]
      · simp [U, Function.update_of_ne hi, Function.update_of_ne hqi]
  have hx (b : GaussianExternalAlgebra n d) :
      K (∫ x, A x ∂m) b = ∫ x, K (A x) b ∂m := by
    let f := (F.toLinearMap (Function.update W q b) p).toContinuousLinearMap
    have hf (a : GaussianExternalAlgebra n d) : f a = K a b := by
      change F (Function.update (Function.update W q b) p a) = _
      rw [← hswap, hF]
    rw [← hf, ← f.integral_comp_comm hiA]
    simp only [Function.comp_apply, hf]
  have hy (a : GaussianExternalAlgebra n d) :
      K a (∫ y, B y ∂ν) = ∫ y, K a (B y) ∂ν := by
    let f := (F.toLinearMap (Function.update W p a) q).toContinuousLinearMap
    have hf (b : GaussianExternalAlgebra n d) : f b = K a b := hF a b
    rw [← hf, ← f.integral_comp_comm hiB]
    simp only [Function.comp_apply, hf]
  have hc : Continuous (fun z : X × Y => K (A z.1) (B z.2)) := by
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    by_cases hqi : i = q
    · subst i
      simpa [U, Function.comp_def] using hB.comp (continuous_snd : Continuous (Prod.snd : X × Y → Y))
    · by_cases hpi : i = p
      · subst i
        simpa [U, Function.update_of_ne hqi, Function.comp_def] using hA.comp
          (continuous_fst : Continuous (Prod.fst : X × Y → X))
      · simpa only [U, Function.update_of_ne hqi, Function.update_of_ne hpi] using
          (continuous_const : Continuous fun _ : X × Y => W i)
  have hi : Integrable (fun z : X × Y => K (A z.1) (B z.2)) (m.prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hx, integral_prod _ hi]
  simp_rw [hy]

end TiltedIsing.Impl.RG
