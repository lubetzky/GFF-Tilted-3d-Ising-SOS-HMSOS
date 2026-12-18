-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyGram
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The oriented row Gram of the actual family covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open MeasureTheory
open scoped InnerProductSpace ComplexInnerProductSpace
open scoped ComplexConjugate

/-- Conjugate a concrete two-component source Gram vector. This reverses
the white/black order of the family representation while preserving its
norm. -/
@[expose] noncomputable def uvPrincipalCorrectGramConjugate
    (v : CorrectGramSpace) : CorrectGramSpace :=
  WithLp.toLp 2 (star (WithLp.ofLp v).1, star (WithLp.ofLp v).2)

private theorem inner_star_star_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) :
    inner ℂ (star f) (star g) = star (inner ℂ f g) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    (∫ x, inner ℂ ((star f : Lp ℂ 2 μ) x) ((star g : Lp ℂ 2 μ) x) ∂μ) =
        ∫ x, star (inner ℂ (f x) (g x)) ∂μ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with x hf hg
          rw [RCLike.inner_apply, RCLike.inner_apply, hf, hg]
          simp
    _ = star (∫ x, inner ℂ (f x) (g x) ∂μ) := by
      simpa using (integral_conj
        (f := fun x => inner ℂ (f x) (g x)) (μ := μ))

private theorem norm_star_lp {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  rw [eLpNorm_congr_ae (Lp.coeFn_star f)]
  simp

private theorem inner_uvPrincipalCorrectGramConjugate
    (v w : CorrectGramSpace) :
    inner ℂ (uvPrincipalCorrectGramConjugate v)
      (uvPrincipalCorrectGramConjugate w) = star (inner ℂ v w) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [uvPrincipalCorrectGramConjugate, WithLp.ofLp_toLp]
  calc
    inner ℂ (star v.ofLp.1) (star w.ofLp.1) +
        inner ℂ (star v.ofLp.2) (star w.ofLp.2) =
      star (inner ℂ v.ofLp.1 w.ofLp.1) +
        star (inner ℂ v.ofLp.2 w.ofLp.2) := by
          have h₁ : inner ℂ (star v.ofLp.1) (star w.ofLp.1) =
              star (inner ℂ v.ofLp.1 w.ofLp.1) :=
            inner_star_star_lp v.ofLp.1 w.ofLp.1
          have h₂ : inner ℂ (star v.ofLp.2) (star w.ofLp.2) =
              star (inner ℂ v.ofLp.2 w.ofLp.2) :=
            inner_star_star_lp v.ofLp.2 w.ofLp.2
          exact congrArg₂ (· + ·) h₁ h₂
    _ = star (inner ℂ v w) := by
      rw [WithLp.prod_inner_apply]
      exact (map_add (starRingEnd ℂ) _ _).symm

private theorem norm_uvPrincipalCorrectGramConjugate
    (v : CorrectGramSpace) : ‖uvPrincipalCorrectGramConjugate v‖ = ‖v‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp only [uvPrincipalCorrectGramConjugate, WithLp.ofLp_toLp]
  change Real.sqrt (‖star v.ofLp.1‖ ^ 2 + ‖star v.ofLp.2‖ ^ 2) =
    Real.sqrt (‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2)
  rw [norm_star_lp, norm_star_lp]

/-- The actual family covariance has an oriented Gram factorization on
arbitrary plane endpoint maps. Its row and column vectors stay bounded
independently of the number or repetition of those endpoints. -/
theorem uvPrincipalFamilyKernel_orientedGram
    {ι : Type*} {C : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι C) (member : ι)
    {a : ℝ} (ha : 0 < a) {I J : Type*}
    (x : I → ℤ × ℤ) (z : J → ℤ × ℤ) :
    ∃ F : I → CorrectGramSpace, ∃ G : J → CorrectGramSpace,
      (∀ i j, D.kernel member (x i-z j) = inner ℂ (F i) (G j)) ∧
      (∀ i, ‖F i‖ ≤ C.ordinaryMass/a) ∧
      (∀ j, ‖G j‖ ≤ Real.sqrt (1+a^2)) := by
  classical
  obtain ⟨W,O,Igram,hkernel,_,hW,_,hO⟩ := firstStepFamily_ordinaryInterior D a ha member
  let F (i : I) := uvPrincipalCorrectGramConjugate (O (x i))
  let G (j : J) := uvPrincipalCorrectGramConjugate (W (z j))
  refine ⟨F,G,?_,?_,?_⟩
  · intro i j
    rw [inner_uvPrincipalCorrectGramConjugate]
    calc
      D.kernel member (x i-z j) = inner ℂ (W (z j)) (O (x i)) :=
        (hkernel (x i) (z j)).symm
      _ = star (inner ℂ (O (x i)) (W (z j))) := (inner_conj_symm _ _).symm
  · intro i
    rw [norm_uvPrincipalCorrectGramConjugate]
    exact hO (x i)
  · intro j
    rw [norm_uvPrincipalCorrectGramConjugate]
    exact hW (z j)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

