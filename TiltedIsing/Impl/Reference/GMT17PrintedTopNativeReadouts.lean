-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
public import TiltedIsing.Impl.Reference.GMT17PrintedTopCarrySum
public import TiltedIsing.Impl.Reference.GMT17PrintedLatticeReadouts
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # The native first-shell jets exist with a common bare radius -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private theorem norm_rootedTopWeight {d : ℕ} (w : RootedTopWord d) :
    ‖rootedTopWeight w‖ = 1 + ‖realPosition (w.val 1).1‖ := by
  rw [rootedTopWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private def kineticRootedWord (γ : Fin 4) (r : Position) : RootedTopWord 0 :=
  ⟨![(0, γ), (-r, γ)], rfl⟩

private theorem kineticRootedWord_injective (γ : Fin 4) :
    Function.Injective (kineticRootedWord γ) := by
  intro r r' h
  have he := congrArg (fun w : RootedTopWord 0 => (w.val 1).1) h
  exact neg_injective he

private theorem diagonal_summable_of_rooted_top {K : PlaneKernel}
    (h : Summable (fun w : RootedTopWord 0 => rootedTopWeight w * K 0 w.val)) (γ : Fin 4) :
    Summable (planeRootedQuadratic K γ) ∧
    Summable (planeSineTerm K γ Prod.fst) ∧ Summable (planeSineTerm K γ Prod.snd) := by
  have hs := h.norm.comp_injective (kineticRootedWord_injective γ)
  have hw (r : Position) :
      ‖rootedTopWeight (kineticRootedWord γ r) * K 0 (kineticRootedWord γ r).val‖ =
        (1 + ‖realPosition (-r)‖) * ‖planeRootedQuadratic K γ r‖ := by
    rw [norm_mul, norm_rootedTopWeight]
    rfl
  refine ⟨hs.of_norm_bounded ?_, hs.of_norm_bounded ?_, hs.of_norm_bounded ?_⟩
  · intro r
    rw [Function.comp_apply, hw]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  · intro r
    rw [Function.comp_apply, hw, planeSineTerm, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, norm_fermiPhase_eq_one, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_intCast]
    exact (show |(r.1 : ℝ)| ≤ ‖realPosition (-r)‖ by
      simp only [realPosition, Prod.norm_def, Prod.fst_neg, Int.cast_neg,
        Real.norm_eq_abs, abs_neg]
      exact le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  · intro r
    rw [Function.comp_apply, hw, planeSineTerm, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, norm_fermiPhase_eq_one, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_intCast]
    exact (show |(r.2 : ℝ)| ≤ ‖realPosition (-r)‖ by
      simp only [realPosition, Prod.norm_def, Prod.snd_neg, Int.cast_neg,
        Real.norm_eq_abs, abs_neg]
      exact le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)

private def quarticRootedWord (σ : Equiv.Perm (Fin 4))
    (x : Position × Position × Position) : RootedTopWord 1 :=
  ⟨localizedQuarticWord x.1 x.2.1 x.2.2 σ, rfl⟩

private theorem quarticRootedWord_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (quarticRootedWord σ) := by
  intro x y h
  exact Prod.ext (congrArg (fun w : RootedTopWord 1 => (w.val 1).1) h)
    (Prod.ext (congrArg (fun w : RootedTopWord 1 => (w.val 2).1) h)
      (congrArg (fun w : RootedTopWord 1 => (w.val 3).1) h))

private theorem quartic_summable_of_rooted_top {K : PlaneKernel}
    (h : Summable (fun w : RootedTopWord 1 => rootedTopWeight w * K 1 w.val)) :
    Summable (planeQuarticTerm K) := by
  unfold planeQuarticTerm
  apply summable_sum
  intro σ _
  have hs := h.norm.comp_injective (quarticRootedWord_injective σ)
  apply hs.of_norm_bounded
  intro x
  have hsigma : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simp [he]
  simp only [Function.comp_apply, norm_mul, hsigma, one_mul, norm_prod, norm_fermiPhase_eq_one,
    Finset.prod_const_one, mul_one, norm_rootedTopWeight]
  change ‖K 1 (quarticRootedWord σ x).val‖ ≤
    (1 + ‖realPosition ((quarticRootedWord σ x).val 1).1‖) * _
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

/-- The explicit native top contraction has the summable quartic and
diagonal first moments used by (6.17), (6.21), and (6.33), pp. 49–51. -/
theorem planeFastContribution_top_readoutsSummable :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      PlaneReadoutsSummable (planeFastContribution 0 (planeBare a)) := by
  obtain ⟨r, hr, h⟩ := rootedTopFastKernel_weighted_summable
  exact ⟨r, hr, fun a ha => ⟨quartic_summable_of_rooted_top (h a ha 1 le_rfl),
    diagonal_summable_of_rooted_top (h a ha 0 (by omega))⟩⟩

/-- The remaining identification for the printed first jets is
agreement of the fast successor on the two conserving probe sectors.
Small bare activity supplies the native spatial convergence separately. -/
theorem printed_top_jets_of_fast_conservingGerms :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ {w : ℝ} {U : Action 1} {ell z : ℝ},
      Step a 0 (fun _ => (w, 0)) U → Jets 1 U ell z →
      let K := planeFastContribution 0 (planeBare a)
      let F : Action 1 := fun d q => U d q - torusPairing q (bareSymbol a d q.color)
      HasConservingGerm (F 1) id (latticeOrderedQuartic K) →
      HasConservingGerm (F 0) (fun _ => 0) (latticeOrderedDiagonal K) →
      (ell : ℂ) = (bareCoordinate a : ℂ) + planeEll K ∧ (z : ℂ) = planeRatio K := by
  obtain ⟨r, hr, hK⟩ := planeFastContribution_top_readoutsSummable
  refine ⟨r, hr, ?_⟩
  intro a ha w U ell z hStep hJets K F hQuartic hQuadratic
  obtain ⟨he, hz⟩ := jets_eq_plane_of_conservingGerms
    (hStep.top_fast_jets hJets).1 (hK a ha) hQuartic hQuadratic
  push_cast at he
  exact ⟨by rw [← he]; ring, hz⟩

end TiltedIsing.Impl.Reference.GMT17Printed
