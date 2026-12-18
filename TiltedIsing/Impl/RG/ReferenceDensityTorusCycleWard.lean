-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusZeroMode
public import TiltedIsing.Impl.RG.ReferenceDensityBubbleFormula
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Fourier cancellation by insertion into a density cycle

The insertion identity at fixed torus size uses a shift of the antiperiodic
index by a periodic transfer. It applies to the cutoff-removed propagator.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- An integer shift of an antiperiodic index adds the periodic momentum. -/
theorem referenceDensityTorusMomentum_add (L : ℝ) (k p : ℤ × ℤ) :
    referenceDensityTorusMomentum L (k + p) =
      referenceDensityTorusMomentum L k + referenceDensityPeriodicComplexMomentum L p := by
  apply Complex.ext <;>
    simp [referenceDensityTorusMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, referenceDensityPeriodicComplexMomentum,
      referenceDensityPeriodicMomentum, Prod.smul_mk] <;> ring

/-- The uncut chiral propagator on the whole antiperiodic momentum lattice. -/
@[expose] noncomputable def referenceDensityUncutMultiplier (L : ℝ) (ω : Bool)
    (k : ℤ × ℤ) : ℂ :=
  (referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k))⁻¹

/-- The reciprocal difference identity at a nonzero transfer. -/
theorem referenceDensityUncutMultiplier_ward (L : ℝ) (hL : 0 < L) (ω : Bool)
    (k p : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        (referenceDensityUncutMultiplier L ω k * referenceDensityUncutMultiplier L ω (k + p)) =
      referenceDensityUncutMultiplier L ω k - referenceDensityUncutMultiplier L ω (k + p) := by
  have hadd : referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L (k + p)) =
      referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k) +
        referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) := by
    rw [referenceDensityTorusMomentum_add]
    cases ω <;> simp [referenceDensityDiracDispersion] <;> ring
  unfold referenceDensityUncutMultiplier
  field_simp [referenceDensityDiracDispersion_ne_zero L hL ω k,
    referenceDensityDiracDispersion_ne_zero L hL ω (k + p)]
  linear_combination -hadd

/-- Products of propagators for all insertions of one vertex into a fixed
cyclic ordering. The argument lists the cumulative offsets just before each
possible insertion. Before the insertion use g, and after it use h. -/
@[expose] noncomputable def referenceDensityCycleInsertionSum {A : Type*}
    (g h : A → ℂ) : List A → ℂ
  | [] => 0
  | a :: s => (g a * h a) * (s.map h).prod + g a * referenceDensityCycleInsertionSum g h s

/-- A reciprocal difference at the inserted vertex telescopes over the possible
insertion edges, leaving the original product and its common translate. -/
theorem referenceDensityCycleInsertionSum_mul {A : Type*} (g h : A → ℂ) (d : ℂ)
    (H : ∀ a, d * (g a * h a) = g a - h a) (s : List A) :
    d * referenceDensityCycleInsertionSum g h s = (s.map g).prod - (s.map h).prod := by
  induction s with
  | nil => simp [referenceDensityCycleInsertionSum]
  | cons a s ih =>
    simp only [referenceDensityCycleInsertionSum, List.map_cons, List.prod_cons, mul_add]
    rw [← mul_assoc, H, show d * (g a * referenceDensityCycleInsertionSum g h s) =
      g a * (d * referenceDensityCycleInsertionSum g h s) by ring, ih]
    ring

/-- The uncut loop-momentum sum over insertions of a nonzero transfer vanishes.
Summability of the shorter product justifies subtraction and lattice translation. -/
theorem referenceDensityUncutCycleInsertion_tsum_eq_zero_of_summable
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ 0)
    (s : List (ℤ × ℤ))
    (hs : Summable (fun k : ℤ × ℤ =>
      (s.map (fun a => referenceDensityUncutMultiplier L ω (k + a))).prod)) :
    (∑' k : ℤ × ℤ, referenceDensityCycleInsertionSum
      (fun a => referenceDensityUncutMultiplier L ω (k + a))
      (fun a => referenceDensityUncutMultiplier L ω (k + a + p)) s) = 0 := by
  let F (k : ℤ × ℤ) := (s.map (fun a => referenceDensityUncutMultiplier L ω (k + a))).prod
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight p
  have he (k : ℤ × ℤ) : e k = k + p := rfl
  have hshift : Summable (F ∘ e) := e.summable_iff.mpr hs
  let d := referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p)
  have hd : d ≠ 0 := referenceDensityPeriodicDiracDispersion_ne_zero L hL ω hp
  have hinsert (k : ℤ × ℤ) :
      d * referenceDensityCycleInsertionSum
        (fun a => referenceDensityUncutMultiplier L ω (k + a))
        (fun a => referenceDensityUncutMultiplier L ω (k + a + p)) s =
        F k - (F ∘ e) k := by
    rw [referenceDensityCycleInsertionSum_mul _ _ _ (fun a =>
      referenceDensityUncutMultiplier_ward L hL ω (k + a) p)]
    simp only [F, Function.comp_apply, he, add_right_comm]
  apply (mul_eq_zero.mp ?_).resolve_left hd
  rw [← tsum_mul_left]
  simp_rw [hinsert]
  rw [hs.tsum_sub hshift]
  change (∑' k, F k) - (∑' k, F (e k)) = 0
  rw [e.tsum_eq F, sub_self]

end TiltedIsing.Impl.RG
