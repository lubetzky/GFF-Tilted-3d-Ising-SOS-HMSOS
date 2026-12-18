-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredLocalizationOperator
public import TiltedIsing.Impl.RG.ShortMemorySpatialInfinite
import Mathlib.Tactic

/-!
# Dual Taylor localization for prescribed-history trees

Theorem 5.17 [`thm:conditional-renormalized-trees`]. We evaluate spatial
kernels against tests on continuous field positions. This retains local
linear monomials as derivatives of evaluation, rather than assigning them
an artificial summable lattice kernel. On Fourier tests the dual operation
below is exactly the ordered Taylor operator already used by the recursion.
The anchor is the first external field; both quadratic orders and all
quartic permutations are included.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Continuous positions are needed for the local linear monomials and
Taylor insertions (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). Endpoints still sum over
lattice positions, and propagators use their continuous interpolation. -/
abbrev RenormalizedPositions (n : ℕ) := Fin n → ℝ × ℝ

/-- A test for an ordered n-field kernel (§5.4.1 [`sec:infrared-scales`]). -/
abbrev RenormalizedTest (n : ℕ) := RenormalizedPositions n → ℂ

/-- Collapse every external position to the first one (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def renormalizedCollapsed {k : ℕ} (x : RenormalizedPositions (k + 1)) :
    RenormalizedPositions (k + 1) := fun _ => x 0

/-- The path from the diagonal to the actual external positions.
Only relative coordinates vary (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def renormalizedTaylorPath {k : ℕ} (x : RenormalizedPositions (k + 1))
    (t : ℝ) : RenormalizedPositions (k + 1) := fun i => x 0 + t • (x i - x 0)

/-- Dual ordered localization. The quadratic linear part is the directional
Taylor derivative of the test, and the quartic part is evaluation on the
diagonal. There is no constant-sector subtraction (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def renormalizedTestLocalization :
    (n : ℕ) → (Fin n → Fin 4) → RenormalizedTest n → RenormalizedTest n
  | 2, α, F => if InfraredQuadraticLabels α then
      fun x => F (renormalizedCollapsed x) + deriv (fun t => F (renormalizedTaylorPath x t)) 0
      else 0
  | 4, α, F => if Function.Injective α then fun x => F (renormalizedCollapsed x) else 0
  | _, _, _ => 0

/-- R is the dual of 1 − L, including at nested spatial contractions
( and GMT20 §6.3, arXiv:1904.07526, item (4)). -/
@[expose] noncomputable def renormalizedTestRemainder (n : ℕ) (α : Fin n → Fin 4)
    (F : RenormalizedTest n) : RenormalizedTest n :=
  fun x => F x - renormalizedTestLocalization n α F x

/-- Translation-invariant Fourier test, with the first field anchored
(§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def renormalizedFourierTest {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) : RenormalizedTest (k + 1) :=
  fun x => Complex.exp (Complex.I *
    ((∑ i, sourceMomentumDot (q i) (x i - x 0) : ℝ) : ℂ))

/-- The actual relative phase of an ordered continuous tuple. -/
@[expose] def renormalizedFourierPhase {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) (x : RenormalizedPositions (k + 1)) : ℝ :=
  ∑ i, sourceMomentumDot (q i) (x i - x 0)

/-- Along the Taylor path the Fourier phase scales linearly. -/
theorem renormalizedFourierTest_path {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) (x : RenormalizedPositions (k + 1)) (t : ℝ) :
    renormalizedFourierTest q (renormalizedTaylorPath x t) =
      Complex.exp (Complex.I * ((t * renormalizedFourierPhase q x : ℝ) : ℂ)) := by
  unfold renormalizedFourierTest
  congr 2
  norm_cast
  simp only [renormalizedFourierPhase, renormalizedTaylorPath, sub_self, smul_zero,
    add_zero, add_sub_cancel_left, sourceMomentumDot, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact derivative, fixing the sign and factor i of the local linear jet. -/
theorem renormalizedFourierTest_path_deriv {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) (x : RenormalizedPositions (k + 1)) :
    deriv (fun t => renormalizedFourierTest q (renormalizedTaylorPath x t)) 0 =
      Complex.I * (renormalizedFourierPhase q x : ℂ) := by
  simp_rw [renormalizedFourierTest_path]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const
    (renormalizedFourierPhase q x)).ofReal_comp.const_mul Complex.I).cexp
  simpa using h.deriv

/-- Dual quadratic R is the second-order phase remainder for every
same-flavor black/white ordering. This identity holds before any spatial sum. -/
theorem renormalizedTestRemainder_quadratic
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (q : Fin 2 → ℝ × ℝ) (x : RenormalizedPositions 2) :
    renormalizedTestRemainder 2 α (renormalizedFourierTest q) x =
      shortMemoryLocalizationPhase 2 (renormalizedFourierPhase q x) := by
  unfold renormalizedTestRemainder
  simp only [renormalizedTestLocalization, hα, ite_true]
  rw [renormalizedFourierTest_path_deriv]
  simp [renormalizedFourierTest, renormalizedCollapsed, renormalizedFourierPhase,
    shortMemoryLocalizationPhase, sourceMomentumDot, sub_add_eq_sub_sub]

/-- Dual quartic R is the first-order phase remainder for every ordering
of the four different labels. -/
theorem renormalizedTestRemainder_quartic
    (α : Fin 4 → Fin 4) (hα : Function.Injective α)
    (q : Fin 4 → ℝ × ℝ) (x : RenormalizedPositions 4) :
    renormalizedTestRemainder 4 α (renormalizedFourierTest q) x =
      shortMemoryLocalizationPhase 1 (renormalizedFourierPhase q x) := by
  simp [renormalizedTestRemainder, renormalizedTestLocalization, hα,
    renormalizedFourierTest, renormalizedCollapsed, renormalizedFourierPhase,
    shortMemoryLocalizationPhase, sourceMomentumDot]

/-- The continuous Fourier test restricts to the lattice Fourier phase. -/
theorem renormalizedFourierTest_lattice {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) (x : RGAnchoredPositionTuple k) :
    renormalizedFourierTest q (fun i => rgIntegerDisplacement (x.1 i)) =
      rgOrderedKernelFourierPhase q x := by
  simp [renormalizedFourierTest, rgOrderedKernelFourierPhase, x.property,
    rgIntegerDisplacement]

end TiltedIsing.Impl.RG
