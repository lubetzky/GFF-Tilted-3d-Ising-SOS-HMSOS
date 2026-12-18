-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareProjection
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TiltedIsing.External.Defs.GMT17NativeLeg
import Mathlib.Tactic

/-! # Ordered kernels and massless quadratic localization of GMT17

(6.5) has no external factorial. The kernel below divides the ordered
monomial coordinate by the number of orderings and restores the sign on
each ordering by a determinant of Kronecker symbols. The Fermi phase in
(6.5) is then stripped. The finite Fourier interpolation uses the average
of the two centered lifts at the boundary of the displacement cell. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- Kronecker matrix from the ordered legs to the increasing order of a
monomial's generator set. -/
def orderingMatrix (n : ℕ) {k : ℕ} (w : Fin k → Leg)
    (S : Finset (Fin (4 * pairCount n))) (hS : S.card = k) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j =>
    if fieldIndex (reduceSite n (w i).1) (w i).2 = S.orderEmbOfFin hS j then 1 else 0

/-- Actual antisymmetric coefficient in (6.5)–(6.6), with the Fermi phases
stripped and with the signed lift of each field to the lattice. -/
noncomputable def phaseStrippedKernel (n : ℕ) (V : Alg (pairCount n)) {k : ℕ}
    (w : Fin k → Leg) : ℂ :=
  ((k.factorial : ℂ)⁻¹ * ∏ i, seamSign n (w i).1 / fermiPhase (w i).2 (w i).1) *
    ∑ S : Finset (Fin (4 * pairCount n)), if hS : S.card = k then
      (TwoBlock.basis (pairCount n)).coord S V * (orderingMatrix n w S hS).det else 0

private theorem orderingMatrix_perm (n : ℕ) {k : ℕ} (w : Fin k → Leg)
    (σ : Equiv.Perm (Fin k)) (S : Finset (Fin (4 * pairCount n))) (hS : S.card = k) :
    orderingMatrix n (w ∘ σ) S hS = (orderingMatrix n w S hS).submatrix σ id := by
  ext i j
  rfl

/-- GMT17 (6.6), with the signed lifted positions as part of each leg. -/
theorem phaseStrippedKernel_perm (n : ℕ) (V : Alg (pairCount n)) {k : ℕ}
    (w : Fin k → Leg) (σ : Equiv.Perm (Fin k)) :
    phaseStrippedKernel n V (w ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * phaseStrippedKernel n V w := by
  classical
  unfold phaseStrippedKernel
  rw [show (∏ i, seamSign n ((w ∘ σ) i).1 / fermiPhase ((w ∘ σ) i).2 ((w ∘ σ) i).1) =
      ∏ i, seamSign n (w i).1 / fermiPhase (w i).2 (w i).1 from
        Fintype.prod_equiv σ _ _ (fun i => rfl)]
  have hterm (S : Finset (Fin (4 * pairCount n))) :
      (if hS : S.card = k then (TwoBlock.basis (pairCount n)).coord S V *
        (orderingMatrix n (w ∘ σ) S hS).det else 0) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (if hS : S.card = k then (TwoBlock.basis (pairCount n)).coord S V *
          (orderingMatrix n w S hS).det else 0) := by
    split_ifs
    · rw [orderingMatrix_perm, Matrix.det_permute]
      ring
    · simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

theorem phaseStrippedKernel_bare_two (n : ℕ) (v : ℝ) (w : Fin 2 → Leg) :
    phaseStrippedKernel n (barePotential n v) w = 0 := by
  classical
  unfold phaseStrippedKernel
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro S _
  split_ifs with h
  · rw [barePotential_lowCoord n v S (by omega), zero_mul]
  · rfl

/-- The symmetric set of centered displacements used in the finite
interpolation of the plane localization (6.17). -/
def relativePositions (n : ℕ) : Finset Position :=
  let a : ℤ := n + 2
  (Finset.Icc (-a) a).product (Finset.Icc (-a) a)

/-- At a boundary displacement both centered lifts are counted with weight
one half in that coordinate. -/
noncomputable def liftWeight (n : ℕ) (r : Position) : ℂ :=
  (if |r.1| = (n : ℤ) + 2 then 1 / 2 else 1) *
    (if |r.2| = (n : ℤ) + 2 then 1 / 2 else 1)

/-- The diagonal (K_{2,(gamma,gamma)}(x-y)) with first site zero
and second site −r. -/
noncomputable def rootedQuadratic (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4)
    (r : Position) : ℂ :=
  phaseStrippedKernel n V (![(0, γ), (-r, γ)] : Fin 2 → Leg)

/-- The finite Fourier polynomial for the diagonal part of (6.17).
The sign is positive, as in the definition of (widehat K_2) following (6.18). -/
noncomputable def quadraticSymbol (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4)
    (p : ℝ × ℝ) : ℂ :=
  ∑ r ∈ relativePositions n, liftWeight n r * positionCharacter p r * rootedQuadratic n V γ r

/-- First kinetic coefficient in (6.17), evaluated at the Fermi point. -/
noncomputable def kineticA (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) : ℂ :=
  deriv (fun t => quadraticSymbol n V γ (t, (fermiPoint γ).2)) (fermiPoint γ).1

/-- Second kinetic coefficient in (6.17), evaluated at the Fermi point. -/
noncomputable def kineticB (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) : ℂ :=
  deriv (fun t => quadraticSymbol n V γ ((fermiPoint γ).1, t)) (fermiPoint γ).2

/-- Sine reinsertion from (6.17). At mass zero the local diagonal constant
term drops out of the exterior bilinear by antisymmetry. -/
noncomputable def kineticSymbol (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4)
    (p : ℝ × ℝ) : ℂ :=
  kineticA n V γ * (Real.sin p.1 : ℂ) + kineticB n V γ * (Real.sin p.2 : ℂ)

/-- The coefficient extracted from component 1 in (6.21).
Since the coefficient of sin p₁ is +i z, multiply it by −i. -/
noncomputable def ratio (n : ℕ) (V : Alg (pairCount n)) : ℂ :=
  -Complex.I * kineticA n V 0

/-- The scalar field update (6.40), applied to the potential on its input scale. -/
noncomputable def wavefunctionAfter (n : ℕ) (Z : ℂ) (V : Alg (pairCount n)) : ℂ :=
  Z * (1 + ratio n V)

theorem quadraticSymbol_bare (n : ℕ) (v : ℝ) (γ : Fin 4) (p : ℝ × ℝ) :
    quadraticSymbol n (barePotential n v) γ p = 0 := by
  simp [quadraticSymbol, rootedQuadratic, phaseStrippedKernel_bare_two]

theorem ratio_bare (n : ℕ) (v : ℝ) : ratio n (barePotential n v) = 0 := by
  simp [ratio, kineticA, quadraticSymbol_bare]

theorem wavefunctionAfter_bare (n : ℕ) (v : ℝ) :
    wavefunctionAfter n initialZ (barePotential n v) = 1 := by
  simp [wavefunctionAfter, initialZ, ratio_bare]

/-- Quartic normalization of (6.49) at the bare step, using its actual
finite constant-field coefficient and kinetic extraction. -/
theorem normalizedQuartic_bare (n : ℕ) (v : ℝ) :
    finiteQuarticReadout n (barePotential n v) / (1 + ratio n (barePotential n v)) ^ 2 = (v : ℂ) := by
  simp [finiteQuarticReadout_bare, ratio_bare]

end TiltedIsing.Impl.Reference.GMT17Native
