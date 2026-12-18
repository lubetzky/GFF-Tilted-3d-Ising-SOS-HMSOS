-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Massless plane localization of the native kernels

The degree index `m` represents the positive even degree `2(m+1)`.
The arrays store the coefficients of (6.5)–(6.6), with the external
Fermi phases removed. Equation (6.17) uses the positive transform of
the kernel at the Fermi point and the negative character for the fields.
The diagonal first moment is therefore taken at the displacement
`x-y`, with the first site anchored at zero.

At `h = 0` the bare quadratic kernel vanishes. At `h ≤ -1` the separated
slow supports eliminate the off-diagonal local terms of (6.17), as in
Claim 1. Diagonal constants vanish by anticommutation. The mass term
from `P₁` vanishes in the `P₀` sector.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- All positive even plane kernels in the convention of (6.5). -/
abbrev PlaneKernel := (m : ℕ) → (Fin (2 * (m + 1)) → Leg) → ℂ

/-- Antisymmetry in simultaneous site and color slots, as in (6.6). -/
def PlaneAlternating (K : PlaneKernel) : Prop :=
  ∀ m w (σ : Equiv.Perm (Fin (2 * (m + 1)))),
    K m (w ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * K m w

/-- Translation covariance of the phase-stripped kernels (6.13)–(6.14). -/
def PlaneTranslationInvariant (K : PlaneKernel) : Prop :=
  ∀ m w (t : Position), K m (fun i => ((w i).1 + t, (w i).2)) = K m w

/-- The infinite-volume bare plaquette and proper contours of
(2.22), (2.43)–(2.44), (2.48), and (2.52), in the coordinate (6.50). -/
noncomputable def planeBare (a : ℝ) : PlaneKernel
  | 0, _ => 0
  | 1, w => planeBareQuarticKernel (bareCoordinate a) w
  | m + 2, w => planeBareHigherKernel (bareCoordinate a) (m + 3) 0 w

/-- The phase-stripped diagonal kernel at separation `r = x-y`. -/
def planeRootedQuadratic (K : PlaneKernel) (γ : Fin 4) (r : Position) : ℂ :=
  K 0 ![(0, γ), (-r, γ)]

/-- The first-moment summand of the derivative of the positive Fourier
transform in (6.17), at the Fermi point. -/
noncomputable def planeSineTerm (K : PlaneKernel) (γ : Fin 4)
    (coordinate : Position → ℤ) (r : Position) : ℂ :=
  (Complex.I * (coordinate r : ℂ)) * fermiPhase γ r * planeRootedQuadratic K γ r

/-- The signed sum over the color permutations at fixed relative
placements in (6.33). -/
noncomputable def planeQuarticTerm (K : PlaneKernel) (x : Position × Position × Position) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4),
    let w := localizedQuarticWord x.1 x.2.1 x.2.2 σ
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * K 1 w * ∏ i, fermiPhase (w i).2 (w i).1

/-- Spatial convergence for the plane readouts. In particular the
diagonal Fourier kernel and its two first moments exist separately. -/
def PlaneReadoutsSummable (K : PlaneKernel) : Prop :=
  Summable (planeQuarticTerm K) ∧
  ∀ γ : Fin 4,
    Summable (planeRootedQuadratic K γ) ∧
    Summable (planeSineTerm K γ Prod.fst) ∧
    Summable (planeSineTerm K γ Prod.snd)

/-- The two coefficients of the diagonal sine jet (6.17). -/
noncomputable def planeKineticA (K : PlaneKernel) (γ : Fin 4) : ℂ :=
  ∑' r, planeSineTerm K γ Prod.fst r

/-- The second-direction coefficient in (6.17). -/
noncomputable def planeKineticB (K : PlaneKernel) (γ : Fin 4) : ℂ :=
  ∑' r, planeSineTerm K γ Prod.snd r

/-- The ordered quartic coefficient (6.22), (6.33). -/
noncomputable def planeEll (K : PlaneKernel) : ℂ :=
  ∑' x, planeQuarticTerm K x

/-- The scalar from the first entry of (6.21) and (6.40).
The prefactor of the first sine is `+i z`. -/
noncomputable def planeRatio (K : PlaneKernel) : ℂ :=
  -Complex.I * planeKineticA K 0

/-- The diagonal form of Claim 1, with the signs of (6.21) and (B.8).
Lean indices 0 and 2 correspond to paper labels 1 and 3. -/
def PlaneKineticForm (K : PlaneKernel) : Prop :=
  (planeRatio K).im = 0 ∧
  ∀ γ : Fin 4, planeKineticA K γ = Complex.I * planeRatio K ∧
    planeKineticB K γ = (if plusChirality γ then -1 else 1) * planeRatio K

/-- The lattice symmetric-difference stencil in (6.10). -/
def planeDifferenceWeight (e x : Position) : ℂ :=
  (if x = e then 1 else 0) - (if x = -e then 1 else 0)

/-- The phase-stripped kernel of the diagonal quadratic local action.
Writing a symmetric-difference monomial as an alternating kernel produces
the same contribution from the two leg orderings. The remaining half
is the half in the symmetric lattice derivative. -/
noncomputable def planeKineticKernel (K : PlaneKernel) (w : Fin 2 → Leg) : ℂ :=
  if (w 0).2 = (w 1).2 then
    let x := (w 1).1 - (w 0).1
    let γ := (w 0).2
    (Complex.I / 2) *
      (planeKineticA K γ * planeDifferenceWeight e₁ x +
        planeKineticB K γ * planeDifferenceWeight e₂ x) /
      (fermiPhase (w 0).2 (w 0).1 * fermiPhase (w 1).2 (w 1).1)
  else 0

/-- Equation (6.46) in the fields normalized by the outgoing field
strength of the incoming potential. The subtraction removes only the
kinetic local term. The localized quartic and the quartic remainder
together give the full incoming degree-four kernel. -/
noncomputable def planePrepared (K : PlaneKernel) : PlaneKernel
  | 0, w => (1 + planeRatio K)⁻¹ * (K 0 w - planeKineticKernel K w)
  | m + 1, w => (1 + planeRatio K)⁻¹ ^ (m + 2) * K (m + 1) w

/-- The normalized quartic of (6.49), at the scale of `K`. -/
noncomputable def planeNormalizedQuartic (K : PlaneKernel) : ℂ :=
  planeEll K / (1 + planeRatio K) ^ 2

@[simp] theorem planeRootedQuadratic_bare (a : ℝ) (γ : Fin 4) (r : Position) :
    planeRootedQuadratic (planeBare a) γ r = 0 := rfl

@[simp] theorem planeRatio_bare (a : ℝ) : planeRatio (planeBare a) = 0 := by
  simp [planeRatio, planeKineticA, planeSineTerm]

@[simp] theorem planeBare_zero : planeBare 0 = 0 := by
  funext m w
  rcases m with _ | _ | m
  · rfl
  · simp [planeBare, planeBareQuarticKernel, bareCoordinate, plaquetteActivity]
  · simp [planeBare, planeBareHigherKernel, bareCoordinate, plaquetteActivity]

@[simp] theorem planeKineticA_zero (γ : Fin 4) : planeKineticA 0 γ = 0 := by
  simp [planeKineticA, planeSineTerm, planeRootedQuadratic]

@[simp] theorem planeKineticB_zero (γ : Fin 4) : planeKineticB 0 γ = 0 := by
  simp [planeKineticB, planeSineTerm, planeRootedQuadratic]

@[simp] theorem planeRatio_zero : planeRatio 0 = 0 := by simp [planeRatio]

@[simp] theorem planeEll_zero : planeEll 0 = 0 := by simp [planeEll, planeQuarticTerm]

@[simp] theorem planePrepared_zero : planePrepared 0 = 0 := by
  funext m w
  cases m with
  | zero => simp [planePrepared, planeKineticKernel]
  | succ m => simp [planePrepared]

end TiltedIsing.Impl.Reference.GMT17Native
