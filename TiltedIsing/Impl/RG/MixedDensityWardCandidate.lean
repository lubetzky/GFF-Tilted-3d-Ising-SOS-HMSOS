-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Mixed densities in the reference Ward system

GMTH17 (5.8), (5.10)–(5.11), arXiv:1612.01274. The candidate
states the two equations on the paper's Fourier multipliers.
Its physical momentum has phase exp(i p·x) and measure dp/(2π)².
The two equations also make sense in GMT20's adapted coordinates,
after identifying the dispersion, source normalization and Ward
multipliers of the two regularizations.
-/

public section

open Filter Set
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- GMTH17 (3.10), with true denoting positive chirality. -/
@[expose] noncomputable def gmth17DensityDispersion (chirality : Bool)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let s : ℂ := if chirality then 1 else -1
  (-Complex.I - s) * (p 0 : ℂ) + (-Complex.I + s) * (p 1 : ℂ)

/-- The two scalar equalities in the density Ward system, in a
common momentum chart and with the source normalization included. -/
@[expose] def ReferenceDensityWardSystem
    (D S : Bool → EuclideanSpace ℝ (Fin 2) → ℂ)
    (mixed : Bool → EuclideanSpace ℝ (Fin 2) → ℂ)
    (a : EuclideanSpace ℝ (Fin 2) → ℂ) (c : ℂ) : Prop :=
  ∀ chirality p, p ≠ 0 →
    D chirality p * S chirality p - a p * D (!chirality) p * mixed chirality p + c * D (!chirality) p = 0 ∧
      D (!chirality) p * mixed chirality p - a p * D chirality p * S chirality p = 0

/-- GMTH17 (5.1)–(5.8), in physical momentum. The potential uses
`exp(−ip·x)` and has unit integral. `mixed ω` has second chirality ω. -/
structure GMTH17DensityReadout where
  coupling : ℝ
  Z : {z : ℝ // 0 < z}
  Z₁ : ℝ
  vHat : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ
  vHat_zero : vHat 0 = 1
  same : Bool → EuclideanSpace ℝ (Fin 2) → ℂ
  mixed : Bool → EuclideanSpace ℝ (Fin 2) → ℂ

/-- Candidate for the two density Ward equations (5.11).
The uniform condition records the nonsingular domain of (5.10)
and of the two-by-two Ward system. -/
@[expose] def GMTH17MixedDensityWardCandidate
    (Q : GMTH17DensityReadout)
    (_hSmall : ∃ r : ℝ, r < 1 ∧ ∀ p,
      ‖((-Q.coupling / (8 * Real.pi) : ℝ) : ℂ) * Q.vHat p‖ ≤ r) : Prop :=
  ReferenceDensityWardSystem gmth17DensityDispersion Q.same Q.mixed
    (fun p => ((-Q.coupling / (8 * Real.pi) : ℝ) : ℂ) * Q.vHat p)
    ((Q.Z₁ ^ 2 / (8 * Real.pi * Q.Z.val ^ 2) : ℝ) : ℂ)

end TiltedIsing.Impl.RG
