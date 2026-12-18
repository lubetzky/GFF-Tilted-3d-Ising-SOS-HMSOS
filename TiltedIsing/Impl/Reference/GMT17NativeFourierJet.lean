-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Finite Fourier moments of the native kinetic jets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem character_fst_hasDerivAt (t q : ℝ) (r : Position) :
    HasDerivAt (fun y => positionCharacter (y, q) r)
      ((r.1 : ℂ) * Complex.I * positionCharacter (t, q) r) t := by
  have h := (((hasDerivAt_id t).mul_const (r.1 : ℝ)).add_const
    (q * (r.2 : ℝ))).ofReal_comp
  have he := (h.mul_const Complex.I).cexp
  convert he using 1 <;> simp [positionCharacter, mul_comm, mul_left_comm, mul_assoc]

private theorem character_snd_hasDerivAt (q t : ℝ) (r : Position) :
    HasDerivAt (fun y => positionCharacter (q, y) r)
      ((r.2 : ℂ) * Complex.I * positionCharacter (q, t) r) t := by
  have h := (((hasDerivAt_id t).mul_const (r.2 : ℝ)).const_add
    (q * (r.1 : ℝ))).ofReal_comp
  have he := (h.mul_const Complex.I).cexp
  convert he using 1 <;> simp [positionCharacter, mul_comm, mul_left_comm, mul_assoc]

/-- The k₁ derivative in (6.17) inserts +i r₁ into the actual antisymmetric
kernel, for the Fourier convention (r=x-y) of (6.13) and (6.18). -/
theorem kineticA_eq_moment (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) :
    kineticA n V γ =
      ∑ r ∈ relativePositions n,
        liftWeight n r * ((r.1 : ℂ) * Complex.I * positionCharacter (fermiPoint γ) r) *
          rootedQuadratic n V γ r := by
  unfold kineticA quadraticSymbol
  apply (HasDerivAt.fun_sum ?_).deriv
  intro r _
  exact (((character_fst_hasDerivAt (fermiPoint γ).1 (fermiPoint γ).2 r).const_mul
    (liftWeight n r)).mul_const (rootedQuadratic n V γ r))

/-- The k₂ derivative in (6.17) inserts +i r₂, with the same Fourier sign. -/
theorem kineticB_eq_moment (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) :
    kineticB n V γ =
      ∑ r ∈ relativePositions n,
        liftWeight n r * ((r.2 : ℂ) * Complex.I * positionCharacter (fermiPoint γ) r) *
          rootedQuadratic n V γ r := by
  unfold kineticB quadraticSymbol
  apply (HasDerivAt.fun_sum ?_).deriv
  intro r _
  exact (((character_snd_hasDerivAt (fermiPoint γ).1 (fermiPoint γ).2 r).const_mul
    (liftWeight n r)).mul_const (rootedQuadratic n V γ r))

end TiltedIsing.Impl.Reference.GMT17Native
