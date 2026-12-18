-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.Reference.C3WardProfileInsertion
import TiltedIsing.Impl.RG.ReferenceRunFourSource

/-! # The labelled Ward insertions in the signed reference run -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference
open scoped SchwartzMap

/-- The two periodized Ward insertions give the actual signed source term
at every finite UV cutoff, with the initial density of each label included once. -/
theorem packet8WardSignedUVSourceTerm_eq
    (D : AdaptedInfraredCutoffData) (g : ℝ) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (b₁ b₂ : Bool) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (t : Fin 2 → ℂ) :
    gmt20SignedUVSourceTerm (packet7C3Parameters D) packet7C3UVProfile L N
      (packet9BareProfileFourier (packet8CoupledProfiles (Pi.single b₁ 1)
        (Pi.single b₂ 1) J₁ J₂) (packet9InitialDensity D g)) t =
      t 0 • packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b₁)
        (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)) +
      t 1 • packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b₂)
        (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)) := by
  let P := packet7C3Parameters D
  let n := packet9InitialDensity D g
  have hlabel (b : Bool) (w : ℤˣ) :
      (decide (w = 1) = b) ↔ w = packet8ChiralitySign b := by
    rcases Int.units_eq_one_or w with rfl | rfl <;> cases b <;>
      simp [packet8ChiralitySign]
  have hcoeff (b : Bool) (J : 𝓢(ReferenceSamplingPlane, ℂ)) (w : ℤˣ) (k : ℝ × ℝ) :
      (Pi.single b 1 : Bool → ℂ) (decide (w = 1)) * packet8ProfileBase J n w k =
        (n (packet8ChiralitySign b))⁻¹ *
          (if w = packet8ChiralitySign b then packet8ProfileFourier J k else 0) := by
    by_cases hw : w = packet8ChiralitySign b
    · subst w
      have hb := (hlabel b (packet8ChiralitySign b)).mpr rfl
      simp only [Pi.single_apply, hb, ite_true, one_mul, packet8ProfileBase,
        packet8ProfileFourier]
    · simp [mt (hlabel b w).mp hw, hw]
  have hinsert (b : Bool) (J : 𝓢(ReferenceSamplingPlane, ℂ)) :
      gmt20NativeProfileInsertion P packet7C3UVProfile L N
        (fun w k => (Pi.single b 1 : Bool → ℂ) (decide (w = 1)) * packet8ProfileBase J n w k) =
      packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b)
        (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J)) := by
    rw [packet7C3WardTestedDensity_eq_normalizedProfileInsertion _ _ _ hL]
    rw [packet7C3WardInitialDensity_real]
    change _ = (n (packet8ChiralitySign b))⁻¹ • gmt20NativeProfileInsertion P
      packet7C3UVProfile L N (fun w k => if w = packet8ChiralitySign b then
        packet8ProfileFourier J k else 0)
    simp only [gmt20NativeProfileInsertion, hcoeff, mul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun w _ => ?_
    rw [smul_comm]
  unfold gmt20SignedUVSourceTerm
  rw [Fin.sum_univ_two]
  have h₁ := funext fun w => funext fun k =>
    packet9BareProfileFourier_coupled_zero n (Pi.single b₁ 1) (Pi.single b₂ 1) J₁ J₂ w k
  have h₂ := funext fun w => funext fun k =>
    packet9BareProfileFourier_coupled_one n (Pi.single b₁ 1) (Pi.single b₂ 1) J₁ J₂ w k
  rw [h₁, h₂, hinsert, hinsert]

end TiltedIsing.Impl.RG.Weak51
