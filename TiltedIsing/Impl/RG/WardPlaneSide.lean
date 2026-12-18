-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTestExistence
public import TiltedIsing.Impl.RG.WardExpansion
import Mathlib.Tactic

/-!
# The plane side of the tested identity

(`Packet8PlaneShellMultiplier`): the plane shell `packet9PlaneShell D g` of the coupled profile
pair is tested against a continuous multiplier `Dpl j i t` (the transform of the plane shell kernel
with one source at zero), with the pairing of the Ward multiplier input. From the Ward and ultraviolet multiplier inputs and the plane shell multiplier we prove, for every
real test function `ψ ∈ C_c^∞(B_r ∖ {0})` of the height momentum,
`∑'_j ∫ ψ Dpl_j + ∫ ψ UV + ... = ∫ ψ W` (`packet8_planeSide_tested`), the constant `(2π)⁻²` of the
plane pairing cancelling.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

noncomputable section

local notation "Plane" => HeightTestPlane

/-- **The plane shell multiplier.** `Dpl j i t` is a continuous multiplier of the native
momentum whose pairing with a real test `ψ` (pairing of the Ward multiplier input, `packet8PlanePairing`) is the plane
shell `j` of the run for the coupled profile pair `a₁ = c i`, `a₂ = c t` and the test profiles
`J₁, J₂` of `ψ` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). This is the tie of the plane kernel to the scalar shell that
`OnBandDecomposition.lean` leaves "to come"; being continuous, `Dpl` is determined
by these values on `U ∖ {0}` and, as `U` is a neighbourhood of `0`, at `0`. -/
def Packet8PlaneShellMultiplier (D : AdaptedInfraredCutoffData) (g : ℝ) (U : Set (ℝ × ℝ))
    (c : Fin 3 → Bool → ℂ) (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) : Prop :=
  (∀ j i t, Continuous (Dpl j i t)) ∧
  ∀ (j : ℕ) (i t : Fin 3) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    Packet8WardTestProfiles U ψ J₁ J₂ →
      packet9PlaneShell D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j =
        packet8PlanePairing ψ (Dpl j i t)

/-- The pairing of `ψ ∘ packet8ReflInv` with a multiplier `M` of the native momentum is
`(2π)⁻²` times the height-momentum integral of `ψ · M ∘ packet8Refl`. -/
theorem packet8PlanePairing_reflInv (ψ : Plane → ℝ) (M : ℝ × ℝ → ℂ) :
    packet8PlanePairing (fun k => ψ (packet8ReflInv k)) M =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p : Plane, (ψ p : ℂ) * M (packet8Refl p) := by
  unfold packet8PlanePairing
  congr 1
  rw [← integral_comp_packet8Refl (fun k => ((ψ (packet8ReflInv k) : ℝ) : ℂ) * M k)]
  simp only [packet8ReflInv_packet8Refl]

/-- **The plane side of the tested identity.** For a continuous plane shell multiplier `Dpl`
and the Ward and ultraviolet multiplier inputs at `U = packet8NativeBall r`, there are a mixed constant `κ`, a
measurable ultraviolet multiplier `UV` with `‖UV k - UV 0‖ ≤ K ‖k‖` on `U`, such that for every
`ψ ∈ C_c^∞(B_r ∖ {0})` the shell series of integrals `∫ ψ (Dpl j) ∘ packet8Refl` is absolutely
summable and, with the coupled ultraviolet and Ward multipliers,
`∑'_j ∫ ψ Dpl_j + ∫ ψ UVc = ∫ ψ Wc`. -/
theorem packet8_planeSide_tested {D : AdaptedInfraredCutoffData} {g : ℝ} {r : ℝ}
    (c : Fin 3 → Bool → ℂ) (hW : Packet8WardMultiplierInput D g (packet8NativeBall r))
    (hUV : Packet8UVMultiplierInput D g (packet8NativeBall r))
    {Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hP5 : Packet8PlaneShellMultiplier D g (packet8NativeBall r) c Dpl) :
    ∃ (κ : Bool → ℂ) (UV : Bool → Bool → ℝ × ℝ → ℂ) (K : ℝ), 0 ≤ K ∧
      (∀ ω₁ ω₂, Measurable (UV ω₁ ω₂)) ∧
      (∀ ω₁ ω₂, ∀ k ∈ packet8NativeBall r, ‖UV ω₁ ω₂ k - UV ω₁ ω₂ 0‖ ≤ K * ‖k‖) ∧
      ∀ (i t : Fin 3) (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball (0 : Plane) r \ {0} →
        Summable (fun j => ‖∫ p : Plane, (ψ p : ℂ) * Dpl j i t (packet8Refl p)‖) ∧
        (∑' j, ∫ p : Plane, (ψ p : ℂ) * Dpl j i t (packet8Refl p)) +
          (∫ p : Plane, (ψ p : ℂ) *
            ∑ ω₁, ∑ ω₂, c i ω₁ * c t ω₂ * UV ω₁ ω₂ (packet8Refl p)) =
        ∫ p : Plane, (ψ p : ℂ) * packet8WardCoupled D g κ c i t (packet8Refl p) := by
  obtain ⟨κ, hκ⟩ := packet8WardInput_coupled hW c
  obtain ⟨UV, K, hK, hUVm, hUVtie, hUVlip⟩ := hUV
  refine ⟨κ, UV, K, hK, hUVm, hUVlip, fun i t ψ hψ hc hs => ?_⟩
  obtain ⟨J₁, J₂, hJ⟩ := exists_packet8WardTestProfiles hψ hc hs
  obtain ⟨hsum, heq⟩ := hκ i t _ J₁ J₂ hJ
  have hUVe := hUVtie (c i) (c t) _ J₁ J₂ hJ
  have hshell : ∀ j, packet9PlaneShell D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j =
      packet8PlanePairing (fun k => ψ (packet8ReflInv k)) (Dpl j i t) := fun j =>
    hP5.2 j i t _ J₁ J₂ hJ
  rw [hUVe] at heq
  simp only [hshell, packet8PlanePairing_reflInv] at hsum heq
  set a : ℂ := (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact inv_ne_zero (by exact_mod_cast (by positivity : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0))
  have hnorm : 0 < ‖a‖ := norm_pos_iff.2 ha0
  refine ⟨?_, ?_⟩
  · have h2 : Summable fun j => ‖a‖⁻¹ * ‖a * ∫ p : Plane, (ψ p : ℂ) * Dpl j i t (packet8Refl p)‖ :=
      hsum.mul_left _
    refine h2.congr fun j => ?_
    rw [norm_mul, ← mul_assoc, inv_mul_cancel₀ hnorm.ne', one_mul]
  · rw [tsum_mul_left, ← mul_add] at heq
    exact mul_left_cancel₀ ha0 heq

end

end TiltedIsing.Impl.RG.Weak51

