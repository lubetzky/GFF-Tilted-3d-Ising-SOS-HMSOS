-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # Both external fields in a sampled quadratic endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. In the sampled black Fourier substitution the
character factor of the displacement cancels the black gauge, leaving
the plane wave at the shifted momentum. -/
theorem witnessEndpoint_sampledBlackExternalShift
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (l : FiniteVolumeBBFGridLeg Γ) (a : FiniteVolumeBBFGrid Γ) (z : ℤ × ℤ) :
    (τ l.1 z)⁻¹ * finiteVolumeBBFGridBlack Γ τ (l.1, l.2.1, l.2.2 + (z : Q[Γ])) a =
      Complex.exp (Complex.I * (momentumPairing (finiteVolumeBBFGridMomentum Γ τ a)
        (rgIntegerDisplacement z) : ℂ)) * finiteVolumeBBFGridBlack Γ τ l a := by
  have hwave : Complex.exp (Complex.I * (momentumPairing (finiteVolumeBBFGridMomentum Γ τ a)
      (rgIntegerDisplacement z) : ℂ)) = (τ a.1 z)⁻¹ * a.2 (z : Q[Γ]) :=
    infraredShiftedCharacter_planeWave Γ (τ a.1) (hτ a.1) a.2 z
  by_cases h : l.1 = a.1
  · simp only [finiteVolumeBBFGridBlack, h, ite_true, hwave, AddChar.map_add_eq_mul]
    ring
  · simp [finiteVolumeBBFGridBlack, h]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The sampled white Fourier substitution has the
inverse shifted plane wave. This sign agrees with the white gauge on
the contracted slots. -/
theorem witnessEndpoint_sampledWhiteExternalShift
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (l : FiniteVolumeBBFGridLeg Γ) (a : FiniteVolumeBBFGrid Γ) (z : ℤ × ℤ) :
    τ l.1 z * finiteVolumeBBFGridWhite Γ τ (l.1, l.2.1, l.2.2 + (z : Q[Γ])) a =
      Complex.exp (-(Complex.I * (momentumPairing (finiteVolumeBBFGridMomentum Γ τ a)
        (rgIntegerDisplacement z) : ℂ))) * finiteVolumeBBFGridWhite Γ τ l a := by
  have hwave : Complex.exp (Complex.I * (momentumPairing (finiteVolumeBBFGridMomentum Γ τ a)
      (rgIntegerDisplacement z) : ℂ)) = (τ a.1 z)⁻¹ * a.2 (z : Q[Γ]) :=
    infraredShiftedCharacter_planeWave Γ (τ a.1) (hτ a.1) a.2 z
  by_cases h : l.1 = a.1
  · simp only [finiteVolumeBBFGridWhite, h, ite_true, Complex.exp_neg, hwave,
      AddChar.map_add_eq_mul, mul_inv_rev, inv_inv]
    ring
  · simp [finiteVolumeBBFGridWhite, h]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Shift the two external fields of a signed
quadratic coefficient. In its Fourier readout both displacement
factors are quasi-momentum phases, even at a singular character.
The defect is paid by the sum of both displaced field distances. -/
theorem witnessEndpoint_sampledQuadraticExternalShift
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (l r : FiniteVolumeBBFGridLeg Γ) (a b : FiniteVolumeBBFGrid Γ)
    (z w : ℤ × ℤ) :
    let p := finiteVolumeBBFGridMomentum Γ τ a
    let q := finiteVolumeBBFGridMomentum Γ τ b
    let phase := Complex.exp (Complex.I * (sourceEndpointPhase p q
      (rgIntegerDisplacement z) (rgIntegerDisplacement w) : ℂ))
    ((τ l.1 z)⁻¹ * finiteVolumeBBFGridBlack Γ τ (l.1, l.2.1, l.2.2 + (z : Q[Γ])) a) *
        (τ r.1 w * finiteVolumeBBFGridWhite Γ τ (r.1, r.2.1, r.2.2 + (w : Q[Γ])) b) =
      phase * (finiteVolumeBBFGridBlack Γ τ l a * finiteVolumeBBFGridWhite Γ τ r b) ∧
    ‖phase‖ = 1 ∧
    ‖phase - 1‖ ≤ momentumNorm p * momentumNorm (rgIntegerDisplacement z) +
      momentumNorm q * momentumNorm (rgIntegerDisplacement w) := by
  intro p q phase
  refine ⟨?_, Complex.norm_exp_I_mul_ofReal _, sourceEndpointPhase_remainder_bound _ _ _ _⟩
  rw [witnessEndpoint_sampledBlackExternalShift Γ τ hτ,
    witnessEndpoint_sampledWhiteExternalShift Γ τ hτ]
  have hphase : phase =
      Complex.exp (Complex.I * (momentumPairing p (rgIntegerDisplacement z) : ℂ)) *
      Complex.exp (-(Complex.I * (momentumPairing q (rgIntegerDisplacement w) : ℂ))) := by
    rw [← Complex.exp_add]
    dsimp only [phase, sourceEndpointPhase, sourceMomentumDot, momentumPairing]
    push_cast
    ring_nf
  rw [hphase]
  ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The actual two-field Fourier weight has one
inverse volume and the derivative powers of the common external
momentum radius. Its bound is independent of both field positions. -/
theorem witnessEndpoint_sampledQuadraticExternalWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (l r : FiniteVolumeBBFGridLeg Γ) (a b : FiniteVolumeBBFGrid Γ)
    (u : ℝ) (hu : 0 ≤ u)
    (ha : momentumNorm (finiteVolumeBBFGridMomentum Γ τ a) ≤ u)
    (hb : momentumNorm (finiteVolumeBBFGridMomentum Γ τ b) ≤ u) :
    ‖finiteVolumeBBFGridBlack Γ τ l a * finiteVolumeBBFGridWhite Γ τ r b‖ ≤
      (Fintype.card Q[Γ] : ℝ)⁻¹ * u ^ (l.2.1.order + r.2.1.order) := by
  have hcoord (q : ℝ × ℝ) (hq : momentumNorm q ≤ u) (i : Fin 2) :
      |jetMomentumCoordinate q i| ≤ u := by
    have hq' := (Real.sqrt_le_iff.mp hq).2
    fin_cases i <;> simp [jetMomentumCoordinate]
    · exact (sq_le_sq₀ (abs_nonneg _) hu).1 (by rw [sq_abs]; nlinarith [sq_nonneg q.2])
    · exact (sq_le_sq₀ (abs_nonneg _) hu).1 (by rw [sq_abs]; nlinarith [sq_nonneg q.1])
  by_cases hl : l.1 = a.1
  · by_cases hr : r.1 = b.1
    · simp only [finiteVolumeBBFGridBlack, finiteVolumeBBFGridWhite, hl, hr, ite_true, norm_mul,
        norm_inv, Complex.norm_natCast, AddChar.norm_apply, inv_one, mul_one, pow_add, mul_assoc, one_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (jetLegMultiplier_norm_le_of_coordinates _ _ _ _ (hcoord _ ha))
          (jetLegMultiplier_norm_le_of_coordinates _ _ _ _ (hcoord _ hb))
          (norm_nonneg _) (pow_nonneg hu _)) (by positivity)
    · simp only [finiteVolumeBBFGridWhite, hr, ite_false, mul_zero, norm_zero]
      positivity
  · simp only [finiteVolumeBBFGridBlack, hl, ite_false, zero_mul, norm_zero]
    positivity

end TiltedIsing.Impl.Transfer
