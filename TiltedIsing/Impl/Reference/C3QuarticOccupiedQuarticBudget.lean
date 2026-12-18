-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedBranching
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedArityFactor
import Mathlib.Tactic

/-! # Uniform volume normalization of occupied quartic branching -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The root Haar area and the four probe areas cancel the original
quartic readout volume. This uniform bound keeps the branching factorial
and the product of the incoming variations. -/
theorem packet7C3OccupiedCumulant_quartic_enorm_le_of_arity
    {r : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (u : Finset (Fin (2*irDim (2*s) L))) (hu : u.card = 4)
    (Γ η A : ℝ) (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (hGram : P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ w, ENNReal.ofReal P.sqrtDisc *
      (∫⁻ y, packet7C3WardVacuumEdgeMass P 2 (s*L) j z w y ∂volume) ≤ ENNReal.ofReal η) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let D := packet7C3WardShellVacuumCovariance P c L j z
    let V (i : Fin (r+1)) := packet7C3WardOccupiedPolynomial c L T a (β i) (K i)
    ‖(L : ℂ)^6 * packet7C3OccupiedCumulantReadout D ((monomialBasis _).coord u) V‖ₑ ≤
      ENNReal.ofReal (24 * P.discriminant) * (∏ i, (K i).variation univ) *
        ENNReal.ofReal (packet7C3OccupiedArityFactor r Γ η * A^(∑ i, f i)) := by
  intro c T a D V
  have hT : 0 < T := mul_pos hs hL
  have hLnorm : ‖(L : ℂ)‖ = L := by simp [Complex.norm_real, abs_of_pos hL]
  have hSq : ‖a⁻¹‖^4 = s^6 * P.discriminant := by
    dsimp only [a]
    rw [inv_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show (4 : ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity [P.sqrtDisc_pos]),
      mul_pow, ← pow_mul, P.sqrtDisc_sq]
  have hScale : L^6 * T^2 * ((T^2)^4)⁻¹ * ‖a⁻¹‖^4 = P.discriminant := by
    rw [hSq]
    dsimp only [T]
    field_simp [hs.ne', hL.ne']
  have hNormalize : L^6 * (24 * (‖a⁻¹‖ * (T^2)⁻¹)^4) * T^2 = 24 * P.discriminant := by
    rw [← hScale, mul_pow, inv_pow]
    ring
  rw [enorm_mul, ← ofReal_norm, norm_pow, hLnorm]
  refine (mul_le_mul' le_rfl (packet7C3OccupiedCumulant_coord_enorm_le_of_arity
    P s L hs hL j z hz β hf K u Γ η A hΓ hη hA hGram hEdge)).trans_eq ?_
  rw [hu, referenceUV_squareTorus_haarArea _ hT]
  norm_num only [Nat.factorial]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    hNormalize]

/-- The positive branching specialization of the all-arity bound. -/
theorem packet7C3OccupiedCumulant_quartic_enorm_le_of_branching
    {n : ℕ} {f : Fin (n+2) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (u : Finset (Fin (2*irDim (2*s) L))) (hu : u.card = 4)
    (Γ η A : ℝ) (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (hGram : P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ w, ENNReal.ofReal P.sqrtDisc *
      (∫⁻ y, packet7C3WardVacuumEdgeMass P 2 (s*L) j z w y ∂volume) ≤ ENNReal.ofReal η) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let D := packet7C3WardShellVacuumCovariance P c L j z
    let V (i : Fin (n+2)) := packet7C3WardOccupiedPolynomial c L T a (β i) (K i)
    ‖(L : ℂ)^6 * packet7C3OccupiedCumulantReadout D ((monomialBasis _).coord u) V‖ₑ ≤
      ENNReal.ofReal (24 * P.discriminant) * (∏ i, (K i).variation univ) *
        ENNReal.ofReal ((n.factorial : ℝ) / 2^(n+2) * (η/Γ)^(n+1) * A^(∑ i, f i)) := by
  simpa only [packet7C3OccupiedArityFactor] using
    packet7C3OccupiedCumulant_quartic_enorm_le_of_arity P s L hs hL j z hz β hf K u hu Γ η A
      hΓ hη hA hGram hEdge

end TiltedIsing.Impl.Reference
