-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryJets
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import all TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import all TiltedIsing.Impl.Reference.GMT17NativePlaneConservingReadouts
public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementMass
import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import TiltedIsing.Impl.Reference.GMT17PrintedSecondRemainderContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import Mathlib.Tactic

/-! # The relative symbol of a unary quadratic remainder -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem char_neg_position (p : Momentum) (x : Position) :
    positionCharacter p (-x) = positionCharacter (-p) x := by
  simp only [positionCharacter, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, mul_neg, neg_mul]

private theorem char_sub_position (p : Momentum) (x y : Position) :
    positionCharacter p (x - y) = positionCharacter p x * positionCharacter (-p) y := by
  rw [sub_eq_add_neg, positionCharacter_add, char_neg_position]

private theorem char_pair (p : Momentum) (x : Position) :
    positionCharacter p x * positionCharacter (-p) x = 1 := by
  rw [← char_sub_position, sub_self]
  simp [positionCharacter]

/-- The antisymmetric pair of waves at opposite horizontal or transverse
momenta, including the two oriented assignments of the external probes. -/
noncomputable def diagonalWave (p : Momentum) (r : Position) : ℂ :=
  positionCharacter (-p) r - positionCharacter p r

/-- The diagonal quadratic field difference in relative positions. Its
linear interpolation uses the wave at each of the two unit strides. -/
noncomputable def diagonalRemainderWave (p : Momentum) (r : Position) : ℂ :=
  diagonalWave p r - (r.1 : ℂ) * diagonalWave p e₁ - (r.2 : ℂ) * diagonalWave p e₂

private theorem fieldSymbol_jet_eq (c γ : Fin 4) (p : Momentum) (x y : Position) :
    fieldSymbol c p (planeFieldJet x y γ) = if γ = c then
      positionCharacter (-p) x * (1 + ((y - x).1 : ℂ) * (diagonalWave p e₁ / 2) +
        ((y - x).2 : ℂ) * (diagonalWave p e₂ / 2)) else 0 := by
  simp only [planeFieldJet, planeFieldGradient, planeFieldDifference, map_add, map_sub, map_smul,
    smul_eq_mul, fieldSymbol_at]
  by_cases h : γ = c
  · simp only [h, ite_true, positionCharacter_add, char_sub_position, neg_neg, diagonalWave]
    ring
  · simp [h]

/-- At opposite momenta, the diagonal all-slow remainder of (6.10) depends
only on the difference of the retained locations. The sine stencil uses
the same relative positions as the unlocalized part. -/
theorem quadraticRemainderWord_symbol_eq_relative (w : Fin 2 → Leg) (p : Momentum) :
    wordSymbol (quadraticRemainderWord w) (fun _ => 0) ![-p, p] =
      if (w 0).2 = 0 ∧ (w 1).2 = 0 then diagonalRemainderWave p ((w 1).1 - (w 0).1) else 0 := by
  simp only [wordSymbol, Matrix.det_fin_two, Matrix.of_apply, quadraticRemainderWord,
    Matrix.cons_val_zero, Matrix.cons_val_one, planeFieldQuadraticRemainder, map_sub]
  rw [show w 0 = ((w 0).1, (w 0).2) by rfl, show w 1 = ((w 1).1, (w 1).2) by rfl]
  simp only [fieldSymbol_jet_eq]
  have h (k : Momentum) (b : Leg) : fieldSymbol 0 k (planeFieldAt b) =
      if b.2 = 0 then positionCharacter (-k) b.1 else 0 :=
    fieldSymbol_at 0 k b.1 b.2
  simp only [h, neg_neg]
  by_cases h₀ : (w 0).2 = 0 <;> by_cases h₁ : (w 1).2 = 0 <;>
    simp only [h₀, h₁, ite_true, ite_false, and_true, and_false,
      zero_mul, mul_zero, sub_zero, sub_self]
  unfold diagonalRemainderWave diagonalWave
  simp only [char_sub_position, neg_neg]
  have hX := char_pair p (w 0).1
  linear_combination -(((w 1).1 - (w 0).1).1 * (positionCharacter (-p) e₁ - positionCharacter p e₁) +
    ((w 1).1 - (w 0).1).2 * (positionCharacter (-p) e₂ - positionCharacter p e₂)) * hX

/-- On the horizontal conserving line the derivative of a resolved
quadratic remainder is bounded uniformly by its first spatial moment.
This bound is for the relative word, before summing any top placements. -/
theorem diagonalRemainderWave_horizontal_derivative_bound (r : Position) (t : ℝ) :
    ∃ b : ℂ, HasDerivAt (fun v : ℝ => diagonalRemainderWave (v, 0) r) b t ∧
      ‖b‖ ≤ 4 * ‖realPosition r‖ := by
  let D (x : Position) :=
    (-Complex.I) * (x.1 : ℂ) * (positionCharacter (-t, 0) x + positionCharacter (t, 0) x)
  have hD (x : Position) :
      HasDerivAt (fun v : ℝ => diagonalWave (v, 0) x) (D x) t := by
    have hneg := (horizontalCharacter_hasDerivAt x (-t)).scomp t (hasDerivAt_neg t)
    have hpos := horizontalCharacter_hasDerivAt x t
    convert hneg.sub hpos using 1
    · funext v
      simp [diagonalWave]
    · unfold D
      rw [Complex.real_smul]
      push_cast
      ring
  refine ⟨D r - (r.1 : ℂ) * D e₁ - (r.2 : ℂ) * D e₂, ?_, ?_⟩
  · exact ((hD r).sub ((hD e₁).const_mul _)).sub ((hD e₂).const_mul _)
  · have hnorm (x : Position) : ‖D x‖ ≤ 2 * ‖(x.1 : ℝ)‖ := by
      dsimp only [D]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_intCast,
        Complex.norm_real]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
      simp only [norm_horizontalCharacter]
      ring
    have he₁ : ‖D e₁‖ ≤ 2 := by simpa [e₁] using hnorm e₁
    have he₂ : D e₂ = 0 := by simp [D, e₂]
    rw [he₂, mul_zero, sub_zero]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (r.1 : ℂ) _, ← Complex.ofReal_intCast, Complex.norm_real]
    calc
      _ ≤ 2 * ‖(r.1 : ℝ)‖ + ‖(r.1 : ℝ)‖ * 2 :=
        add_le_add (hnorm r) (mul_le_mul_of_nonneg_left he₁ (norm_nonneg _))
      _ = 4 * ‖(r.1 : ℝ)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_fst_le (realPosition r)) (by norm_num)

/-- The resolved diagonal remainder vanishes to first order at zero. -/
theorem diagonalRemainderWave_horizontal_hasDerivAt_zero (r : Position) :
    HasDerivAt (fun t : ℝ => diagonalRemainderWave (t, 0) r) 0 0 := by
  let w : Fin 2 → Leg := ![((0 : Position), 0), (r, 0)]
  have he (t : ℝ) : wordSymbol (quadraticRemainderWord w) (fun _ => 0)
      (conservingMomenta (horizontal t)) = diagonalRemainderWave (t, 0) r := by
    have hk : conservingMomenta (horizontal t) = ![-((t, 0) : Momentum), (t, 0)] := by
      funext i
      fin_cases i <;> simp [conservingMomenta, horizontal]
    rw [hk, quadraticRemainderWord_symbol_eq_relative]
    simp [w]
  exact (quadraticRemainderWord_horizontal_hasDerivAt w).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (he t).symm)

/-- The first moment of the complete inherited top placements permits
differentiation of their signed rooted diagonal remainder at the origin.
There is no bare quadratic carry. -/
theorem topRootedDiagonalRemainder_horizontal_hasDerivAt :
    ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r → ∀ z : ℝ,
      HasDerivAt (fun t : ℝ => ∑' u : TopCanonicalPlacement 0,
        let w := (topContourPlacementDatum u.1.2 u.2).1
        rescaleEven z 0 * topPlacedCoefficient a u *
          (if (w.val 0).2 = 0 ∧ (w.val 1).2 = 0 then
            diagonalRemainderWave (t, 0) (w.val 1).1 else 0)) 0 0 := by
  classical
  obtain ⟨r, hr, H⟩ := rootedTopWick_norm_summable_allDegrees
  refine ⟨r, hr, fun a ha z => ?_⟩
  let V (u : TopCanonicalPlacement 0) := (topContourPlacementDatum u.1.2 u.2).1
  let A (u : TopCanonicalPlacement 0) := rescaleEven z 0 * topPlacedCoefficient a u
  let B (u : TopCanonicalPlacement 0) :=
    ((V u).val 0).2 = 0 ∧ ((V u).val 1).2 = 0
  let F (u : TopCanonicalPlacement 0) (t : ℝ) :=
    A u * (if B u then diagonalRemainderWave (t, 0) ((V u).val 1).1 else 0)
  have h' (u : TopCanonicalPlacement 0) (t : ℝ) :
      ∃ b : ℂ, HasDerivAt (F u) b t ∧ ‖b‖ ≤
        (4 * ‖rescaleEven z 0‖) * ‖rootedTopWeight (V u) * topPlacedCoefficient a u‖ := by
    by_cases hB : B u
    · obtain ⟨b, hb, hnorm⟩ := diagonalRemainderWave_horizontal_derivative_bound ((V u).val 1).1 t
      refine ⟨A u * b, by simpa only [F, hB, ite_true] using hb.const_mul (A u), ?_⟩
      rw [norm_mul, show ‖A u‖ = ‖rescaleEven z 0‖ * ‖topPlacedCoefficient a u‖ from norm_mul _ _,
        norm_mul, norm_rootedTopWeight, ← mul_assoc]
      calc
        _ ≤ (‖rescaleEven z 0‖ * ‖topPlacedCoefficient a u‖) * (4 * ‖realPosition ((V u).val 1).1‖) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (4 * ‖rescaleEven z 0‖) * ‖realPosition ((V u).val 1).1‖ * ‖topPlacedCoefficient a u‖ :=
          by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 from zero_le_one))
            (by positivity)) (norm_nonneg _)
    · refine ⟨0, ?_, ?_⟩
      · simpa only [F, hB, ite_false, mul_zero] using (hasDerivAt_const t (0 : ℂ))
      · rw [norm_zero]
        exact mul_nonneg (by positivity) (norm_nonneg _)
  choose f hf hb using h'
  have h0 (u : TopCanonicalPlacement 0) : F u 0 = 0 := by
    have he : diagonalRemainderWave (0, 0) ((V u).val 1).1 = 0 := by
      simp [diagonalRemainderWave, diagonalWave]
    simp [F, he]
  have hd (u : TopCanonicalPlacement 0) : f u 0 = 0 := by
    apply (hf u 0).unique
    by_cases hB : B u
    · simpa only [F, hB, ite_true, mul_zero] using
        (diagonalRemainderWave_horizontal_hasDerivAt_zero ((V u).val 1).1).const_mul (A u)
    · simpa only [F, hB, ite_false, mul_zero] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hS := (topPlacedCoefficient_weighted_norm_summable (H a ha 0)).mul_left (4 * ‖rescaleEven z 0‖)
  have hS₀ : Summable (fun u => F u 0) := by simp only [h0, summable_zero]
  have h := hasDerivAt_tsum hS hf hb hS₀ (0 : ℝ)
  simpa only [hd, tsum_zero] using h

end TiltedIsing.Impl.Reference.GMT17Printed
