-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorNearestMode

import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The finite character fiber of the project period basis -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped Classical
noncomputable section

/-- A momentum on the Fourier torus in the coordinate order of the free symbol. -/
def freeSectorMomentumPoint (k : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp k.1, Circle.exp k.2)

/-- The restriction map from the Fourier torus to the period characters.
The angular form is `freeSectorMomentumCharacter`. -/
def freeSectorPeriodCharacter (T : RGTorusShape) (z : Circle × Circle) : Circle × Circle :=
  (z.1 ^ T.basis.a * z.2 ^ (-T.basis.c), z.1 ^ T.basis.b * z.2 ^ (-T.basis.d))

theorem freeSectorPeriodCharacter_momentumPoint (T : RGTorusShape) (k : ℝ × ℝ) :
    freeSectorPeriodCharacter T (freeSectorMomentumPoint k) = freeSectorMomentumCharacter T k := by
  simp only [freeSectorPeriodCharacter, freeSectorMomentumPoint, freeSectorMomentumCharacter,
    sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Circle.exp_add, Circle.exp_intCast_mul]

private theorem freeSectorPeriodDet_ne_zero (B : RGPeriodBasis) : B.a * B.d - B.b * B.c ≠ 0 := by
  intro h
  have h' : (B.a : ℝ) * B.d - (B.b : ℝ) * B.c = 0 := by exact_mod_cast h
  have hd : ((B.a : ℝ) * B.d - (B.b : ℝ) * B.c) * B.i₁₁ = B.d := by
    linear_combination (B.d : ℝ) * B.right₁₁ - (B.c : ℝ) * B.right₁₂
  have hb : ((B.a : ℝ) * B.d - (B.b : ℝ) * B.c) * B.i₁₂ = -(B.b : ℝ) := by
    linear_combination (B.a : ℝ) * B.right₁₂ - (B.b : ℝ) * B.right₁₁
  have h₂ := B.right₂₂
  rw [h', zero_mul, eq_comm] at hd
  rw [h', zero_mul, eq_comm, neg_eq_zero] at hb
  simp only [hd, hb, mul_zero, zero_add] at h₂
  exact zero_ne_one h₂

private theorem finite_circle_pow_fiber (n : ℕ) (hn : n ≠ 0) (w : Circle) :
    {z : Circle | z ^ n = w}.Finite := by
  let p : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C (w : ℂ)
  have hp : p ≠ 0 := (Polynomial.monic_X_pow_sub_C _ hn).ne_zero
  have hcoe : Function.Injective (fun z : Circle => (z : ℂ)) := Subtype.val_injective
  refine ((Polynomial.finite_setOfPred_isRoot hp).preimage hcoe.injOn).subset ?_
  intro z hz
  change z ^ n = w at hz
  change Polynomial.IsRoot p (z : ℂ)
  have h : ((z ^ n : Circle) : ℂ) = (w : ℂ) := congrArg (fun z : Circle => (z : ℂ)) hz
  rw [Circle.coe_pow] at h
  simp [Polynomial.IsRoot, p, h]

private theorem finite_circle_zpow_fiber (d : ℤ) (hd : d ≠ 0) (w : Circle) :
    {z : Circle | z ^ d = w}.Finite := by
  have hn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  by_cases hs : 0 ≤ d
  · rw [← Int.natAbs_of_nonneg hs]
    simpa only [zpow_natCast] using finite_circle_pow_fiber d.natAbs hn w
  · have he := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hs)
    have hset : {z : Circle | z ^ d = w} = {z : Circle | z ^ d.natAbs = w⁻¹} := by
      ext z
      change z ^ d = w ↔ z ^ d.natAbs = w⁻¹
      have hz : z ^ d = z ^ (-(d.natAbs : ℤ)) := congrArg (z ^ ·) (by omega)
      rw [hz, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
    rw [hset]
    exact finite_circle_pow_fiber d.natAbs hn w⁻¹

private theorem freeSectorPeriodCharacter_zpow (T : RGTorusShape) (z : Circle × Circle) :
    let B := T.basis
    let d := B.a * B.d - B.b * B.c
    let θ := freeSectorPeriodCharacter T z
    z.1 ^ d = θ.1 ^ B.d * θ.2 ^ (-B.c) ∧ z.2 ^ d = θ.1 ^ B.b * θ.2 ^ (-B.a) := by
  let B := T.basis
  dsimp only [freeSectorPeriodCharacter]
  constructor
  · calc
      _ = z.1 ^ (B.a * B.d) * z.1 ^ (B.b * (-B.c)) := by
        rw [← zpow_add]
        congr 1
        ring
      _ = (z.1 ^ (B.a * B.d) * z.1 ^ (B.b * (-B.c))) *
          (z.2 ^ ((-B.c) * B.d) * z.2 ^ ((-B.d) * (-B.c))) := by
        rw [← zpow_add z.2, show (-B.c) * B.d + (-B.d) * (-B.c) = 0 by ring, zpow_zero, mul_one]
      _ = _ := by simp only [mul_zpow, zpow_mul]; ac_rfl
  · calc
      _ = z.2 ^ ((-B.c) * B.b) * z.2 ^ ((-B.d) * (-B.a)) := by
        rw [← zpow_add]
        congr 1
        ring
      _ = (z.1 ^ (B.a * B.b) * z.1 ^ (B.b * (-B.a))) *
          (z.2 ^ ((-B.c) * B.b) * z.2 ^ ((-B.d) * (-B.a))) := by
        rw [← zpow_add z.1, show B.a * B.b + B.b * (-B.a) = 0 by ring, zpow_zero, one_mul]
      _ = _ := by simp only [mul_zpow, zpow_mul]; ac_rfl

/-- Each period-character fiber is finite for a full-rank torus. -/
theorem freeSectorPeriodFiber_finite (T : RGTorusShape) (θ : Circle × Circle) :
    {z | freeSectorPeriodCharacter T z = θ}.Finite := by
  let B := T.basis
  let d := B.a * B.d - B.b * B.c
  have hd : d ≠ 0 := freeSectorPeriodDet_ne_zero B
  refine ((finite_circle_zpow_fiber d hd (θ.1 ^ B.d * θ.2 ^ (-B.c))).prod
    (finite_circle_zpow_fiber d hd (θ.1 ^ B.b * θ.2 ^ (-B.a)))).subset ?_
  intro z hz
  have hp := freeSectorPeriodCharacter_zpow T z
  change freeSectorPeriodCharacter T z = θ at hz
  dsimp only at hp
  rw [hz] at hp
  exact hp

/-- The complete shifted reciprocal grid as a finite subset of the compact
Fourier torus (the proof of Lemma 5.41 [`lem:free-central-sector`] and KSW Eq. (6)). -/
def freeSectorCharacterGrid (T : RGTorusShape) (θ : Circle × Circle) : Finset (Circle × Circle) :=
  (freeSectorPeriodFiber_finite T θ).toFinset

theorem mem_freeSectorCharacterGrid {T : RGTorusShape} {θ z : Circle × Circle} :
    z ∈ freeSectorCharacterGrid T θ ↔ freeSectorPeriodCharacter T z = θ :=
  Set.Finite.mem_toFinset _

/-- The free symbol as a function on the Fourier torus. -/
def freeSectorGridSymbol (ρ : OpenDensitySimplex) (z : Circle × Circle) : ℂ :=
  1 + (freeWeights ρ 1 : ℂ) * (z.1 : ℂ) + (freeWeights ρ 2 : ℂ) * (z.2 : ℂ)

theorem freeSectorGridSymbol_momentumPoint (ρ : OpenDensitySimplex) (k : ℝ × ℝ) :
    freeSectorGridSymbol ρ (freeSectorMomentumPoint k) = freeDispersion (freeWeights ρ) k := by
  simp [freeSectorGridSymbol, freeSectorMomentumPoint, freeDispersion, Circle.coe_exp]

/-- The mode constructed by correcting the principal phases represents a
point of the full twisted reciprocal grid. -/
theorem freeSectorCharacterMode_mem_grid (T : RGTorusShape) (θ : Circle × Circle)
    (p : ℝ × ℝ) :
    freeSectorMomentumPoint (freeSectorCharacterMode T θ p) ∈ freeSectorCharacterGrid T θ := by
  rw [mem_freeSectorCharacterGrid, freeSectorPeriodCharacter_momentumPoint,
    freeSectorCharacterMode_spec]

/-- If the twist equals the restriction of one free zero, the full Fourier
product vanishes. The singular determinant itself can be handled exactly. -/
theorem freeSectorGridProduct_eq_zero_of_singular (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (p : ℝ × ℝ) (hp : freeDispersion (freeWeights ρ) p = 0) :
    ∏ z ∈ freeSectorCharacterGrid T (freeSectorMomentumCharacter T p), freeSectorGridSymbol ρ z = 0 := by
  refine Finset.prod_eq_zero (mem_freeSectorCharacterGrid.mpr
    (freeSectorPeriodCharacter_momentumPoint T p)) ?_
  rw [freeSectorGridSymbol_momentumPoint, hp]

/-- Select one point of the twisted grid for each prescribed free zero. -/
def freeSectorSelectedGridMode (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) (positive : Bool) : Circle × Circle :=
  freeSectorMomentumPoint (freeSectorCharacterMode T θ
    (if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ))

theorem freeSectorSelectedGridMode_mem (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) (positive : Bool) :
    freeSectorSelectedGridMode T ρ θ positive ∈ freeSectorCharacterGrid T θ :=
  freeSectorCharacterMode_mem_grid _ _ _

/-- On a compact liquid family the two selected Fourier points are distinct
for all large tori, uniformly over the boundary character. -/
theorem freeSectorSelectedGridMode_ne (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) →
      rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ θ : Circle × Circle,
        freeSectorSelectedGridMode T ρ θ true ≠ freeSectorSelectedGridMode T ρ θ false := by
  by_cases hne : K.Nonempty
  · let g (ρ : OpenDensitySimplex) := Real.sin (freeFermiMomentum ρ).1
    have hg : Continuous g := Real.continuous_sin.comp Transfer.continuous_freeFermiMomentum.fst
    obtain ⟨ρ₀, _, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
    let d := g ρ₀
    have hd : 0 < d := Real.sin_pos_of_pos_of_lt_pi
      (Transfer.freeFermiMomentum_ranges ρ₀).1.1 (Transfer.freeFermiMomentum_ranges ρ₀).1.2
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * H * Real.pi / d)
    refine ⟨N₀, ?_⟩
    intro T hN hshape ρ hρ θ heq
    let p := freeFermiMomentum ρ
    let k₁ := freeSectorCharacterMode T θ p
    let k₂ := freeSectorCharacterMode T θ (-p)
    have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have hN' : (N₀ : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hN
    have hsmall : 2 * H * Real.pi / (T.scale : ℝ) < d := by
      have h := (div_lt_iff₀ hd).mp (hN₀.trans_le hN')
      exact (div_lt_iff₀ hn).mpr (by linarith)
    have hdist (x : ℝ × ℝ) :
        |(freeSectorCharacterMode T θ x).1 - x.1| < d := by
      have hprojection := norm_fst_le (freeSectorCharacterMode T θ x - x)
      exact (by simpa using hprojection :
        |(freeSectorCharacterMode T θ x).1 - x.1| ≤ ‖freeSectorCharacterMode T θ x - x‖).trans_lt
        ((freeSectorCharacterMode_sub_norm_le T H hshape θ x).trans_lt hsmall)
    have hs₁ := abs_lt.mp ((Real.abs_sin_sub_sin_le k₁.1 p.1).trans_lt (hdist p))
    have hs₂ := abs_lt.mp ((Real.abs_sin_sub_sin_le k₂.1 (-p).1).trans_lt (hdist (-p)))
    have hm : d ≤ Real.sin p.1 := hmin hρ
    have hk₁ : 0 < Real.sin k₁.1 := by linarith [hs₁.1]
    have hk₂ : Real.sin k₂.1 < 0 := by
      change -d < Real.sin k₂.1 - Real.sin (-p.1) ∧
        Real.sin k₂.1 - Real.sin (-p.1) < d at hs₂
      rw [Real.sin_neg] at hs₂
      linarith [hs₂.2]
    have hi : ((Circle.exp k₁.1 : ℂ)).im = ((Circle.exp k₂.1 : ℂ)).im :=
      congrArg (fun z : Circle × Circle => (z.1 : ℂ).im) heq
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hi
    exact (ne_of_gt (hk₂.trans hk₁)) hi
  · exact ⟨0, fun _ _ _ ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩

/-- Fourier grid with the two phase-corrected points removed. -/
def freeSectorDeletedCharacterGrid (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) : Finset (Circle × Circle) :=
  ((freeSectorCharacterGrid T θ).erase (freeSectorSelectedGridMode T ρ θ true)).erase
    (freeSectorSelectedGridMode T ρ θ false)

/-- Each lift of a retained grid mode stays a uniform inverse-scale distance
from each prescribed free zero, as required in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
theorem freeSectorDeletedCharacterGrid_norm_lower {T : RGTorusShape} {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) {ρ : OpenDensitySimplex} {θ : Circle × Circle}
    {k : ℝ × ℝ} (hk : freeSectorMomentumPoint k ∈ freeSectorDeletedCharacterGrid T ρ θ)
    (positive : Bool) :
    Real.pi / (2 * max 1 H * (T.scale : ℝ)) ≤
      ‖k - (if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ)‖ := by
  let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
  have hg := Finset.mem_erase.mp hk
  have h₁ := Finset.mem_erase.mp hg.2
  have hθ := mem_freeSectorCharacterGrid.mp h₁.2
  rw [freeSectorPeriodCharacter_momentumPoint] at hθ
  by_contra! hlt
  have he := freeSectorCharacterMode_eq_of_close T H hshape k p hlt
  rw [hθ] at he
  have he' : freeSectorMomentumPoint k = freeSectorSelectedGridMode T ρ θ positive :=
    congrArg freeSectorMomentumPoint he
  cases positive
  · exact hg.1 he'
  · exact h₁.1 he'

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The upper
deleted-product estimate on the actual compact Fourier grid for the free
dispersion. Constants precede the torus, density and boundary character. -/
def FreeSectorDeletedGridUpperStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ H : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ ρ ∈ K, ∀ θ : Circle × Circle,
          Real.exp (-(freeSectorVolume T * freeSectorPressure ρ)) *
            ‖∏ z ∈ freeSectorDeletedCharacterGrid T ρ θ, freeSectorGridSymbol ρ z‖ ≤
              C * (T.scale : ℝ) ^ 2

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Restoring the two deleted factors
yields the normalized product bound at all twists. The two distances are
to the restrictions of the two prescribed free zeros, and the estimate
includes either distance equal to zero. -/
theorem freeSectorGridProduct_le_of_deleted (hdel : FreeSectorDeletedGridUpperStatement)
    (K : Set OpenDensitySimplex) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ ρ ∈ K, ∀ θ : Circle × Circle,
          Real.exp (-(freeSectorVolume T * freeSectorPressure ρ)) *
            ‖∏ z ∈ freeSectorCharacterGrid T θ, freeSectorGridSymbol ρ z‖ ≤
              C * dist θ (freeSectorMomentumCharacter T (freeFermiMomentum ρ)) *
                dist θ (freeSectorMomentumCharacter T (-freeFermiMomentum ρ)) := by
  obtain ⟨A, hA, N₁, hdel⟩ := hdel K hK H
  obtain ⟨B, hB, hsymbol⟩ := freeSectorCharacterMode_dispersion_le K hK H
  obtain ⟨N₂, hne⟩ := freeSectorSelectedGridMode_ne K hK H
  refine ⟨A * B ^ 2, by positivity, max N₁ N₂, ?_⟩
  intro T hN hshape ρ hρ θ
  let p := freeFermiMomentum ρ
  let z₁ := freeSectorSelectedGridMode T ρ θ true
  let z₂ := freeSectorSelectedGridMode T ρ θ false
  let r₁ := dist θ (freeSectorMomentumCharacter T p)
  let r₂ := dist θ (freeSectorMomentumCharacter T (-p))
  let f := freeSectorGridSymbol ρ
  have hnd := hne T ((le_max_right _ _).trans hN) hshape ρ hρ θ
  have h₁ := freeSectorSelectedGridMode_mem T ρ θ true
  have h₂ := freeSectorSelectedGridMode_mem T ρ θ false
  have h₂' : z₂ ∈ (freeSectorCharacterGrid T θ).erase z₁ :=
    Finset.mem_erase.mpr ⟨hnd.symm, h₂⟩
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hb₁ : ‖f z₁‖ ≤ B * r₁ / (T.scale : ℝ) := by
    simpa only [f, z₁, freeSectorSelectedGridMode, Bool.true_eq, ite_true,
      freeSectorGridSymbol_momentumPoint] using hsymbol T hshape ρ hρ p (Or.inl rfl) θ
  have hb₂ : ‖f z₂‖ ≤ B * r₂ / (T.scale : ℝ) := by
    simpa only [f, z₂, freeSectorSelectedGridMode, Bool.false_eq_true, ite_false,
      freeSectorGridSymbol_momentumPoint] using hsymbol T hshape ρ hρ (-p) (Or.inr rfl) θ
  rw [← Finset.prod_erase_mul _ f h₁, ← Finset.prod_erase_mul _ f h₂']
  simp only [norm_mul]
  let X := Real.exp (-(freeSectorVolume T * freeSectorPressure ρ))
  let D := ‖∏ z ∈ freeSectorDeletedCharacterGrid T ρ θ, f z‖
  change X * (D * ‖f z₂‖ * ‖f z₁‖) ≤ (A * B ^ 2) * r₁ * r₂
  calc
    _ = (X * D) * ‖f z₂‖ * ‖f z₁‖ := by ring
    _ ≤ (A * (T.scale : ℝ) ^ 2) * (B * r₂ / (T.scale : ℝ)) * (B * r₁ / (T.scale : ℝ)) := by
      have hd := hdel T ((le_max_left _ _).trans hN) hshape ρ hρ θ
      have hr₂ : 0 ≤ B * r₂ / (T.scale : ℝ) := div_nonneg (mul_nonneg hB.le dist_nonneg) hn.le
      exact mul_le_mul
        (mul_le_mul hd hb₂ (norm_nonneg _) (by positivity)) hb₁ (norm_nonneg _)
        (mul_nonneg (by positivity) hr₂)
    _ = _ := by field_simp [hn.ne']

end

end TiltedIsing.Impl.RG

end
