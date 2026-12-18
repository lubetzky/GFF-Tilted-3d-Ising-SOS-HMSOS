-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureLogRiemann
import Mathlib.Tactic

/-! # The separated-grid logarithmic limit for actual twisted determinants

This is the bridge to the finite-torus Fourier determinant API.
No parity-sign comparison is made here.
-/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- Base Fourier phase for a centered tagged grid of side n+3. -/
@[expose] noncomputable def pressureTaggedRoot (n : ℕ) (τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-Real.pi + 2 * Real.pi * τ / ((n + 3 : ℕ) : ℝ) : ℝ) : ℂ))

/-- Actual unit-modulus seam monodromy of the tagged root. -/
@[expose] noncomputable def pressureTaggedTwist (n : ℕ) (τ : ℝ) : ℂ :=
  pressureTaggedRoot n τ ^ (n + 3)

theorem pressureTaggedRoot_norm (n : ℕ) (τ : ℝ) : ‖pressureTaggedRoot n τ‖ = 1 := by
  simpa only [pressureTaggedRoot, mul_comm] using
    Complex.norm_exp_ofReal_mul_I (-Real.pi + 2 * Real.pi * τ / ((n + 3 : ℕ) : ℝ))

theorem pressureTaggedTwist_norm (n : ℕ) (τ : ℝ) : ‖pressureTaggedTwist n τ‖ = 1 := by
  rw [pressureTaggedTwist, norm_pow, pressureTaggedRoot_norm, one_pow]

private theorem cyclicRoot_neg_fin_exp (n : ℕ) (i : Fin (n + 3)) :
    squareTorusCyclicRoot n (-((ZMod.finEquiv (n + 3)) i)) =
      Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / ((n + 3 : ℕ) : ℂ)) := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  change ZMod.stdAddChar (-(-((ZMod.finEquiv (n + 3)) i))) = _
  rw [neg_neg, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

private theorem taggedRoot_cyclic_phase (n : ℕ) (τ : ℝ) (i : Fin (n + 3)) :
    pressureTaggedRoot n τ * squareTorusCyclicRoot n (-((ZMod.finEquiv (n + 3)) i)) =
      Complex.exp (Complex.I *
        ((-Real.pi + 2 * Real.pi * (((i.val : ℝ) + τ) / ((n + 3 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
  rw [pressureTaggedRoot, cyclicRoot_neg_fin_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The actual twisted matrix determinant is the symbol product on the
centered tagged grid. This uses the existing nonsingular Fourier basis. -/
theorem squareTorusTwistedDet_eq_taggedProduct (n : ℕ) (w : LiquidHoneycombWeights) (τ₁ τ₂ : ℝ) :
    Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (pressureTaggedTwist n τ₁) (pressureTaggedTwist n τ₂)) =
      ∏ i : Fin (n + 3), ∏ j : Fin (n + 3),
        kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i.val j.val) := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  let z := fun k => pressureTaggedRoot n τ₁ * squareTorusCyclicRoot n k
  let u := fun k => pressureTaggedRoot n τ₂ * squareTorusCyclicRoot n k
  have hz : ∀ k, z k ^ (n + 3) = pressureTaggedTwist n τ₁ := by
    intro k
    simp only [z, mul_pow, squareTorusCyclicRoot_pow, mul_one, pressureTaggedTwist]
  have hu : ∀ k, u k ^ (n + 3) = pressureTaggedTwist n τ₂ := by
    intro k
    simp only [u, mul_pow, squareTorusCyclicRoot_pow, mul_one, pressureTaggedTwist]
  have hF : IsUnit (Matrix.det (squareTorusFourierMatrix n z u)) := by
    apply isUnit_iff_ne_zero.mpr
    apply squareTorusFourierMatrix_det_ne_zero_of_rowGauge
    · exact Complex.exp_ne_zero _
    · exact Complex.exp_ne_zero _
  rw [squareTorusTwistedKasteleynMatrix_det_eq_product n w _ _ z u hz hu hF]
  let e : Fin (n + 3) ≃ ZMod (n + 3) := (ZMod.finEquiv (n + 3)).toEquiv.trans (Equiv.neg _)
  rw [← Fintype.prod_prod_type (fun k : Fin (n + 3) × Fin (n + 3) =>
    kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ k.1.val k.2.val))]
  apply (Fintype.prod_equiv (e.prodCongr e) _ _ _).symm
  intro k
  change kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ k.1.val k.2.val) =
    (w.a : ℂ) + (w.b : ℂ) *
      (pressureTaggedRoot n τ₁ * squareTorusCyclicRoot n (-((ZMod.finEquiv (n + 3)) k.1))) +
      (w.c : ℂ) *
      (pressureTaggedRoot n τ₂ * squareTorusCyclicRoot n (-((ZMod.finEquiv (n + 3)) k.2)))
  rw [taggedRoot_cyclic_phase, taggedRoot_cyclic_phase]
  rfl

/-- Exact finite logarithmic identity for the source pressure sum, used
only where every sampled symbol is nonzero. -/
theorem squareTorusTwistedDet_normalizedLog_eq_taggedLogSum
    (n : ℕ) (w : LiquidHoneycombWeights) (τ₁ τ₂ : ℝ)
    (hnz : ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0) :
    (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ *
      Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (pressureTaggedTwist n τ₁) (pressureTaggedTwist n τ₂))‖ =
      pressureTaggedLogSum w (n + 3) τ₁ τ₂ := by
  rw [squareTorusTwistedDet_eq_taggedProduct, norm_prod]
  simp_rw [norm_prod]
  rw [Real.log_prod]
  · simp_rw [Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hnz _ (Fin.is_lt _) _ (Fin.is_lt j)))]
    simp only [pressureTaggedLogSum]
    simp_rw [← Fin.sum_univ_eq_sum_range]
  · intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact norm_ne_zero_iff.mpr (hnz _ i.is_lt _ j.is_lt)

/-- The logarithmic separated-grid limit for actual seam-twisted finite
Kasteleyn determinants, in the existing matrix carrier and normalization. -/
theorem squareTorusTwistedDet_normalizedLog_tendsto_of_separated
    (w : LiquidHoneycombWeights) (τ₁ τ₂ : ℕ → ℝ)
    (hτ₁ : ∀ n, τ₁ n ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ n, τ₂ n ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (hc : 0 < c)
    (hplus : ∀ n, ∀ i < n + 3, ∀ j < n + 3,
      c / ((n + 3 : ℕ) : ℝ) ≤
        momentumNorm (pressureTaggedGrid (n + 3) (τ₁ n) (τ₂ n) i j - liquidRootPlus w))
    (hminus : ∀ n, ∀ i < n + 3, ∀ j < n + 3,
      c / ((n + 3 : ℕ) : ℝ) ≤
        momentumNorm (pressureTaggedGrid (n + 3) (τ₁ n) (τ₂ n) i j - liquidRootMinus w)) :
    Tendsto (fun n => (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ *
      Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (pressureTaggedTwist n (τ₁ n)) (pressureTaggedTwist n (τ₂ n)))‖)
      atTop (𝓝 (freeDimerPressure w)) := by
  have hlim := pressureTaggedLogSum_tendsto_of_separated w τ₁ τ₂ hτ₁ hτ₂ c hc hplus hminus
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨A, B, _, _, hrec⟩ := pressureTaggedGrid_reciprocalSymbolSum_le w
  have hnz := (hrec (n + 3) (by omega) (τ₁ n) (τ₂ n) (hτ₁ n) (hτ₂ n)
    c 1 hc zero_lt_one (hplus n) (hminus n)).1
  exact (squareTorusTwistedDet_normalizedLog_eq_taggedLogSum n w (τ₁ n) (τ₂ n) hnz).symm

end TiltedIsing.Impl.Dimers
