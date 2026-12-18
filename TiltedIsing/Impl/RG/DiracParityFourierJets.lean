-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityFourier
public import TiltedIsing.Impl.RG.DiracParityShellMoments
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # Actual first Fourier derivatives at the localization point

The first-moment estimates justify differentiating the
actual anchored cumulant series; evenness then makes each quartic first
partial derivative vanish.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- An even complex-valued function with an actual derivative at zero has
zero derivative there. Differentiability is not inferred from totalized `deriv`. -/
theorem diracHasDerivAt_zero_of_even {f : ℝ → ℂ} {d : ℂ}
    (hd : HasDerivAt f d 0) (heven : ∀ t, f (-t) = f t) : HasDerivAt f 0 0 := by
  have hn : HasDerivAt (fun t : ℝ => f (-t)) (-d) 0 := by
    have hd' : HasDerivAt f d ((-id) (0 : ℝ)) := by simpa using hd
    simpa only [neg_zero, id_eq, Function.comp_def, Pi.neg_apply, neg_smul, one_smul] using
      hd'.scomp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have he : (fun t : ℝ => f (-t)) = f := funext heven
  rw [he] at hn
  have hz : d = 0 := by have h := hd.unique hn; linear_combination h / 2
  rwa [hz] at hd

/-- Differentiation of a Fourier slice, with the summable first moment
as an explicit proof ingredient to be discharged for source coefficients. -/
theorem diracFourierSlice_hasDerivAt {ι : Type*} (c : ι → ℂ) (r : ι → ℝ)
    (hc : Summable (fun x => ‖c x‖)) (hr : Summable (fun x => |r x| * ‖c x‖)) :
    HasDerivAt (fun t : ℝ => ∑' x, c x * Complex.exp (Complex.I * ((r x * t : ℝ) : ℂ)))
      (∑' x, c x * (Complex.I * (r x : ℂ))) 0 := by
  let f := fun x (t : ℝ) => c x * Complex.exp (Complex.I * ((r x * t : ℝ) : ℂ))
  let f' := fun x (t : ℝ) => c x * (Complex.exp (Complex.I * ((r x * t : ℝ) : ℂ)) *
    (Complex.I * (r x : ℂ)))
  have hder (x : ι) (t : ℝ) : HasDerivAt (f x) (f' x t) t := by
    have h := (((hasDerivAt_id t).const_mul (r x)).ofReal_comp.const_mul Complex.I).cexp.const_mul (c x)
    simpa only [f, f', id_eq, mul_one] using h
  have hb (x : ι) (t : ℝ) : ‖f' x t‖ ≤ |r x| * ‖c x‖ := by
    simp only [f', norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one, mul_comm]
    exact le_rfl
  have hzero : Summable (fun x => f x 0) := by simpa [f] using hc.of_norm
  have h := hasDerivAt_tsum hr hder hb hzero (0 : ℝ)
  simpa [f, f'] using h

/-- One of the two real momentum coordinates of one actual external field. -/
@[expose] noncomputable def diracFourierCoordinateSlice {n : ℕ}
    (j : Fin (2 * n)) (axis : Fin 2) (t : ℝ) : Fin (2 * n) → ℝ × ℝ :=
  fun l => if l = j then if axis = 0 then (t, 0) else (0, t) else 0

/-- The spatial frequency conjugate to that external coordinate. -/
@[expose] noncomputable def diracFourierSliceFrequency {V : Type*} {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (S : Finset (Fin (2 * n)))
    (j : Fin (2 * n)) (axis : Fin 2) (x : V → ℤ × ℤ) : ℝ :=
  if j ∈ S then if axis = 0 then ((x (diracFullExternalOwner E j)).1 : ℝ)
    else ((x (diracFullExternalOwner E j)).2 : ℝ) else 0

theorem diracExternalFourierCharacter_slice {V : Type*} {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (S : Finset (Fin (2 * n)))
    (j : Fin (2 * n)) (axis : Fin 2) (x : V → ℤ × ℤ) (t : ℝ) :
    diracExternalFourierCharacter E S (diracFourierCoordinateSlice j axis t) x =
      Complex.exp (Complex.I * ((diracFourierSliceFrequency E S j axis x * t : ℝ) : ℂ)) := by
  by_cases hj : j ∈ S <;> by_cases ha : axis = 0
  all_goals simp [diracExternalFourierCharacter, diracFourierCoordinateSlice,
    diracFourierSliceFrequency, momentumPairing, hj, ha, apply_ite, mul_comm]

theorem diracFourierSliceFrequency_abs_le {V : Type*} {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (S : Finset (Fin (2 * n)))
    (j : Fin (2 * n)) (axis : Fin 2) (x : V → ℤ × ℤ) :
    |diracFourierSliceFrequency E S j axis x| ≤ ‖x (diracFullExternalOwner E j)‖ := by
  by_cases hj : j ∈ S <;> by_cases ha : axis = 0
  · simpa only [diracFourierSliceFrequency, hj, ha, ite_true, ← Int.norm_eq_abs] using
      norm_fst_le (x (diracFullExternalOwner E j))
  · simpa only [diracFourierSliceFrequency, hj, ha, ite_true, ite_false, ← Int.norm_eq_abs] using
      norm_snd_le (x (diracFullExternalOwner E j))
  · simp [diracFourierSliceFrequency, hj]
  · simp [diracFourierSliceFrequency, hj]

/-- Each actual quartic Fourier first partial derivative exists and is
zero at the origin, at every positive formal coupling order. -/
theorem diracBulkFourierCoefficient_quartic_hasDerivAt_zero
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n) (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (S : Finset (Fin (2 * n))) (hS : S.card = 4) (j : Fin (2 * n)) (axis : Fin 2) :
    HasDerivAt (fun t : ℝ => diracBulkFourierCoefficient root E D J S
      (diracFourierCoordinateSlice j axis t)) 0 0 := by
  let c := fun x : DiracOccurrencePositions root =>
    diracFullQuarticCoefficient E (diracReferencePropagator D J) S x.val
  let r := fun x : DiracOccurrencePositions root => diracFourierSliceFrequency E S j axis x.val
  have hc : Summable (fun x => ‖c x‖) := diracFullQuarticCoefficient_summable root E _
    (fun flavor => diracParity_finiteShell_absolute_summability D J flavor) S
  have hr : Summable (fun x => |r x| * ‖c x‖) := by
    have h := diracFullQuarticCoefficient_firstMoment root (diracFullExternalOwner E j) E
      (diracReferencePropagator D J) (diracReferencePropagator_firstMoment_summable D J) S
    apply h.of_nonneg_of_le (fun x => by positivity)
    intro x
    exact mul_le_mul_of_nonneg_right (diracFourierSliceFrequency_abs_le E S j axis x.val) (norm_nonneg _)
  have hd := diracFourierSlice_hasDerivAt c r hc hr
  have heq : (fun t : ℝ => ∑' x, c x * Complex.exp (Complex.I * ((r x * t : ℝ) : ℂ))) =
      (fun t => diracBulkFourierCoefficient root E D J S (diracFourierCoordinateSlice j axis t)) := by
    funext t
    simp only [diracBulkFourierCoefficient, diracExternalFourierCharacter_slice, c, r]
  rw [heq] at hd
  apply diracHasDerivAt_zero_of_even hd
  intro t
  have hp : diracFourierCoordinateSlice j axis (-t) = -diracFourierCoordinateSlice j axis t := by
    funext l
    by_cases hl : l = j <;> by_cases ha : axis = 0 <;> simp [diracFourierCoordinateSlice, hl, ha]
  rw [hp, diracBulkFourierCoefficient_parity root E D J 2 S hS]
  norm_num

end TiltedIsing.Impl.RG
