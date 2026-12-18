-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.ZMod

/-! # Exact Fourier extraction for finite signed sums

The circle and roots-of-unity orthogonality used in the proof of Proposition 4.11 [`prop:exact-sector`].
No invertibility or determinant quotient is involved.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory UnitAddTorus
noncomputable section
open scoped Classical BigOperators

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Circle orthogonality of the actual two-variable Fourier monomials,
the proof of Proposition 4.11 [`prop:exact-sector`]. The measure is normalized Haar measure on both circles. -/
theorem exactSector_circleMonomial (m k : Fin 2 → ℤ) :
    mFourierCoeff (mFourier m) k = if k = m then 1 else 0 := by
  have ho := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) k m
  simpa only [ContinuousMap.inner_toLp, mFourierCoeff, ← mFourier_neg,smul_eq_mul,mul_comm] using ho

/-- A finite source polynomial on the unit circles is its finite Fourier
sum. This definition only packages the source monomials (eq. (4.8) [`eq:signed-canonical-sum`]). -/
def exactSectorCircleSum {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (m : ι → Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ i, a i * mFourier (m i) x

/-- Circle extraction of a finite signed matching sum selects exactly
the target count vector, including when its underlying matrix is singular. -/
theorem exactSector_circleSum {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (m : ι → Fin 2 → ℤ) (k : Fin 2 → ℤ) :
    mFourierCoeff (exactSectorCircleSum a m) k =
      ∑ i, if k = m i then a i else 0 := by
  unfold mFourierCoeff exactSectorCircleSum
  simp only [smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have hrew : (fun x : UnitAddTorus (Fin 2) => mFourier (-k) x *
        (a i * mFourier (m i) x)) =
        (fun x => a i * (mFourier (-k) x * mFourier (m i) x)) := by
      funext x
      ring
    rw [hrew,integral_const_mul]
    change a i * mFourierCoeff (mFourier (m i)) k = _
    rw [exactSector_circleMonomial]
    split_ifs <;> simp
  · intro i _
    exact (show Continuous (fun x : UnitAddTorus (Fin 2) =>
      mFourier (-k) x * (a i * mFourier (m i) x)) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

/-- Discrete one-dimensional character orthogonality, normalized by
the exact grid size. `ZMod.stdAddChar` enumerates the roots of unity. -/
theorem exactSector_rootsOrthogonality (N : ℕ) [NeZero N] (m k : ZMod N) :
    (N : ℂ)⁻¹ * ∑ j : ZMod N, ZMod.stdAddChar (j*(m-k)) =
      if m = k then 1 else 0 := by
  by_cases h : m = k
  · simp [h,ZMod.card,NeZero.ne (N : ℂ)]
  · rw [if_neg h]
    have hz : m-k ≠ 0 := sub_ne_zero.mpr h
    have hs : ∑ j : ZMod N, ZMod.stdAddChar ((m-k)*j) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hz)
    simpa only [mul_comm (m-k),hs,mul_zero] using congrArg ((N : ℂ)⁻¹ * ·) hs

/-- Natural powers of the first circle character are exactly the
nonnegative Fourier modes. -/
theorem exactSector_fourier_nat (n : ℕ) (x : UnitAddCircle) :
    fourier 1 x ^ n = fourier (n : ℤ) x := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,fourier_add]

/-- Natural exponent vectors inject into integer Fourier frequencies. -/
theorem exactSector_integerExponent_injective :
    Function.Injective (fun k : Fin 2 →₀ ℕ => fun i => (k i : ℤ)) := by
  intro k m h
  dsimp only at h
  apply Finsupp.ext
  intro i
  exact_mod_cast congrFun h i

/-- Exact normalized circle extraction for any bivariate polynomial.
In particular it does not impose any nonvanishing condition on an
evaluated matrix, the proof of Proposition 4.11 [`prop:exact-sector`]. -/
theorem exactSector_circlePolynomial (p : MvPolynomial (Fin 2) ℂ) (k : Fin 2 →₀ ℕ) :
    mFourierCoeff (fun x : UnitAddTorus (Fin 2) =>
      MvPolynomial.eval (fun i => fourier 1 (x i)) p)
      (fun i => (k i : ℤ)) = p.coeff k := by
  have heval : (fun x : UnitAddTorus (Fin 2) =>
      MvPolynomial.eval (fun i => fourier 1 (x i)) p) =
      exactSectorCircleSum (fun d : ↥p.support => p.coeff d.1)
        (fun d i => (d.1 i : ℤ)) := by
    funext x
    rw [MvPolynomial.eval_eq']
    unfold exactSectorCircleSum
    dsimp only
    rw [Finset.sum_coe_sort p.support (fun d =>
      p.coeff d * mFourier (fun i => (d i : ℤ)) x)]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    simp only [exactSector_fourier_nat,mFourier,ContinuousMap.coe_mk]
  rw [heval,exactSector_circleSum]
  have heq (d : Fin 2 →₀ ℕ) : (fun i => (k i : ℤ)) = (fun i => (d i : ℤ)) ↔ k = d :=
    exactSector_integerExponent_injective.eq_iff
  simp only [heq]
  trans ∑ d ∈ p.support, if k = d then p.coeff d else 0
  · exact Finset.sum_coe_sort p.support (fun d => if k = d then p.coeff d else 0)
  by_cases hk : k ∈ p.support
  · simp [Finset.sum_ite_eq',hk]
  · have hz : p.coeff k = 0 := by simpa [MvPolynomial.mem_support_iff] using hk
    simp [hk,hz]

/-- Two-dimensional roots-of-unity orthogonality on the full grid,
with the source normalization `1/N²`. -/
theorem exactSector_rootsOrthogonality_two (N : ℕ) [NeZero N]
    (m k : Fin 2 → ZMod N) :
    ((N : ℂ)⁻¹)^2 * ∑ x : Fin 2 → ZMod N,
      ∏ i : Fin 2, ZMod.stdAddChar (x i * (m i-k i)) =
      if m = k then 1 else 0 := by
  rw [← Fintype.prod_sum (fun (i : Fin 2) (j : ZMod N) =>
    ZMod.stdAddChar (j * (m i-k i)))]
  have hn : ((N : ℂ)⁻¹)^2 = ∏ _i : Fin 2, (N : ℂ)⁻¹ := by simp
  rw [hn,← Finset.prod_mul_distrib]
  simp_rw [exactSector_rootsOrthogonality]
  by_cases h : m = k
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Natural polynomial powers on the roots-of-unity grid are the
corresponding finite characters. -/
theorem exactSector_root_pow (N : ℕ) [NeZero N] (n : ℕ) (x : ZMod N) :
    ZMod.stdAddChar x ^ n = ZMod.stdAddChar (x * (n : ZMod N)) := by
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]

/-- A polynomial's exponent vectors do not alias on a grid when each
coordinate is strictly smaller than the grid order. -/
theorem exactSector_rootExponent_eq (N : ℕ) (d k : Fin 2 →₀ ℕ)
    (hd : ∀ i, d i < N) (hk : ∀ i, k i < N) :
    (fun i => (d i : ZMod N)) = (fun i => (k i : ZMod N)) ↔ d = k := by
  constructor
  · intro h
    apply Finsupp.ext
    intro i
    have hi := (ZMod.natCast_eq_natCast_iff' (d i) (k i) N).mp (congrFun h i)
    simpa [Nat.mod_eq_of_lt (hd i),Nat.mod_eq_of_lt (hk i)] using hi
  · rintro rfl
    rfl

/-- Roots-of-unity extraction, with a literal finite grid of order `N²`.
The degree condition is the exact no-aliasing condition used in the proof of Proposition 4.11 [`prop:exact-sector`]. -/
theorem exactSector_rootsPolynomial (N : ℕ) [NeZero N]
    (p : MvPolynomial (Fin 2) ℂ) (k : Fin 2 →₀ ℕ)
    (hp : ∀ d ∈ p.support, ∀ i, d i < N) (hk : ∀ i, k i < N) :
    ((N : ℂ)⁻¹)^2 * ∑ x : Fin 2 → ZMod N,
      (∏ i : Fin 2, ZMod.stdAddChar (-(x i * (k i : ZMod N)))) *
        MvPolynomial.eval (fun i => ZMod.stdAddChar (x i)) p = p.coeff k := by
  have hsum : (∑ x : Fin 2 → ZMod N,
      (∏ i : Fin 2, ZMod.stdAddChar (-(x i * (k i : ZMod N)))) *
        MvPolynomial.eval (fun i => ZMod.stdAddChar (x i)) p) =
      ∑ d ∈ p.support, ∑ x : Fin 2 → ZMod N,
        (∏ i : Fin 2, ZMod.stdAddChar (-(x i * (k i : ZMod N)))) *
          (p.coeff d * ∏ i : Fin 2, ZMod.stdAddChar (x i) ^ d i) := by
    simp_rw [MvPolynomial.eval_eq',Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum,Finset.mul_sum]
  have hmono (d : Fin 2 →₀ ℕ) :
      ((N : ℂ)⁻¹)^2 * ∑ x : Fin 2 → ZMod N,
        (∏ i : Fin 2, ZMod.stdAddChar (-(x i * (k i : ZMod N)))) *
          (p.coeff d * ∏ i : Fin 2, ZMod.stdAddChar (x i) ^ d i) =
      p.coeff d * (if (fun i => (d i : ZMod N)) = (fun i => (k i : ZMod N))
        then 1 else 0) := by
    have hi (x : Fin 2 → ZMod N) :
        (∏ i : Fin 2, ZMod.stdAddChar (-(x i * (k i : ZMod N)))) *
          (p.coeff d * ∏ i : Fin 2, ZMod.stdAddChar (x i) ^ d i) =
        p.coeff d * ∏ i : Fin 2,
          ZMod.stdAddChar (x i * ((d i : ZMod N)-(k i : ZMod N))) := by
      rw [mul_left_comm,← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [exactSector_root_pow,← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hi]
    rw [← Finset.mul_sum,mul_left_comm,exactSector_rootsOrthogonality_two]
  simp_rw [hmono]
  have hsum : ∑ d ∈ p.support,
      p.coeff d * (if (fun i => (d i : ZMod N)) = (fun i => (k i : ZMod N))
        then 1 else 0) =
      ∑ d ∈ p.support, if d = k then p.coeff d else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    simp only [exactSector_rootExponent_eq N d k (hp d hd) hk]
    split_ifs <;> simp
  rw [hsum]
  by_cases h : k ∈ p.support
  · simp [h]
  · have hz : p.coeff k = 0 := by simpa [MvPolynomial.mem_support_iff] using h
    simp [h,hz]

end
end TiltedIsing.Impl.RG
