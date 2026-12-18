-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
public import TiltedIsing.Impl.RG.ReferenceUVLabeledLog
import Mathlib.Tactic

/-! # Square-free source coefficients for the dressed reference action -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open MvPowerSeries Reference.TwoBlock

/-- Encode the positive source coefficients of a weight or action in independent
commuting source variables, with the original order of the exterior factors. -/
noncomputable def packet9ReferenceLabelSeries {q m : ℕ}
    (A : Finset (Fin q) → Alg m) : MvPowerSeries (Fin q) (Alg m) :=
  ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
    monomial (referenceUV_labelIndex S) (A S)

/-- The square-free piece of the exponential of the positive source action.
Every block in a contributing product is nonempty, so order `q` suffices. -/
noncomputable def packet9ReferenceLabelExp {q m : ℕ}
    (A : Finset (Fin q) → Alg m) (S : Finset (Fin q)) : Alg m :=
  coeff (referenceUV_labelIndex S)
    (∑ r ∈ Finset.range (q + 1),
      C (algebraMap ℂ (Alg m) ((r.factorial : ℂ)⁻¹)) * packet9ReferenceLabelSeries A ^ r)

/-- The mixed coefficient of the logarithm after division by the ordinary
weight. The log excludes the empty source set and has the connected signs. -/
noncomputable def packet9ReferenceLabelLog {q m : ℕ}
    (A : Finset (Fin q) → Alg m) (S : Finset (Fin q)) : Alg m :=
  coeff (referenceUV_labelIndex S)
    (∑ r ∈ (Finset.range (q + 1)).erase 0,
      C (algebraMap ℂ (Alg m) (((-1 : ℂ) ^ (r - 1)) / (r : ℂ))) *
        packet9ReferenceLabelSeries A ^ r)

/-- The three positive coefficients and the empty coefficient on two labels. -/
def packet9ReferencePairCoefficients {m : ℕ} (Z A B C : Alg m) (S : Finset (Fin 2)) : Alg m :=
  if 0 ∈ S then (if 1 ∈ S then C else A) else (if 1 ∈ S then B else Z)

/-- The four possible subsets of the two source labels. -/
theorem packet9ReferenceFinsetFinTwo_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h₀ : 0 ∈ S <;> by_cases h₁ : 1 ∈ S
  · right; right; right
    ext i; fin_cases i <;> simp_all
  · right; left
    ext i; fin_cases i <;> simp_all
  · right; right; left
    ext i; fin_cases i <;> simp_all
  · left
    ext i; fin_cases i <;> simp_all

private theorem labelSeries_pair {m : ℕ} (Z A B D : Alg m) :
    packet9ReferenceLabelSeries (packet9ReferencePairCoefficients Z A B D) =
      monomial (referenceUV_labelIndex ({0} : Finset (Fin 2))) A +
      monomial (referenceUV_labelIndex ({1} : Finset (Fin 2))) B +
      monomial (referenceUV_labelIndex ({0, 1} : Finset (Fin 2))) D := by
  classical
  have h : (Finset.univ : Finset (Fin 2)).powerset.erase ∅ = {{0}, {1}, {0, 1}} := by
    ext S
    rcases packet9ReferenceFinsetFinTwo_cases S with hS | hS | hS | hS <;> rw [hS] <;> decide
  rw [packet9ReferenceLabelSeries, h, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp [packet9ReferencePairCoefficients, add_comm, add_left_comm]

private theorem labelIndex_eq_iff {q : ℕ} (S T : Finset (Fin q)) :
    referenceUV_labelIndex S = referenceUV_labelIndex T ↔ S = T := by
  constructor
  · intro h
    ext i
    have hi := congrFun (congrArg DFunLike.coe h) i
    simp only [referenceUV_labelIndex_apply] at hi
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all
  · rintro rfl
    rfl

private theorem labelIndex_empty {q : ℕ} : referenceUV_labelIndex (∅ : Finset (Fin q)) = 0 := by
  ext i
  simp

/-- A nonempty subset appears once in the source polynomial; the empty subset
has coefficient zero. -/
theorem packet9ReferenceLabelSeries_coeff {q m : ℕ} (A : Finset (Fin q) → Alg m)
    (S : Finset (Fin q)) :
    coeff (referenceUV_labelIndex S) (packet9ReferenceLabelSeries A) =
      if S = ∅ then 0 else A S := by
  classical
  rw [packet9ReferenceLabelSeries, map_sum]
  simp only [coeff_monomial, labelIndex_eq_iff]
  by_cases hS : S = ∅ <;> simp [hS]

/-- The source exponential has unit ordinary part. -/
theorem packet9ReferenceLabelExp_empty {q m : ℕ} (A : Finset (Fin q) → Alg m) :
    packet9ReferenceLabelExp A ∅ = 1 := by
  have hzero : constantCoeff (packet9ReferenceLabelSeries A) = 0 := by
    simpa only [labelIndex_empty, coeff_zero_eq_constantCoeff_apply, ite_true] using
      packet9ReferenceLabelSeries_coeff A ∅
  rw [packet9ReferenceLabelExp, labelIndex_empty, coeff_zero_eq_constantCoeff_apply, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [hzero, zero_pow hr]
  · simp

/-- Subtracting the ordinary action leaves no empty source coefficient in the log. -/
theorem packet9ReferenceLabelLog_empty {q m : ℕ} (A : Finset (Fin q) → Alg m) :
    packet9ReferenceLabelLog A ∅ = 0 := by
  have hzero : constantCoeff (packet9ReferenceLabelSeries A) = 0 := by
    simpa only [labelIndex_empty, coeff_zero_eq_constantCoeff_apply, ite_true] using
      packet9ReferenceLabelSeries_coeff A ∅
  rw [packet9ReferenceLabelLog, labelIndex_empty, coeff_zero_eq_constantCoeff_apply, map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  simp [hzero, zero_pow (Finset.mem_erase.mp hr).1]

private theorem labelSeries_pair_coefficients {m : ℕ} (Z A B D : Alg m) (S : Finset (Fin 2)) :
    let V := packet9ReferenceLabelSeries (packet9ReferencePairCoefficients Z A B D)
    (coeff (referenceUV_labelIndex S) (1 : MvPowerSeries (Fin 2) (Alg m)) =
      packet9ReferencePairCoefficients 1 0 0 0 S) ∧
    (coeff (referenceUV_labelIndex S) V = packet9ReferencePairCoefficients 0 A B D S) ∧
    (coeff (referenceUV_labelIndex S) (V ^ 2) =
      packet9ReferencePairCoefficients 0 0 0 (A * B + B * A) S) := by
  classical
  dsimp only
  rw [labelSeries_pair, pow_two]
  simp only [add_mul, mul_add, monomial_mul_monomial, map_add, coeff_monomial, coeff_one,
    labelIndex_eq_iff]
  have hbad (T U : Finset (Fin 2)) (i : Fin 2) (hi : i ∈ T) (hj : i ∈ U) :
      referenceUV_labelIndex S ≠ referenceUV_labelIndex T + referenceUV_labelIndex U := by
    intro h
    have he := congrFun (congrArg DFunLike.coe h) i
    simp only [Finsupp.add_apply, referenceUV_labelIndex_apply, hi, hj, ite_true] at he
    split_ifs at he <;> omega
  have hsum : referenceUV_labelIndex ({0} : Finset (Fin 2)) + referenceUV_labelIndex {1} =
      referenceUV_labelIndex {0, 1} := by
    ext i
    fin_cases i <;> simp
  have hzero : referenceUV_labelIndex S = 0 ↔ S = ∅ := by
    rw [← labelIndex_empty (q := 2)]
    exact labelIndex_eq_iff S ∅
  simp only [hbad {0} {0} 0 (by decide) (by decide),
    hbad {0} {0, 1} 0 (by decide) (by decide), hbad {0, 1} {0} 0 (by decide) (by decide),
    hbad {1} {1} 1 (by decide) (by decide),
    hbad {1} {0, 1} 1 (by decide) (by decide), hbad {0, 1} {1} 1 (by decide) (by decide),
    hbad {0, 1} {0, 1} 0 (by decide) (by decide), ← add_comm (referenceUV_labelIndex {0})
      (referenceUV_labelIndex ({1} : Finset (Fin 2))), hsum, labelIndex_eq_iff,
    hzero, ite_false, zero_add, add_zero]
  rcases packet9ReferenceFinsetFinTwo_cases S with hS | hS | hS | hS <;> rw [hS] <;>
    simp [packet9ReferencePairCoefficients, add_comm,
      show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({0} : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({1} : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide]

/-- The exponential on two commuting insertions restores the ordered product
with coefficient one. It also keeps the independently carried mixed action. -/
theorem packet9ReferenceLabelExp_pair {m : ℕ} (A B D : Alg m) (h : Commute A B)
    (S : Finset (Fin 2)) :
    packet9ReferenceLabelExp (packet9ReferencePairCoefficients 0 A B D) S =
      packet9ReferencePairCoefficients 1 A B (D + A * B) S := by
  classical
  obtain ⟨h₀, h₁, h₂⟩ := labelSeries_pair_coefficients 0 A B D S
  unfold packet9ReferenceLabelExp
  rw [show Finset.range (2 + 1) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [map_add, coeff_C_mul, pow_zero, pow_one, h₀, h₁, h₂]
  rw [← h.eq]
  rcases packet9ReferenceFinsetFinTwo_cases S with hS | hS | hS | hS <;> rw [hS] <;>
    simp [packet9ReferencePairCoefficients, ← Algebra.smul_def, Nat.factorial] <;> module

/-- The logarithm leaves the singleton coefficients and subtracts the product
of the singleton coefficients in the mixed term. -/
theorem packet9ReferenceLabelLog_pair {m : ℕ} (Z A B D : Alg m) (h : Commute A B)
    (S : Finset (Fin 2)) :
    packet9ReferenceLabelLog (packet9ReferencePairCoefficients Z A B D) S =
      packet9ReferencePairCoefficients 0 A B (D - A * B) S := by
  classical
  obtain ⟨_, h₁, h₂⟩ := labelSeries_pair_coefficients Z A B D S
  unfold packet9ReferenceLabelLog
  rw [show (Finset.range (2 + 1)).erase 0 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [map_add, coeff_C_mul, pow_one, h₁, h₂]
  rw [← h.eq]
  rcases packet9ReferenceFinsetFinTwo_cases S with hS | hS | hS | hS <;> rw [hS] <;>
    simp [packet9ReferencePairCoefficients, ← Algebra.smul_def] <;> module

end TiltedIsing.Impl.RG
