-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandPosition
import TiltedIsing.Impl.RG.ReferenceLatticeOddTrace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Cell orthogonality for the Schur compression -/

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- Conjugation of an antiperiodic phase is inversion of its mode label. -/
theorem referenceLatticeChiralPhase_conj
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    conj (referenceLatticeChiralPhase B k x) =
      referenceLatticeChiralPhase B (referenceLatticeInversion k) x := by
  unfold referenceLatticeChiralPhase
  rw [← Complex.exp_conj, referenceLatticeModeMomentum_inversion]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- Orthogonality in the unnormalized physical cell has the factor of its area. -/
theorem referenceLatticeChiralPhase_cell_inner
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (k l : ℤ × ℤ) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      referenceLatticeChiralPhase B k x * conj (referenceLatticeChiralPhase B l x)) =
      if k = l then (referenceLatticeVolume B : ℂ) else 0 := by
  classical
  simp_rw [referenceLatticeChiralPhase_conj]
  unfold referenceLatticeChiralPhase
  rw [referenceLattice_period_cell_phase_orthogonality]
  have heq : (k.1 + (referenceLatticeInversion l).1 + 1 = 0 ∧
      k.2 + (referenceLatticeInversion l).2 + 1 = 0) ↔ k = l := by
    rcases k with ⟨k₁, k₂⟩
    rcases l with ⟨l₁, l₂⟩
    simp only [referenceLatticeInversion, Prod.mk.injEq]
    omega
  simp only [heq]

/-- A finite mode expansion has its Euclidean squared norm times the
physical cell area. In particular, aliases are excluded by injectivity
of the mode labelling. -/
theorem referenceLatticeChiralPhase_cell_norm_sq
    {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ι → ℤ × ℤ) (hk : Function.Injective k) (u : ι → ℂ) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      ‖∑ i, u i * referenceLatticeChiralPhase B (k i) x‖ ^ 2) =
      referenceLatticeVolume B * ∑ i, ‖u i‖ ^ 2 := by
  classical
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  let μ : Measure (ℝ × ℝ) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
  let P := fun i => referenceLatticeChiralPhase B (k i)
  have hP (i) : Continuous (P i) := by
    unfold P referenceLatticeChiralPhase momentumPairing
    fun_prop
  have hnorm (i) (x : ℝ × ℝ) : ‖P i x‖ = 1 := by
    simp [P, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hI (i j) : Integrable (fun x => u i * conj (u j) * (P i x * conj (P j x))) μ := by
    apply (integrable_const (‖u i‖ * ‖u j‖)).mono'
    · exact (((hP i).mul ((hP j).star)).const_mul _).aestronglyMeasurable
    · filter_upwards with x
      simp only [norm_mul, Complex.norm_conj, hnorm, mul_one, le_rfl]
  apply Complex.ofReal_injective
  have hcast : (∫ x, ((‖∑ i, u i * P i x‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      Complex.ofReal (∫ x, ‖∑ i, u i * P i x‖ ^ 2 ∂μ) :=
    integral_ofReal (f := fun x => ‖∑ i, u i * P i x‖ ^ 2)
  change Complex.ofReal (∫ x, ‖∑ i, u i * P i x‖ ^ 2 ∂μ) = _
  rw [← hcast, Complex.ofReal_mul, Complex.ofReal_sum]
  have hexpand (x : ℝ × ℝ) :
      ((‖∑ i, u i * P i x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, u i * conj (u j) * (P i x * conj (P j x)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  change (∫ x, ((‖∑ i, u i * P i x‖ ^ 2 : ℝ) : ℂ) ∂μ) = _
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hI i j)]
  have hpair (j : ι) :
      (∫ x, u i * conj (u j) * (P i x * conj (P j x)) ∂μ) =
        if i = j then (referenceLatticeVolume B : ℂ) * (‖u i‖ ^ 2 : ℝ) else 0 := by
    rw [integral_const_mul]
    change u i * conj (u j) * (∫ x in D,
      referenceLatticeChiralPhase B (k i) x * conj (referenceLatticeChiralPhase B (k j) x)) = _
    rw [referenceLatticeChiralPhase_cell_inner]
    simp only [hk.eq_iff]
    split_ifs with h
    · subst j
      rw [Complex.mul_conj', ← Complex.ofReal_pow, mul_comm]
    · simp
  simp_rw [hpair]
  simp

end TiltedIsing.Impl.RG
