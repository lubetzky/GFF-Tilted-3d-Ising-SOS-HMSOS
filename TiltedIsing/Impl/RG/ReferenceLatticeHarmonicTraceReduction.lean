-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicDilation

/-! # Reduction of determinant dilation to the quadratic trace -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem product_coeff_esymm {ι : Type} [Fintype ι] (a : ι → ℂ) (n : ℕ) :
    (∏ i, (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ)).coeff n =
      MvPolynomial.aeval (fun i => -a i) (MvPolynomial.esymm ι ℂ n) := by
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [Finset.prod_one_add]
  simp only [Polynomial.finset_sum_coeff]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
  rw [Finset.powersetCard_eq_filter]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have hh : (∏ i ∈ s, (-Polynomial.C (a i) * Polynomial.X)) =
      Polynomial.C (∏ i ∈ s, -a i) * Polynomial.X ^ s.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    simpa only [map_neg] using
      (map_prod (Polynomial.C : ℂ →+* Polynomial ℂ) (fun i => -a i) s).symm
  rw [hh]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, eq_comm]

/-- Matching the quadratic trace limits under dilation implies matching all
constant-source determinant coefficient limits. -/
theorem referenceLattice_chiral_dilation_of_quadratic_trace
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (hD : (a • B).det ≠ 0)
    (ω : Bool) (c : ℂ)
    (hc : Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ 2) atTop (𝓝 c))
    (hd : Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ (a • B) hD N,
      referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k.1 ^ 2)
      atTop (𝓝 ((a : ℂ) ^ 2 * c)))
    (n : ℕ) (A : ℂ)
    (hA : Tendsto (fun N : ℕ =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff n)
      atTop (𝓝 A)) :
    Tendsto (fun N : ℕ =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ (a • B) hD N) ω).coeff n)
      atTop (𝓝 ((a : ℂ) ^ n * A)) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let f := fun N (i : ReferenceLatticeRetainedMode χ B hB N) =>
    -referenceLatticeRawPropagatorMultiplier χ B N ω i.1
  let g := fun N (i : ReferenceLatticeRetainedMode χ (a • B) hD N) =>
    (a : ℂ)⁻¹ * -referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1
  let t : ℕ → ℂ := fun k => if k = 1 then 0 else if k = 2 then c else
    (-1 : ℂ) ^ k * ∑' i : ℤ × ℤ, referenceLatticeUncutMultiplier B ω i ^ k
  have rawB : ∀ k, 0 < k → Tendsto (fun N =>
      ∑ i : ReferenceLatticeRetainedMode χ B hB N,
        referenceLatticeRawPropagatorMultiplier χ B N ω i.1 ^ k)
      atTop (𝓝 (if k = 1 then 0 else if k = 2 then c else
        ∑' i : ℤ × ℤ, referenceLatticeUncutMultiplier B ω i ^ k)) := by
    intro k hk
    by_cases h1 : k = 1
    · subst k
      simp only [if_true]
      have hz : ∀ N, (∑ i : ReferenceLatticeRetainedMode χ B hB N,
          referenceLatticeRawPropagatorMultiplier χ B N ω i.1 ^ 1) = 0 :=
        fun N => referenceLattice_odd_raw_trace_eq_zero χ B hB N ω 1 (by decide)
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · by_cases h2 : k = 2
      · subst k
        simpa only [if_false, if_true, show (2 : ℕ) ≠ 1 by decide] using hc
      · simpa only [if_false, h1, h2] using
          referenceLattice_raw_trace_tendsto_uncut χ B hB ω k (by omega)
  have rawD : ∀ k, 0 < k → Tendsto (fun N =>
      ∑ i : ReferenceLatticeRetainedMode χ (a • B) hD N,
        referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1 ^ k)
      atTop (𝓝 ((a : ℂ) ^ k * (if k = 1 then 0 else if k = 2 then c else
        ∑' i : ℤ × ℤ, referenceLatticeUncutMultiplier B ω i ^ k))) := by
    intro k hk
    by_cases h1 : k = 1
    · subst k
      simp only [if_true, mul_zero]
      have hz : ∀ N, (∑ i : ReferenceLatticeRetainedMode χ (a • B) hD N,
          referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1 ^ 1) = 0 :=
        fun N => referenceLattice_odd_raw_trace_eq_zero χ (a • B) hD N ω 1 (by decide)
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · by_cases h2 : k = 2
      · subst k
        simpa only [if_false, if_true, show (2 : ℕ) ≠ 1 by decide] using hd
      · simpa only [if_false, h1, h2] using
          referenceLattice_raw_trace_tendsto_dilate_of_gt_two χ B hB a ha hD ω k (by omega)
  have hf : ∀ k, 0 < k → Tendsto (fun N => ∑ i, f N i ^ k) atTop (𝓝 (t k)) := by
    intro k hk
    have h := (rawB k hk).const_mul ((-1 : ℂ) ^ k)
    have ht : (-1 : ℂ) ^ k * (if k = 1 then 0 else if k = 2 then c else
        ∑' i : ℤ × ℤ, referenceLatticeUncutMultiplier B ω i ^ k) = t k := by
      by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [t, h1, h2]
    rw [ht] at h
    convert h using 1
    funext N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (-referenceLatticeRawPropagatorMultiplier χ B N ω i.1) ^ k = _
    rw [show -referenceLatticeRawPropagatorMultiplier χ B N ω i.1 =
      (-1 : ℂ) * referenceLatticeRawPropagatorMultiplier χ B N ω i.1 by ring, mul_pow]
  have hg : ∀ k, 0 < k → Tendsto (fun N => ∑ i, g N i ^ k) atTop (𝓝 (t k)) := by
    intro k hk
    have h := (rawD k hk).const_mul ((a : ℂ)⁻¹ ^ k * (-1 : ℂ) ^ k)
    have ht : ((a : ℂ)⁻¹ ^ k * (-1 : ℂ) ^ k) * ((a : ℂ) ^ k *
        (if k = 1 then 0 else if k = 2 then c else
          ∑' i : ℤ × ℤ, referenceLatticeUncutMultiplier B ω i ^ k)) = t k := by
      have hp : (a : ℂ) ^ k ≠ 0 := pow_ne_zero _ ha0
      rw [inv_pow]
      have hcanc : ((a : ℂ) ^ k)⁻¹ * (a : ℂ) ^ k = 1 := inv_mul_cancel₀ hp
      calc
        _ = (((a : ℂ) ^ k)⁻¹ * (a : ℂ) ^ k) * ((-1 : ℂ) ^ k *
          (if k = 1 then 0 else if k = 2 then c else
            ∑' i : ℤ × ℤ, referenceLatticeUncutMultiplier B ω i ^ k)) := by ring
        _ = t k := by
          rw [hcanc, one_mul]
          by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [t, h1, h2]
    rw [ht] at h
    convert h using 1
    funext N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change ((a : ℂ)⁻¹ * -referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1) ^ k = _
    rw [show -referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1 =
      (-1 : ℂ) * referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1 by ring, mul_pow, mul_pow]
    ring
  obtain ⟨e, he, he'⟩ := referenceLattice_esymm_limits_eq_of_traces _ _ f g t hf hg n
  have hfe : Tendsto (fun N => MvPolynomial.aeval (f N)
      (MvPolynomial.esymm (ReferenceLatticeRetainedMode χ B hB N) ℂ n)) atTop (𝓝 A) := by
    convert hA using 1
    funext N
    change _ = (∏ i : ReferenceLatticeRetainedMode χ B hB N,
      (1 - Polynomial.C (referenceLatticeRawPropagatorMultiplier χ B N ω i.1) * Polynomial.X)).coeff n
    exact (product_coeff_esymm _ _).symm
  have hEq : e = A := tendsto_nhds_unique he hfe
  subst e
  have hscaled := he'.const_mul ((a : ℂ) ^ n)
  convert hscaled using 1
  funext N
  change (∏ i : ReferenceLatticeRetainedMode χ (a • B) hD N,
    (1 - Polynomial.C (referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1) * Polynomial.X)).coeff n = _
  rw [product_coeff_esymm, ← referenceLattice_esymm_eval_mul]
  have hfun : (fun i : ReferenceLatticeRetainedMode χ (a • B) hD N =>
      -referenceLatticeRawPropagatorMultiplier χ (a • B) N ω i.1) =
      (fun i => (a : ℂ) * g N i) := by
    funext i
    simp [g, ha0]
  rw [hfun]

/-- Quadratic trace dilation suffices for the compact-shape, all-area
zero-transfer geometric bound. -/
theorem referenceLatticePolarizedZeroTransfer_uniform_of_quadratic_dilation
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (hquad : ∀ S ∈ K, ∀ (hS : S.det ≠ 0) (a : ℝ), 0 < a →
      ∀ (hB : (a • S).det ≠ 0) (ω : Bool) (c : ℂ),
      Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ S hS N,
        referenceLatticeRawPropagatorMultiplier χ S N ω k.1 ^ 2) atTop (𝓝 c) →
      Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ (a • S) hB N,
        referenceLatticeRawPropagatorMultiplier χ (a • S) N ω k.1 ^ 2)
        atTop (𝓝 ((a : ℂ) ^ 2 * c))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (a : ℝ), 0 < a → ∀ (hB : (a • S).det ≠ 0)
      (v : (ℤ × ℤ) → ℂ), Summable (fun p => ‖v p‖) → v 0 = 1 →
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticePolarizedZeroTransfer (referenceLatticeDatum χ (a • S) hB N) v ω r)
          atTop (𝓝 (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  apply referenceLatticePolarizedZeroTransfer_dilated_uniform_of_chiral_dilation χ K hK hdet hvol
  intro S hSK hS a ha hB A hA ω n
  obtain ⟨c, hc⟩ := referenceLattice_quadratic_trace_tendsto χ S hS ω
  exact referenceLattice_chiral_dilation_of_quadratic_trace χ S hS a ha hB ω c hc
    (hquad S hSK hS a ha hB ω c hc) n (A ω n) (hA ω n)

end TiltedIsing.Impl.RG
