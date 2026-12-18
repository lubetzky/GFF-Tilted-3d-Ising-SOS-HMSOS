-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicInverseBound

/-! # Reduction of the all-area harmonic bound to coefficient dilation -/

public section

open Classical Filter
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- An uncut propagator scales linearly with the period lattice. -/
theorem referenceLatticeUncutMultiplier_dilate
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (a : ℝ) (ha : 0 < a) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeUncutMultiplier (a • B) ω k =
      (a : ℂ) * referenceLatticeUncutMultiplier B ω k := by
  have hm := referenceLatticeModeMomentum_dilate B hB a ha k
  have hp : referenceLatticeTorusMomentum (a • B) k =
      ((a⁻¹ : ℝ) : ℂ) * referenceLatticeTorusMomentum B k := by
    simp only [referenceLatticeTorusMomentum, hm, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  have hd : referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum (a • B) k) =
      ((a⁻¹ : ℝ) : ℂ) * referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B k) := by
    rw [hp]
    simp only [referenceDensityDiracDispersion, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
    split <;> push_cast <;> ring
  rw [referenceLatticeUncutMultiplier, hd, mul_inv_rev]
  simp [referenceLatticeUncutMultiplier, mul_comm]

/-- All absolutely convergent uncut traces scale with their degree. -/
theorem referenceLattice_uncut_trace_dilate
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (a : ℝ) (ha : 0 < a) (ω : Bool) (r : ℕ) :
    (∑' k : ℤ × ℤ, referenceLatticeUncutMultiplier (a • B) ω k ^ r) =
      (a : ℂ) ^ r * ∑' k : ℤ × ℤ, referenceLatticeUncutMultiplier B ω k ^ r := by
  simp_rw [referenceLatticeUncutMultiplier_dilate B hB a ha, mul_pow]
  exact tsum_mul_left

/-- For every degree above two, the ultraviolet trace limit scales with
its degree under positive lattice dilation. -/
theorem referenceLattice_raw_trace_tendsto_dilate_of_gt_two
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (hD : (a • B).det ≠ 0)
    (ω : Bool) (r : ℕ) (hr : 2 < r) :
    Filter.Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ (a • B) hD N,
      referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k.1 ^ r) Filter.atTop
      (nhds ((a : ℂ) ^ r * ∑' k : ℤ × ℤ, referenceLatticeUncutMultiplier B ω k ^ r)) := by
  rw [← referenceLattice_uncut_trace_dilate B hB a ha ω r]
  exact referenceLattice_raw_trace_tendsto_uncut χ (a • B) hD ω r hr

/-- Elementary symmetric polynomials are homogeneous in their inputs. -/
theorem referenceLattice_esymm_eval_mul {ι : Type} [Fintype ι]
    (f : ι → ℂ) (z : ℂ) (n : ℕ) :
    MvPolynomial.aeval (fun i => z * f i) (MvPolynomial.esymm ι ℂ n) =
      z ^ n * MvPolynomial.aeval f (MvPolynomial.esymm ι ℂ n) := by
  classical
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hc : t.card = n := (Finset.mem_powersetCard.mp ht).2
  rw [hc]

/-- Newton's identities transfer matching power-trace limits to matching
limits of the elementary symmetric functions, even for varying mode sets. -/
theorem referenceLattice_esymm_limits_eq_of_traces
    (σ τ : ℕ → Type) [∀ N, Fintype (σ N)] [∀ N, Fintype (τ N)]
    (f : ∀ N, σ N → ℂ) (g : ∀ N, τ N → ℂ)
    (t : ℕ → ℂ)
    (hf : ∀ k, 0 < k → Filter.Tendsto (fun N => ∑ i, f N i ^ k)
      Filter.atTop (nhds (t k)))
    (hg : ∀ k, 0 < k → Filter.Tendsto (fun N => ∑ i, g N i ^ k)
      Filter.atTop (nhds (t k))) :
    ∀ k, ∃ e : ℂ,
      Filter.Tendsto (fun N => MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ k))
        Filter.atTop (nhds e) ∧
      Filter.Tendsto (fun N => MvPolynomial.aeval (g N) (MvPolynomial.esymm (τ N) ℂ k))
        Filter.atTop (nhds e) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨1, by simpa using Filter.tendsto_const_nhds,
        by simpa using Filter.tendsto_const_nhds⟩
    · let I := (Finset.HasAntidiagonal.antidiagonal k).filter (fun x => x.1 < k)
      have he : ∀ x, ∃ z : ℂ, x ∈ I →
          Filter.Tendsto (fun N => MvPolynomial.aeval (f N)
            (MvPolynomial.esymm (σ N) ℂ x.1)) Filter.atTop (nhds z) ∧
          Filter.Tendsto (fun N => MvPolynomial.aeval (g N)
            (MvPolynomial.esymm (τ N) ℂ x.1)) Filter.atTop (nhds z) := by
        intro x
        by_cases hx : x ∈ I
        · obtain ⟨z, hz, hz'⟩ := ih x.1 (Finset.mem_filter.mp hx).2
          exact ⟨z, fun _ => ⟨hz, hz'⟩⟩
        · exact ⟨0, fun hx' => False.elim (hx hx')⟩
      choose e he using he
      let L : ℂ := (-1) ^ (k + 1) * ∑ x ∈ I, (-1) ^ x.1 * e x * t x.2
      have ht (x : ℕ × ℕ) (hx : x ∈ I) : 0 < x.2 := by
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
        have hlt := (Finset.mem_filter.mp hx).2
        omega
      have hlimf : Filter.Tendsto (fun N => (-1 : ℂ) ^ (k + 1) * ∑ x ∈ I,
          (-1 : ℂ) ^ x.1 * MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ x.1) *
            ∑ i, f N i ^ x.2) Filter.atTop (nhds L) := by
        apply Filter.Tendsto.const_mul
        apply tendsto_finset_sum
        intro x hx
        exact (((he x hx).1).const_mul _).mul (hf _ (ht x hx))
      have hlimg : Filter.Tendsto (fun N => (-1 : ℂ) ^ (k + 1) * ∑ x ∈ I,
          (-1 : ℂ) ^ x.1 * MvPolynomial.aeval (g N) (MvPolynomial.esymm (τ N) ℂ x.1) *
            ∑ i, g N i ^ x.2) Filter.atTop (nhds L) := by
        apply Filter.Tendsto.const_mul
        apply tendsto_finset_sum
        intro x hx
        exact (((he x hx).2).const_mul _).mul (hg _ (ht x hx))
      have hidf (N : ℕ) : (k : ℂ) * MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ k) =
          (-1 : ℂ) ^ (k + 1) * ∑ x ∈ I,
            (-1 : ℂ) ^ x.1 * MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ x.1) *
              ∑ i, f N i ^ x.2 := by
        have hh := congrArg (MvPolynomial.aeval (f N)) (MvPolynomial.mul_esymm_eq_sum (σ N) ℂ k)
        simpa [I, MvPolynomial.psum] using hh
      have hidg (N : ℕ) : (k : ℂ) * MvPolynomial.aeval (g N) (MvPolynomial.esymm (τ N) ℂ k) =
          (-1 : ℂ) ^ (k + 1) * ∑ x ∈ I,
            (-1 : ℂ) ^ x.1 * MvPolynomial.aeval (g N) (MvPolynomial.esymm (τ N) ℂ x.1) *
              ∑ i, g N i ^ x.2 := by
        have hh := congrArg (MvPolynomial.aeval (g N)) (MvPolynomial.mul_esymm_eq_sum (τ N) ℂ k)
        simpa [I, MvPolynomial.psum] using hh
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine ⟨L / k, ?_, ?_⟩
      · convert hlimf.div_const (k : ℂ) using 1
        funext N
        rw [← hidf N]
        field_simp
      · convert hlimg.div_const (k : ℂ) using 1
        funext N
        rw [← hidg N]
        field_simp

/-- If the chiral coefficient limits dilate with their degree, the zero-transfer
limits have one geometric bound for all positive areas and compact shapes. -/
theorem referenceLatticePolarizedZeroTransfer_dilated_uniform_of_chiral_dilation
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (hdilate : ∀ S ∈ K, ∀ (hS : S.det ≠ 0) (a : ℝ), 0 < a →
      ∀ (hB : (a • S).det ≠ 0) (A : Bool → ℕ → ℂ),
      (∀ ω n, Filter.Tendsto (fun N : ℕ =>
        (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ S hS N) ω).coeff n)
        Filter.atTop (nhds (A ω n))) →
      ∀ ω n, Filter.Tendsto (fun N : ℕ =>
        (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ (a • S) hB N) ω).coeff n)
        Filter.atTop (nhds ((a : ℂ) ^ n * A ω n))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (a : ℝ), 0 < a → ∀ (hB : (a • S).det ≠ 0)
      (v : (ℤ × ℤ) → ℂ), Summable (fun p => ‖v p‖) → v 0 = 1 →
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Filter.Tendsto (fun N =>
        referenceLatticePolarizedZeroTransfer (referenceLatticeDatum χ (a • S) hB N) v ω r)
          Filter.atTop (nhds (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  obtain ⟨C, c, hC, hc, hb⟩ :=
    referenceLatticeHarmonicLimitSeries_compact_logDerivative_bound χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hSK hS a ha hB v hv hv0
  have h : ∀ ω n, ∃ z : ℂ, Filter.Tendsto (fun N : ℕ =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ S hS N) ω).coeff n)
      Filter.atTop (nhds z) := fun ω n =>
    referenceLatticeConstantSourcePolynomial_coeff_tendsto χ S hS ω n
  choose A hA using h
  let b : Bool → ℕ → ℂ := fun _ r => PowerSeries.coeff r
    (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicLimitSeries A 1) *
      (referenceLatticeHarmonicLimitSeries A 1)⁻¹)
  refine ⟨b, ?_, ?_⟩
  · intro ω r
    have ht := referenceLatticePolarizedZeroTransfer_tendsto_of_chiral χ K hK hdet hvol
      S hSK a ha hB ω r v hv hv0 (fun σ n => (a : ℂ) ^ n * A σ n)
      (hdilate S hSK hS a ha hB A hA)
    have hs : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hv' : (referenceLatticeVolume (a • S) : ℂ) = (a : ℂ) ^ 2 := by
      rw [referenceLatticeVolume_dilate, hvol S hSK, mul_one]
      push_cast
      rfl
    rw [hv', referenceLatticeHarmonicLimitSeries_dilation A (a : ℂ) hs] at ht
    exact ht
  · intro ω r
    exact hb S hSK hS A hA r

end TiltedIsing.Impl.RG
