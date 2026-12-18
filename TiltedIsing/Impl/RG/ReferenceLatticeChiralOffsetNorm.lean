-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralMiddleEstimate
import TiltedIsing.Impl.RG.ReferenceLatticeChiralContraction
import Mathlib.Tactic

/-! # Schur decay above each adaptive cutoff, -/

public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- Moving all lower endpoints up by the same number of shells gives
geometric decay in operator norm on the same localized input fields. -/
theorem referenceLatticeChiralBand_offset_norm_le
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      let n := ⌈t⌉₊
      let δ := t / n
      let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm
      ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (F : (ℝ × ℝ) → ℂ),
        Continuous F → ∀ (u : Fin (n * n) → ℝ) (M : Fin (n * n) → ℕ) (κ : ℝ),
        0 < κ → (∀ i, 0 ≤ u i) →
        (∀ i x, x ∈ referenceLatticeChiralGridBox S δ (e i) → ‖F x‖ ≤ u i) →
        (∀ i, M i < N → (κ * u i) * (2 : ℝ) ^ (-(M i : ℤ)) ≤ 1) →
        ∀ r : ℕ,
          ‖∑ i, referenceLatticeChiralBandMatrix χ B hB N ω ((M i + r : ℕ) : ℤ)
            (fun p => referenceLatticeChiralFieldMoment B hB
              (referenceLatticeChiralGridPiece S δ (e i) F) p 0)‖ ≤
          (C / κ) * (1 / 2 : ℝ) ^ r := by
  classical
  obtain ⟨s, hsep⟩ := referenceLatticeChiralGrid_far_separation K hK hdet
  let d := (2 * s + 1) ^ 2
  obtain ⟨η, hη, hηt, hcon⟩ :=
    referenceLatticeChiralBandMatrix_sum_norm_le_quarter_of_localized χ d
  have hηR : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt.ne
  refine ⟨(1 / 4) / η.toReal, by positivity, ?_⟩
  intro S hS t ht B n δ e hB N ω F hF u M κ hκ hu hbox hhigh r
  let c := κ * η.toReal * (2 : ℝ) ^ r
  have hc : 0 < c := by dsimp [c]; positivity
  let M' := fun i => M i + r
  let F' := fun x => (c : ℂ) * F x
  let P := fun i => referenceLatticeChiralGridPiece S δ (e i) F
  let Q := fun i x => if M' i < N then referenceLatticeChiralGridPiece S δ (e i) F' x else 0
  let v := fun i => if M' i < N then ENNReal.ofReal (c * u i) else 0
  let w := fun i => ENNReal.ofReal ((2 : ℝ) ^ (-(M' i : ℤ)))
  obtain ⟨hn, hδh, _⟩ := referenceLatticeChiralGrid_width_bounds t ht
  have hδ : 0 < δ := by change 0 < t / (n : ℝ); linarith
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have htδ : t = δ * n := (div_mul_cancel₀ t hnR).symm
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  have hFc : Continuous F' := hF.const_mul _
  have hDc : IsCompact (closure D) :=
    (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure
  have hFI : IntegrableOn F' D :=
    (hFc.continuousOn.integrableOn_compact hDc).mono_set subset_closure
  have hQm (i) : Measurable (Q i) := by
    by_cases hi : M' i < N
    · simpa only [Q, hi, ite_true, referenceLatticeChiralGridPiece] using hFc.measurable.indicator
        (referenceLatticeChiralGridBox_measurableSet S δ (e i))
    · simp [Q, hi]
  have hQI (i) : IntegrableOn (Q i) D := by
    by_cases hi : M' i < N
    · simpa only [Q, hi, ite_true, referenceLatticeChiralGridPiece] using hFI.indicator
        (referenceLatticeChiralGridBox_measurableSet S δ (e i))
    · simp [Q, hi]
  have hF' (i x) (hx : x ∈ referenceLatticeChiralGridBox S δ (e i)) :
      ‖F' x‖ₑ ≤ ENNReal.ofReal (c * u i) := by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbox i x hx) hc.le)
  have hQu (i x) : ‖Q i x‖ₑ ≤ v i := by
    by_cases hi : M' i < N
    · by_cases hx : x ∈ referenceLatticeChiralGridBox S δ (e i)
      · simpa [Q, v, hi, referenceLatticeChiralGridPiece, Set.indicator_of_mem hx] using hF' i x hx
      · simp [Q, v, hi, referenceLatticeChiralGridPiece, Set.indicator_of_notMem hx]
    · simp [Q, v, hi]
  have hwη (i) (hi : M' i < N) : w i * ENNReal.ofReal (c * u i) ≤ η := by
    have hMi : M i < N := by dsimp [M'] at hi; omega
    have he : (2 : ℝ) ^ (-(M' i : ℤ)) * (c * u i) =
        η.toReal * ((κ * u i) * (2 : ℝ) ^ (-(M i : ℤ))) := by
      dsimp [M', c]
      rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [zpow_neg, zpow_natCast]
      have hp : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (by positivity), he]
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hηR.le (hhigh i hMi))).trans_eq
      (ENNReal.ofReal_toReal hηt.ne)
  have hw (i) : w i * v i ≤ η := by
    by_cases hi : M' i < N
    · simpa [v, hi] using hwη i hi
    · simp [v, hi]
  have hsum (x) : (∑ i, w i * ‖Q i x‖ₑ) ≤ η :=
    referenceLatticeChiralGridPiece_weighted_enorm_sum_le S δ hδ e.toEmbedding F'
      (fun i => M' i < N) w (fun i => ENNReal.ofReal (c * u i)) η hF' hwη x
  let label := fun x : ℝ × ℝ =>
    let z := referenceLatticeMatrixApply S⁻¹ x
    (⌊z.1 / δ⌋, ⌊z.2 / δ⌋)
  let near := fun x => Finset.univ.filter fun i =>
    e i ∈ referenceLatticeChiralGridNearBoxes n s (label x)
  have hd (x) : (near x).card ≤ d := by
    refine le_trans ?_ (referenceLatticeChiralGridNearBoxes_card_le n s (label x))
    exact Finset.card_le_card_of_injOn e (fun i hi => (Finset.mem_filter.mp hi).2) e.injective.injOn
  have hs (x y i) (hi : i ∉ near x) (hy : Q i y ≠ 0) (m : ℤ × ℤ) :
      1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom B m) := by
    have hy' : y ∈ referenceLatticeChiralGridBox S δ (e i) := by
      by_contra hnmem
      exact hy (by simp [Q, referenceLatticeChiralGridPiece, Set.indicator_of_notMem hnmem])
    have hh := hsep S hS n hn δ hδh x y (e i)
      (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hy' m
    simpa only [B, ← htδ] using hh
  have hh := hcon B hB N ω _ M' Q v near hQm hQI hw hQu hsum hd hs
  have he (i) :
      referenceLatticeChiralBandMatrix χ B hB N ω (M' i : ℤ)
          (fun p => referenceLatticeChiralFieldMoment B hB (Q i) p 0) =
        (c : ℂ) • referenceLatticeChiralBandMatrix χ B hB N ω (M' i : ℤ)
          (fun p => referenceLatticeChiralFieldMoment B hB (P i) p 0) := by
    by_cases hi : M' i < N
    · have hQ (x) : Q i x = (c : ℂ) * P i x := by
        by_cases hx : x ∈ referenceLatticeChiralGridBox S δ (e i) <;>
          simp [Q, P, F', hi, referenceLatticeChiralGridPiece, Set.indicator_apply, hx]
      ext k l
      simp only [referenceLatticeChiralBandMatrix, Matrix.smul_apply, smul_eq_mul,
        referenceLatticeChiralFieldMoment, hQ]
      simp_rw [mul_left_comm _ (c : ℂ), integral_const_mul, mul_div_assoc]
      ring
    · have hI : Finset.Icc ((M' i : ℤ) + 1) (N : ℤ) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      ext k l
      simp [referenceLatticeChiralBandMatrix, referenceLatticeMixedCutoffPropagator, hI]
  simp_rw [he, ← Finset.smul_sum, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hh
  rw [mul_comm c] at hh
  have hnorm := (le_div_iff₀ hc).mpr hh
  refine hnorm.trans_eq ?_
  dsimp [c]
  rw [div_pow, one_pow]
  have hpow : (2 : ℝ) ^ r ≠ 0 := by positivity
  field_simp

end TiltedIsing.Impl.RG
