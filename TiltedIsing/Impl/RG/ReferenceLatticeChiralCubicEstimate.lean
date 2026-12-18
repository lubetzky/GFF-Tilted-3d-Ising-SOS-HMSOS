-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralAdaptiveSplit
import TiltedIsing.Impl.RG.ReferenceLatticeChiralLowEstimate
import TiltedIsing.Impl.RG.ReferenceLatticeChiralShellTrace
import TiltedIsing.Impl.RG.ReferenceLatticeChiralCubicMass
import TiltedIsing.Impl.RG.ReferenceLatticeChiralOffsetNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The adaptive cubic estimate and the free chiral determinant bound -/

public section

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

private theorem band_eq_zero_of_le_cutoff
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (h : ℤ) (hh : (N : ℤ) ≤ h)
    (a : (ℤ × ℤ) → ℂ) :
    referenceLatticeChiralBandMatrix χ B hB N ω h a = 0 := by
  have hI : Finset.Icc (h + 1) (N : ℤ) = ∅ := Finset.Icc_eq_empty (by omega)
  ext i j
  simp [referenceLatticeChiralBandMatrix, referenceLatticeMixedCutoffPropagator, hI]

private theorem band_sub_next_eq_shell
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (h : ℤ) (a : (ℤ × ℤ) → ℂ) :
    referenceLatticeChiralBandMatrix χ B hB N ω h a -
      referenceLatticeChiralBandMatrix χ B hB N ω (h + 1) a =
      if h < N then referenceLatticeChiralShellMatrix χ B hB N ω (h + 1) a else 0 := by
  classical
  by_cases hh : h < N
  · rw [ite_eq_left hh]
    ext i j
    simp only [referenceLatticeChiralBandMatrix, referenceLatticeChiralShellMatrix,
      Matrix.sub_apply, referenceLatticeMixedCutoffPropagator]
    have he : Finset.Icc (h + 1) (N : ℤ) = insert (h + 1) (Finset.Icc (h + 1 + 1) (N : ℤ)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    nth_rw 1 [he]
    rw [Finset.sum_insert (by simp)]
    ring
  · rw [ite_eq_right hh, band_eq_zero_of_le_cutoff χ B hB N ω h (by omega),
      band_eq_zero_of_le_cutoff χ B hB N ω (h + 1) (by omega), sub_zero]

private theorem geometric_root_cube_bound (D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    (∑ r ∈ Finset.range N, (D * (1 / 2 : ℝ) ^ r) ^ (1 / 3 : ℝ)) ^ 3 ≤
      (1 - (1 / 2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ^ 3 * D := by
  let q := (1 / 2 : ℝ) ^ (1 / 3 : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hterm (r : ℕ) : (D * (1 / 2 : ℝ) ^ r) ^ (1 / 3 : ℝ) =
      D ^ (1 / 3 : ℝ) * q ^ r := by
    rw [Real.mul_rpow hD (by positivity)]
    dsimp [q]
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ)), mul_comm (r : ℝ)]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : (∑ r ∈ Finset.range N, q ^ r) ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq₁]
    exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _
      (fun r _ => pow_nonneg hq r)
  calc
    _ ≤ (D ^ (1 / 3 : ℝ) * (1 - q)⁻¹) ^ 3 := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hsum (by positivity)) _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hD]
      norm_num
      exact mul_comm _ _

/-- The cubic budget for the same adaptive cutoffs as the low and middle
estimates. At each offset, disjoint inputs give a uniform Hilbert–Schmidt
bound, while the difference of the two shifted tails decays in operator norm. -/
theorem referenceLatticeChiralBand_cubic_estimate
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      let n := ⌈t⌉₊
      let δ := t / n
      let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm
      ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ)
        (u : Fin (n * n) → ℝ) (M : Fin (n * n) → ℕ) (κ : ℝ),
        let F := referenceLatticeChiralSourceField B A
        let P := fun i => referenceLatticeChiralGridPiece S δ (e i) F
        0 < κ → (∀ i, 0 ≤ u i) →
        (∀ i x, x ∈ referenceLatticeChiralGridBox S δ (e i) → ‖F x‖ ≤ u i) →
        (∀ i, M i < N → (κ * u i) * (2 : ℝ) ^ (-(M i : ℤ)) ≤ 1) →
        let R := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ)
          (fun p => referenceLatticeChiralFieldMoment B hB (P i) p 0)
        (R.charpoly.roots.map fun z => ‖z‖ ^ 3).sum ≤ (C / κ) * referenceLatticeSourceH2Sq B A := by
  classical
  obtain ⟨C₁, hC₁, hop⟩ := referenceLatticeChiralBand_offset_norm_le χ K hK hdet
  obtain ⟨C₂, hC₂, hmass⟩ := referenceLatticeChiralShell_mode_sq_mass_bound K hK hdet hvol
  let q := (1 / 2 : ℝ) ^ (1 / 3 : ℝ)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let C := (1 - q)⁻¹ ^ 3 * (2 * C₁ * C₂)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro S hS t ht B n δ e hB N ω A u M κ F P hκ hu hbox hhigh R
  let a := fun i p => referenceLatticeChiralFieldMoment B hB (P i) p 0
  let H := fun r : ℕ => ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω
    ((M i + r : ℕ) : ℤ) (a i)
  let T := fun r : ℕ => H r - H (r + 1)
  let E := referenceLatticeSourceH2Sq B A
  let V := referenceLatticeVolume B
  let μ := (volume : Measure (ℝ × ℝ)).restrict
    (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
  have hV : 0 < V := referenceLatticeVolume_pos B hB
  have hE : 0 ≤ E := mul_nonneg hV.le (Finset.sum_nonneg fun _ _ => by positivity)
  have ht₀ : 0 < t := by linarith
  have hF : Continuous F := referenceLatticeChiralSourceField_continuous B A
  have hHN : H N = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply band_eq_zero_of_le_cutoff
    omega
  have hR : R = ∑ r ∈ Finset.range N, T r := by
    change H 0 = _
    simp only [T, Finset.sum_range_sub', hHN, sub_zero]
  have hT (r : ℕ) : ‖T r‖ ≤ (2 * C₁ / κ) * (1 / 2 : ℝ) ^ r := by
    have h := hop S hS t ht hB N ω F hF u M κ hκ hu hbox hhigh
    change ∀ r : ℕ, ‖H r‖ ≤ _ at h
    have h' := (norm_sub_le (H r) (H (r + 1))).trans (add_le_add (h r) (h (r + 1)))
    change ‖T r‖ ≤ _ at h'
    rw [pow_succ] at h'
    refine h'.trans ?_
    calc
      _ = (3 / 2 : ℝ) * (C₁ / κ * (1 / 2 : ℝ) ^ r) := by ring
      _ ≤ 2 * (C₁ / κ * (1 / 2 : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  obtain ⟨hn, hδh, _⟩ := referenceLatticeChiralGrid_width_bounds t ht
  have hδ : 0 < δ := by change 0 < t / (n : ℝ); linarith
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have htδ : t = δ * n := (div_mul_cancel₀ t hnR).symm
  have hdisj (i j x) (hi : P i x ≠ 0) (hj : P j x ≠ 0) : i = j := by
    have hmem (l) (hl : P l x ≠ 0) : x ∈ referenceLatticeChiralGridBox S δ (e l) := by
      by_contra hnmem
      exact hl (Set.indicator_of_notMem hnmem F)
    exact e.injective (referenceLatticeChiralGridBox_eq_of_mem S δ hδ (hmem i hi) (hmem j hj))
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  have hDc : IsCompact (closure D) :=
    (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure
  have hFI : Integrable F μ := (hF.continuousOn.integrableOn_compact hDc).mono_set subset_closure
  have hFI₂ : Integrable (fun x => ‖F x‖ ^ 2) μ :=
    ((hF.norm.pow 2).continuousOn.integrableOn_compact hDc).mono_set subset_closure
  have hPI (i) : Integrable (P i) μ :=
    hFI.indicator (referenceLatticeChiralGridBox_measurableSet S δ (e i))
  have hPI₂ (i) : Integrable (fun x => ‖P i x‖ ^ 2) μ := by
    convert hFI₂.indicator (referenceLatticeChiralGridBox_measurableSet S δ (e i)) using 1
    ext x
    by_cases hx : x ∈ referenceLatticeChiralGridBox S δ (e i) <;>
      simp [P, referenceLatticeChiralGridPiece, hx]
  have hPE : (∑ i, ∫ x, ‖P i x‖ ^ 2 ∂μ) ≤ E := by
    rw [← integral_finsetSum _ (fun i _ => hPI₂ i)]
    refine (integral_congr_ae (μ := μ) ?_).trans_le
      (referenceLatticeChiralSourceField_integral_norm_sq_le_H2 B hB A)
    filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet
      (referenceLatticePeriodBasis B hB))] with x hx
    exact referenceLatticeChiralGridPiece_sum_apply S (hdet S hS) t δ hδ htδ hB e F
      (fun z => ‖z‖ ^ 2) (by simp) x hx
  let m := fun k => (referenceLatticeModeEnumeration χ B hB N k).1
  have hm : Function.Injective m := fun _ _ h =>
    (referenceLatticeModeEnumeration χ B hB N).injective (Subtype.ext h)
  have hHS (r : ℕ) : referenceLatticeChiralHSSq (T r) ≤ C₂ * E := by
    let g := fun i k => if M i + r < N then
      referenceLatticeTorusShellPropagator χ B ((M i + r : ℕ) + 1 : ℤ) ω (m k) else 0
    have he : T r = fun k l => ∑ i, g i k * a i (m k - m l) := by
      change H r - H (r + 1) = _
      simp only [H, ← Finset.sum_sub_distrib]
      ext k l
      simp only [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [show ((M i + (r + 1) : ℕ) : ℤ) = ((M i + r : ℕ) : ℤ) + 1 by omega,
        band_sub_next_eq_shell]
      by_cases hi : M i + r < N
      · have hi' : ((M i + r : ℕ) : ℤ) < N := by exact_mod_cast hi
        rw [ite_eq_left hi']
        simp [g, hi, referenceLatticeChiralShellMatrix, m]
      · have hi' : ¬ ((M i + r : ℕ) : ℤ) < N := by exact_mod_cast hi
        rw [ite_eq_right hi']
        simp [g, hi]
    have hg (i) : (∑ k, ‖g i k‖ ^ 2) ≤ C₂ * V := by
      by_cases hi : M i + r < N
      · have hs := hmass S hS t ht₀ χ hB N ((M i + r : ℕ) + 1 : ℤ) ω
        simp only [g, hi, ite_true, m]
        rw [(referenceLatticeModeEnumeration χ B hB N).sum_comp
          (fun k => ‖referenceLatticeTorusShellPropagator χ B ((M i + r : ℕ) + 1 : ℤ) ω k.1‖ ^ 2)]
        exact hs
      · simpa [g, hi] using (mul_nonneg hC₂.le hV.le)
    have h := referenceLatticeChiralHSSq_le_of_disjoint B hB m hm g P hdisj hPI hPI₂
    change V * _ ≤ _ at h
    rw [← he] at h
    have h' := h.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hg i) (integral_nonneg fun _ => sq_nonneg _))
    rw [← Finset.mul_sum] at h'
    have h'' := h'.trans (mul_le_mul_of_nonneg_left hPE (by positivity : 0 ≤ C₂ * V))
    exact (mul_le_mul_iff_right₀ hV).mp (by simpa only [mul_left_comm V C₂, mul_assoc] using h'')
  let b := (2 * C₁ / κ) * (C₂ * E)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  rw [hR]
  refine (referenceLatticeChiral_root_cube_sum_le_of_decomposition (Finset.range N) T
    (fun r => b * (1 / 2 : ℝ) ^ r) ?_).trans ?_
  · intro r _
    have h := mul_le_mul (hT r) (hHS r) (by
      unfold referenceLatticeChiralHSSq
      positivity) (by positivity : 0 ≤ (2 * C₁ / κ) * (1 / 2 : ℝ) ^ r)
    simpa only [b, mul_right_comm (2 * C₁ / κ)] using h
  · refine (geometric_root_cube_bound b hb N).trans_eq ?_
    dsimp [b, C, q]
    ring

/-- Statement, T1, 
For the shared admissible profile and a compact unit-area shape family, one
constant bounds the chiral determinant for every area V ≥ 1, ultraviolet
cutoff, chirality, and trigonometric polynomial. The Fourier coefficients
in the determinant are integrated over the physical cell. The cost uses
the unnormalized squared spatial H² norm and the physical cell area. -/
theorem referenceLatticeChiralPartition_le_exp_H2
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ReferenceLatticeChiralPartitionH2Bound χ K := by
  have hdet (S) (hS : S ∈ K) : S.det ≠ 0 := by
    intro h
    have hv := hvol S hS
    simp [referenceLatticeVolume, h] at hv
  obtain ⟨κ, C₁, hκ, hC₁, hsplit⟩ :=
    referenceLatticeChiralBand_exists_adaptive_low_middle χ K hK hdet hvol
  obtain ⟨C₂, hC₂, hcubic⟩ := referenceLatticeChiralBand_cubic_estimate χ K hK hdet hvol
  apply referenceLatticeChiralPartition_le_exp_H2_of_estimates χ K hvol
  refine ⟨C₁ + C₂ / κ, by positivity, ?_⟩
  intro S hS t ht hB N ω A B E
  let n := ⌈t⌉₊
  let δ := t / n
  let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm
  let P := fun i => referenceLatticeChiralGridPiece S δ (e i) (referenceLatticeChiralSourceField B A)
  let a := fun i p => referenceLatticeChiralFieldMoment B hB (P i) p 0
  obtain ⟨u, M, hu, hbox, _, _, hhigh, _, hR, htrace, hlow⟩ := hsplit S hS t ht hB N ω A
  have h₃ := hcubic S hS t ht hB N ω A u M κ hκ hu hbox hhigh
  have hH : 0 ≤ referenceLatticeSourceH2Sq B A :=
    mul_nonneg (referenceLatticeVolume_pos B hB).le (Finset.sum_nonneg fun _ _ => by positivity)
  have hHE : referenceLatticeSourceH2Sq B A ≤ E :=
    le_add_of_nonneg_right (referenceLatticeVolume_pos B hB).le
  have hE : 0 ≤ E := hH.trans hHE
  have h₁ : C₁ * E ≤ (C₁ + C₂ / κ) * E :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE
  have h₂ : (C₂ / κ) * referenceLatticeSourceH2Sq B A ≤ (C₁ + C₂ / κ) * E :=
    mul_le_mul (le_add_of_nonneg_left hC₁) hHE hH (by positivity)
  exact ⟨n * n, fun i => (M i : ℤ), a, hlow.trans h₁, ⟨hR, htrace.trans h₁⟩, h₃.trans h₂⟩

end TiltedIsing.Impl.RG
