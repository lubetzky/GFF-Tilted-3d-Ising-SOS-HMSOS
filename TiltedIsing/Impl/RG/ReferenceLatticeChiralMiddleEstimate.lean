-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridPieces
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralSourceField
import TiltedIsing.Impl.RG.ReferenceLatticeChiralContraction
import TiltedIsing.Impl.RG.ReferenceLatticeChiralLocalizedTrace
import TiltedIsing.Impl.RG.ReferenceLatticeChiralSchurMass
import Mathlib.Tactic

/-! # Contraction and signed trace for the adaptive split, -/

public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- A capped band contributes no retained matrix at the cap, regardless of
its local Fourier coefficients. -/
theorem referenceLatticeChiralBandMatrix_at_cutoff
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (a : (ℤ × ℤ) → ℂ) :
    referenceLatticeChiralBandMatrix χ B hB N ω (N : ℤ) a = 0 := by
  ext i j
  have he : Finset.Icc ((N : ℤ) + 1) (N : ℤ) = ∅ := by simp
  simp [referenceLatticeChiralBandMatrix, referenceLatticeMixedCutoffPropagator, he]

/-- The middle estimate in the determinant bundle. The bounded box amplitudes
choose the same adaptive cutoffs used in the low and higher trace estimates.
The terms at the UV cap are removed for the Schur and trace calculations. -/
theorem referenceLatticeChiralBand_middle_estimate
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      let n := ⌈t⌉₊
      let δ := t / n
      let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm
      ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ)
        (a : Fin (n * n) → ℝ),
        let F := referenceLatticeChiralSourceField B A
        let P := fun i => referenceLatticeChiralGridPiece S δ (e i) F
        (∀ i, 0 ≤ a i) →
        (∀ i x, x ∈ referenceLatticeChiralGridBox S δ (e i) → ‖F x‖ ≤ a i) →
        ∃ M : Fin (n * n) → ℕ,
          (∀ i, M i ≤ N) ∧ (∀ i, M i < N → (κ * a i) * (2 : ℝ) ^ (-(M i : ℤ)) ≤ 1) ∧
          (∀ i, 0 < M i → (2 : ℝ) ^ M i ≤ 2 * (κ * a i)) ∧
          let R := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ)
            (fun p => referenceLatticeChiralFieldMoment B hB (P i) p 0)
          (‖R‖ ≤ 1 / 4 ∧ ‖(R ^ 2).trace‖ ≤ C * referenceLatticeSourceH2Sq B A) := by
  classical
  obtain ⟨r, hsep⟩ := referenceLatticeChiralGrid_far_separation K hK hdet
  let d := (2 * r + 1) ^ 2
  obtain ⟨η, hη, hηt, hcon⟩ := referenceLatticeChiralBandMatrix_sum_norm_le_quarter_of_localized χ d
  obtain ⟨C, hC, htrace⟩ :=
    referenceLatticeChiralBandMatrix_compact_trace_sq_le_of_localized χ K hK hdet hvol d
  let κ := η.toReal⁻¹
  have hηR : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt.ne
  have hκ : 0 < κ := inv_pos.mpr hηR
  refine ⟨κ, 2 * C, hκ, by positivity, ?_⟩
  intro S hS t ht B n δ e hB N ω A a F P ha hFa
  obtain ⟨hn, hδh, _⟩ := referenceLatticeChiralGrid_width_bounds t ht
  have hδ : 0 < δ := by change 0 < t / (n : ℝ); linarith
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have htδ : t = δ * n := (div_mul_cancel₀ t hnR).symm
  choose M hMN hMactive hMlow using fun i => referenceLatticeChiralBand_exists_adaptive_scale N (κ * a i)
  refine ⟨M, hMN, hMactive, hMlow, ?_⟩
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  let μ : Measure (ℝ × ℝ) := volume.restrict D
  let Q := fun i x => if M i < N then P i x else 0
  let u := fun i => if M i < N then ENNReal.ofReal (a i) else 0
  let w := fun i => ENNReal.ofReal ((2 : ℝ) ^ (-(M i : ℤ)))
  let label := fun x : ℝ × ℝ =>
    let z := referenceLatticeMatrixApply S⁻¹ x
    (⌊z.1 / δ⌋, ⌊z.2 / δ⌋)
  let near := fun l => Finset.univ.filter fun i =>
    e i ∈ referenceLatticeChiralGridNearBoxes n r l
  let R := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ)
    (fun p => referenceLatticeChiralFieldMoment B hB (P i) p 0)
  let R' := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ)
    (fun p => referenceLatticeChiralFieldMoment B hB (Q i) p 0)
  change ‖R‖ ≤ 1 / 4 ∧ ‖(R ^ 2).trace‖ ≤ _
  have hRR : R = R' := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : M i < N
    · simp [Q, hi]
    · have he : M i = N := le_antisymm (hMN i) (le_of_not_gt hi)
      simp [he, referenceLatticeChiralBandMatrix_at_cutoff]
  rw [hRR]
  have hFm : Continuous F := referenceLatticeChiralSourceField_continuous B A
  have hDc : IsCompact (closure D) :=
    (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure
  have hFI : Integrable F μ :=
    (hFm.continuousOn.integrableOn_compact hDc).mono_set subset_closure
  have hFI₂ : Integrable (fun x => ‖F x‖ ^ 2) μ :=
    ((hFm.norm.pow 2).continuousOn.integrableOn_compact hDc).mono_set subset_closure
  have hDa : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet _
  have hbox (i) := referenceLatticeChiralGridBox_measurableSet S δ (e i)
  have hP0 (i x) (hx : x ∉ referenceLatticeChiralGridBox S δ (e i)) : P i x = 0 :=
    Set.indicator_of_notMem hx F
  have hPm (i) : Measurable (P i) := hFm.measurable.indicator (hbox i)
  have hPI (i) : Integrable (P i) μ := hFI.indicator (hbox i)
  have hPI₂ (i) : Integrable (fun x => ‖P i x‖ ^ 2) μ := by
    convert hFI₂.indicator (hbox i) using 1
    ext x
    by_cases hx : x ∈ referenceLatticeChiralGridBox S δ (e i) <;>
      simp [P, referenceLatticeChiralGridPiece, Set.indicator_apply, hx]
  have hQm (i) : Measurable (Q i) := by
    by_cases hi : M i < N
    · simpa [Q, hi] using hPm i
    · simpa [Q, hi] using (measurable_const (a := (0 : ℂ)) :
        Measurable (fun _ : ℝ × ℝ => (0 : ℂ)))
  have hQI (i) : Integrable (Q i) μ := by
    by_cases hi : M i < N
    · simpa [Q, hi] using hPI i
    · simp [Q, hi]
  have hQI₂ (i) : Integrable (fun x => ‖Q i x‖ ^ 2) μ := by
    by_cases hi : M i < N
    · simpa [Q, hi] using hPI₂ i
    · simp [Q, hi]
  have hQu (i x) : ‖Q i x‖ₑ ≤ u i := by
    by_cases hi : M i < N
    · by_cases hx : x ∈ referenceLatticeChiralGridBox S δ (e i)
      · simpa [Q, u, hi, P, referenceLatticeChiralGridPiece, Set.indicator_of_mem hx,
          ← ofReal_norm] using ENNReal.ofReal_le_ofReal (hFa i x hx)
      · simp [Q, u, hi, hP0 i x hx]
    · simp [Q, u, hi]
  have hu (i) (hi : M i < N) : w i * ENNReal.ofReal (a i) ≤ η := by
    have h := hMactive i hi
    have hreal : a i * (2 : ℝ) ^ (-(M i : ℤ)) ≤ η.toReal := by
      have h' : η.toReal⁻¹ * (a i * (2 : ℝ) ^ (-(M i : ℤ))) ≤ 1 := by
        simpa only [κ, mul_assoc] using h
      simpa only [mul_one] using (inv_mul_le_iff₀ hηR).mp h' 
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal hηt.ne)
  have hwu (i) : w i * u i ≤ η := by
    by_cases hi : M i < N
    · simpa [u, hi] using hu i hi
    · simp [u, hi]
  have hw (x) : (∑ i, w i * ‖Q i x‖ₑ) ≤ η :=
    referenceLatticeChiralGridPiece_weighted_enorm_sum_le S δ hδ e.toEmbedding F
      (fun i => M i < N) w (fun i => ENNReal.ofReal (a i)) η
      (fun i y hy => by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hFa i y hy)) hu x
  have hd (l) : (near l).card ≤ d := by
    refine le_trans ?_ (referenceLatticeChiralGridNearBoxes_card_le n r l)
    exact Finset.card_le_card_of_injOn e (fun i hi => (Finset.mem_filter.mp hi).2) e.injective.injOn
  have hQbox (i y) (hy : Q i y ≠ 0) : y ∈ referenceLatticeChiralGridBox S δ (e i) := by
    by_contra hnmem
    exact hy (by simp [Q, hP0 i y hnmem])
  have hs (x y i) (hi : i ∉ near (label x)) (hy : Q i y ≠ 0) (m : ℤ × ℤ) :
      1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom B m) := by
    have hh := hsep S hS n hn δ hδh x y (e i)
      (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hQbox i y hy) m
    simpa only [B, ← htδ] using hh
  refine ⟨hcon B hB N ω _ M Q u (fun x => near (label x)) hQm hQI hwu hQu hw
    (fun x => hd (label x)) hs, ?_⟩
  let np := fun i => near (referenceLatticeChiralGridLabel (e i))
  have hsym (i j) : j ∈ np i ↔ i ∈ np j := by
    simp only [np, near, Finset.mem_filter, Finset.mem_univ, true_and]
    exact referenceLatticeChiralGridNearBoxes_symm n r hn (e i) (e j)
  have hsfar (i j) (hj : j ∉ np i) (x y) (hy : Q i y ≠ 0) (hx : Q j x ≠ 0)
      (m : ℤ × ℤ) : 1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom B m) := by
    have hn' : i ∉ np j := mt (hsym i j).mpr hj
    have he : label x = referenceLatticeChiralGridLabel (e j) := by
      obtain ⟨h₁, h₂⟩ := (referenceLatticeChiralGridBox_mem_iff S δ hδ (e j) x).mp (hQbox j x hx)
      exact Prod.ext h₁ h₂
    exact hs x y i (by rwa [he]) hy m
  have hpNorm (i x) : ‖Q i x‖ ≤ ‖P i x‖ := by by_cases hi : M i < N <;> simp [Q, hi]
  have hsquare (x) (hx : x ∈ D) : (∑ i, ‖P i x‖ ^ 2) = ‖F x‖ ^ 2 :=
    referenceLatticeChiralGridPiece_sum_apply S (hdet S hS) t δ hδ htδ hB e F
      (fun z => ‖z‖ ^ 2) (by simp) x hx
  have hsum (x) (hx : x ∈ D) : (∑ i, ‖P i x‖) = ‖F x‖ :=
    referenceLatticeChiralGridPiece_sum_apply S (hdet S hS) t δ hδ htδ hB e F norm (by simp) x hx
  have hQE (x) (hx : x ∈ D) : (∑ i, ‖Q i x‖) ^ 2 ≤ ‖F x‖ ^ 2 := by
    rw [← hsum x hx]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_le_sum fun i _ => hpNorm i x) _
  have hsumI : Integrable (fun x => (∑ i, ‖Q i x‖) ^ 2) μ := by
    apply hFI₂.mono'
    · exact ((Finset.measurable_sum _ fun i _ => (hQm i).norm).pow_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hDa] with x hx
      exact (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hQE x hx)
  have hE₂ := integral_mono_ae hsumI hFI₂ (by
    filter_upwards [ae_restrict_mem hDa] with x hx using hQE x hx)
  have hE₁ : (∑ i, ∫ x, ‖Q i x‖ ^ 2 ∂μ) ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hQI₂ i)]
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hQI₂ i)) hFI₂
    filter_upwards [ae_restrict_mem hDa] with x hx
    rw [← hsquare x hx]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hpNorm i x) _
  have htr := htrace S hS t ht hB N ω _ M Q np hQm hQI hQI₂ hsumI hsym
    (fun i => hd (referenceLatticeChiralGridLabel (e i))) hsfar
  change ‖(R' ^ 2).trace‖ ≤ _ at htr ⊢
  have hH := referenceLatticeChiralSourceField_integral_norm_sq_le_H2 B hB A
  have hH' : (∫ x, ‖F x‖ ^ 2 ∂μ) ≤ referenceLatticeSourceH2Sq B A := hH
  calc
    _ ≤ C * ((∑ i, ∫ x, ‖Q i x‖ ^ 2 ∂μ) + ∫ x, (∑ i, ‖Q i x‖) ^ 2 ∂μ) := htr
    _ ≤ C * (referenceLatticeSourceH2Sq B A + referenceLatticeSourceH2Sq B A) :=
      mul_le_mul_of_nonneg_left (add_le_add (hE₁.trans hH') (hE₂.trans hH')) hC
    _ = _ := by ring

end TiltedIsing.Impl.RG
