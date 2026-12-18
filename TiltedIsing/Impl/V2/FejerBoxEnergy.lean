-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.FejerBoxEnergyDefs
import TiltedIsing.Impl.V2.FejerBoxEnergyLog
import TiltedIsing.Impl.V2.FejerBoxEnergyKernel

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.V2

private theorem continuous_fejerBoxMode (ℓ : ℝ) (m : ℤ × ℤ) (d : Bool) :
    Continuous (fejerBoxMode ℓ m d) := by
  have h : Continuous (fejerBoxPhase ℓ m) := by unfold fejerBoxPhase; fun_prop
  cases d
  · exact Real.continuous_cos.comp h
  · exact Real.continuous_sin.comp h

private theorem abs_fejerBoxMode_le (ℓ : ℝ) (m : ℤ × ℤ) (d : Bool) (u : ℝ × ℝ) :
    |fejerBoxMode ℓ m d u| ≤ 1 := by
  cases d
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

private theorem fejerBoxKernel_mul_eq_sum (ℓ : ℝ) (q : ℕ) (u v : ℝ × ℝ) :
    fejerBoxKernel ℓ q (v.1 - u.1) * fejerBoxKernel ℓ q (v.2 - u.2) =
      ℓ⁻¹ ^ 2 * ∑ m ∈ fejerBoxModes q, (fejerBoxWeight q m.1 * fejerBoxWeight q m.2) *
        ∑ d : Bool, fejerBoxMode ℓ m d u * fejerBoxMode ℓ m d v := by
  rw [fejerBoxKernel_mul, fejerBoxModes]
  simp only [Finset.sum_product]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  have h : (k : ℝ) * (2 * Real.pi / ℓ) * (v.1 - u.1) +
      (l : ℝ) * (2 * Real.pi / ℓ) * (v.2 - u.2) =
      fejerBoxPhase ℓ (k, l) v - fejerBoxPhase ℓ (k, l) u := by
    unfold fejerBoxPhase
    dsimp only
    ring
  rw [h, Real.cos_sub]
  simp [Fintype.univ_bool, fejerBoxMode, mul_comm, add_comm]

/-- A logarithmic covariance majorant bounds the total energy of the real Fourier
modes in every frequency square. The constant depends only on the window size.
The logarithmic bound is stated off the diagonal, which has product measure zero. -/
theorem fejerBoxEnergy_le :
    ∀ (ℓ : ℝ), 0 < ℓ → ∃ A : ℝ, 0 < A ∧
      ∀ (C B : ℝ) (φ : ℝ × ℝ → ℝ) (K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ),
        0 ≤ B → Measurable φ → (∀ u, |φ u| ≤ B) →
        (∀ u ∉ fejerBox ℓ, φ u = 0) →
        Measurable (fun p : (fejerBox ℓ ×ˢ fejerBox ℓ) ↦ K p) →
        (∀ u ∈ fejerBox ℓ, ∀ v ∈ fejerBox ℓ, K (u, v) = K (v, u)) →
        (∀ f : ℝ × ℝ → ℝ, Measurable f → (∃ b : ℝ, ∀ u, |f u| ≤ b) →
          (∀ u ∉ fejerBox ℓ, f u = 0) → 0 ≤ fejerBoxForm ℓ K f) →
        (∀ u ∈ fejerBox ℓ, ∀ v ∈ fejerBox ℓ, u ≠ v → |K (u, v)| ≤ C * fejerBoxLog (u - v)) →
        ∀ N : ℕ,
          (∑ m ∈ fejerBoxModes N, ∑ d : Bool,
            fejerBoxForm ℓ K (fun u ↦ φ u * fejerBoxMode ℓ m d u)) ≤
          A * C * B ^ 2 * (1 + Real.log ((N : ℝ) + 1)) := by
  intro ℓ hℓ
  refine ⟨4 * ℓ ^ 4 * (1 + 8 / ℓ), by positivity, ?_⟩
  intro C B φ K hB hφ hφB hφsupport hK _hKsym hPSD hbound N
  let X := ℝ × ℝ
  let S := fejerBox ℓ
  let μ : Measure X := volume.restrict S
  have : IsFiniteMeasure μ := by
    dsimp [μ, S, fejerBox]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  have hS : MeasurableSet S := measurableSet_fejerBox ℓ
  let ρ := μ.prod μ
  have hρ : ρ = volume.restrict (S ×ˢ S) := by
    simp only [ρ, μ, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hC : 0 ≤ C := by
    have h0 : (0 : X) ∈ S := by
      change (0 : ℝ × ℝ) ∈ fejerBox ℓ
      simp only [fejerBox, mem_prod, Prod.fst_zero, Prod.snd_zero, mem_Ioo]
      constructor <;> constructor <;> linarith
    let u : X := (ℓ / 4, 0)
    have hu : u ∈ S := by
      change (ℓ / 4, (0 : ℝ)) ∈ fejerBox ℓ
      simp only [fejerBox, mem_prod, mem_Ioo]
      constructor <;> constructor <;> linarith
    have hne : (0 : X) ≠ u := by
      intro he
      have hcoord : (0 : ℝ) = ℓ / 4 := congrArg Prod.fst he
      linarith
    have hp : 0 < fejerBoxLog ((0 : X) - u) :=
      add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
    exact (mul_nonneg_iff_of_pos_right hp).mp
      ((abs_nonneg _).trans (hbound 0 h0 u hu hne))
  have hae : ∀ᵐ p ∂ρ, p ∈ S ×ˢ S ∧ p.1 ≠ p.2 := by
    have hmem : ∀ᵐ p ∂ρ, p ∈ S ×ˢ S := by
      rw [hρ]
      exact ae_restrict_mem (hS.prod hS)
    have hne : ∀ᵐ p ∂ρ, p.1 ≠ p.2 := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
      have : NullSingletonClass μ := by
        dsimp [μ]
        rw [Measure.volume_eq_prod]
        infer_instance
      exact ae_of_all _ fun u ↦ (μ.ae_ne u).mono fun _ h ↦ Ne.symm h
    exact hmem.and hne
  have haK : AEMeasurable K ρ := by
    rw [hρ]
    exact aemeasurable_restrict_of_measurable_subtype (hS.prod hS) hK
  let base (p : X × X) := φ p.1 * φ p.2 * K p
  have hbaseM : AEStronglyMeasurable base ρ :=
    ((hφ.comp measurable_fst).aemeasurable.mul (hφ.comp measurable_snd).aemeasurable
      |>.mul haK).aestronglyMeasurable
  have hbaseBound (p : X × X) (hp : p ∈ S ×ˢ S) (hne : p.1 ≠ p.2) :
      |base p| ≤ (C * B ^ 2) * fejerBoxLog (p.2 - p.1) := by
    have hk := hbound p.1 hp.1 p.2 hp.2 hne
    rw [← neg_sub p.2 p.1, fejerBoxLog_neg] at hk
    calc
      |base p| = (|φ p.1| * |φ p.2|) * |K p| := by simp [base, abs_mul]
      _ ≤ (B * B) * (C * fejerBoxLog (p.2 - p.1)) :=
        mul_le_mul (mul_le_mul (hφB _) (hφB _) (abs_nonneg _) hB) hk (abs_nonneg _)
          (mul_nonneg hB hB)
      _ = _ := by ring
  have hlogI : Integrable (fun p : X × X ↦ fejerBoxLog (p.2 - p.1)) ρ := by
    refine (integrable_fejerBoxLog hℓ).congr (ae_of_all _ fun p ↦ ?_)
    simpa only [neg_sub] using (fejerBoxLog_neg (p.1 - p.2)).symm
  have hbaseI : Integrable base ρ := by
    refine (hlogI.const_mul (C * B ^ 2)).mono' hbaseM ?_
    exact hae.mono fun p hp ↦ by
      simpa only [Real.norm_eq_abs] using hbaseBound p hp.1 hp.2
  let q := 2 * N + 2
  have hq : 0 < q := by dsimp [q]; omega
  let D (p : X × X) := fejerBoxKernel ℓ q (p.2.1 - p.1.1) *
    fejerBoxKernel ℓ q (p.2.2 - p.1.2)
  have hDnonneg (p : X × X) : 0 ≤ D p := mul_nonneg
    (fejerBoxKernel_nonneg hℓ q _) (fejerBoxKernel_nonneg hℓ q _)
  have hDM : Measurable D := by
    change Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      fejerBoxKernel ℓ q (p.2.1 - p.1.1) * fejerBoxKernel ℓ q (p.2.2 - p.1.2))
    exact (((continuous_fejerBoxKernel ℓ q).comp (by fun_prop)).mul
      ((continuous_fejerBoxKernel ℓ q).comp (by fun_prop))).measurable
  have hDbdd : ∀ᵐ p ∂ρ, ‖D p‖ ≤ (q / ℓ) ^ 2 := by
    refine ae_of_all _ fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hDnonneg p), pow_two]
    exact mul_le_mul (fejerBoxKernel_le hℓ hq _) (fejerBoxKernel_le hℓ hq _)
      (fejerBoxKernel_nonneg hℓ q _) (by positivity)
  let G (m : ℤ × ℤ) (d : Bool) (p : X × X) :=
    base p * (fejerBoxMode ℓ m d p.1 * fejerBoxMode ℓ m d p.2)
  have hGI (m : ℤ × ℤ) (d : Bool) : Integrable (G m d) ρ := by
    apply hbaseI.mul_bdd (c := 1)
    · exact (((continuous_fejerBoxMode ℓ m d).comp continuous_fst).mul
        ((continuous_fejerBoxMode ℓ m d).comp continuous_snd)).measurable.aestronglyMeasurable
    · refine ae_of_all _ fun p ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_fejerBoxMode_le ℓ m d p.1)
        (abs_fejerBoxMode_le ℓ m d p.2) (abs_nonneg _) zero_le_one
  let E (m : ℤ × ℤ) := ∑ d : Bool,
    fejerBoxForm ℓ K (fun u ↦ φ u * fejerBoxMode ℓ m d u)
  have hE (m : ℤ × ℤ) : 0 ≤ E m := by
    apply Finset.sum_nonneg
    intro d _
    refine hPSD _ (hφ.mul (continuous_fejerBoxMode ℓ m d).measurable) ⟨B, ?_⟩ ?_
    · intro u
      rw [abs_mul]
      simpa only [mul_one] using
        mul_le_mul (hφB u) (abs_fejerBoxMode_le ℓ m d u) (abs_nonneg _) hB
    · intro u hu
      simp [hφsupport u hu]
  have hform (m : ℤ × ℤ) (d : Bool) :
      (∫ p, G m d p ∂ρ) =
        fejerBoxForm ℓ K (fun u ↦ φ u * fejerBoxMode ℓ m d u) := by
    rw [integral_prod _ (hGI m d)]
    unfold fejerBoxForm
    apply integral_congr_ae
    filter_upwards with u
    apply integral_congr_ae
    exact ae_of_all _ fun v ↦ by unfold G base; ring
  let W (m : ℤ × ℤ) := fejerBoxWeight q m.1 * fejerBoxWeight q m.2
  let J := ∫ p, base p * D p ∂ρ
  have hJ : J = (ℓ⁻¹) ^ 2 * ∑ m ∈ fejerBoxModes q, W m * E m := by
    have hterm (m : ℤ × ℤ) :
        (∫ p, W m * ∑ d : Bool, G m d p ∂ρ) = W m * E m := by
      rw [integral_const_mul, integral_finsetSum _ (fun d _ ↦ hGI m d)]
      simp_rw [hform, E]
    have htermI (m : ℤ × ℤ) :
        Integrable (fun p ↦ W m * ∑ d : Bool, G m d p) ρ :=
      (integrable_finsetSum _ (fun d _ ↦ hGI m d)).const_mul _
    calc
      J = ∫ p, (ℓ⁻¹) ^ 2 * ∑ m ∈ fejerBoxModes q, W m * ∑ d : Bool, G m d p ∂ρ := by
        apply integral_congr_ae
        refine ae_of_all _ fun p ↦ ?_
        change base p * D p = _
        unfold D
        rw [fejerBoxKernel_mul_eq_sum]
        simp only [G, W, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun m _ ↦ htermI m)]
        simp_rw [hterm]
  have hWeightNonneg (m : ℤ × ℤ) (hm : m ∈ fejerBoxModes q) : 0 ≤ W m := by
    have hm' := Finset.mem_product.mp hm
    exact mul_nonneg (fejerBoxWeight_nonneg hm'.1) (fejerBoxWeight_nonneg hm'.2)
  have hsubset : fejerBoxModes N ⊆ fejerBoxModes q := by
    intro m hm
    simp only [fejerBoxModes, Finset.mem_product, Finset.mem_Icc] at hm ⊢
    dsimp [q]
    omega
  have hfreq : (1 / 4 : ℝ) * (∑ m ∈ fejerBoxModes N, E m) ≤
      ∑ m ∈ fejerBoxModes q, W m * E m := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ m ∈ fejerBoxModes N, W m * E m := by
        apply Finset.sum_le_sum
        intro m hm
        have hm' := Finset.mem_product.mp hm
        exact mul_le_mul_of_nonneg_right (fejerBoxWeight_mul_ge_quarter N hm'.1 hm'.2) (hE m)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset fun m hm _ ↦
        mul_nonneg (hWeightNonneg m hm) (hE m)
  have hfreq' : (∑ m ∈ fejerBoxModes N, E m) ≤ 4 * ℓ ^ 2 * J := by
    have h := hJ
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hℓ.ne')] at h
    linarith
  let L := 1 + Real.log ((N : ℝ) + 1)
  have hL : 1 ≤ L := by
    dsimp [L]
    have hn : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [Real.log_nonneg hn]
  have hDI : Integrable (fun p : X × X ↦ D p * fejerBoxLog (p.2 - p.1)) ρ :=
    hlogI.bdd_mul hDM.aestronglyMeasurable hDbdd
  have hJle : J ≤ (C * B ^ 2) * (ℓ ^ 2 * (L + 8 / ℓ)) := by
    calc
      J ≤ ∫ p, (C * B ^ 2) * (D p * fejerBoxLog (p.2 - p.1)) ∂ρ := by
        refine integral_mono_ae (hbaseI.mul_bdd hDM.aestronglyMeasurable hDbdd)
          (hDI.const_mul _) ?_
        refine hae.mono fun p hp ↦ ?_
        calc
          base p * D p ≤ |base p| * D p :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hDnonneg p)
          _ ≤ ((C * B ^ 2) * fejerBoxLog (p.2 - p.1)) * D p :=
            mul_le_mul_of_nonneg_right (hbaseBound p hp.1 hp.2) (hDnonneg p)
          _ = _ := by ring
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [integral_prod _ hDI]
        calc
          _ ≤ ∫ _ in S, (L + 8 / ℓ) := by
            apply integral_mono hDI.integral_prod_left (integrable_const _)
            intro u
            exact integral_fejerBoxKernel_mul_log_le hℓ N u
          _ = _ := by
            rw [setIntegral_const, volume_real_fejerBox hℓ]
            rfl
  have hlogFinal : L + 8 / ℓ ≤ (1 + 8 / ℓ) * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 8 / ℓ)]
  change (∑ m ∈ fejerBoxModes N, E m) ≤ 4 * ℓ ^ 4 * (1 + 8 / ℓ) * C * B ^ 2 * L
  calc
    _ ≤ 4 * ℓ ^ 2 * J := hfreq'
    _ ≤ 4 * ℓ ^ 2 * ((C * B ^ 2) * (ℓ ^ 2 * (L + 8 / ℓ))) :=
      mul_le_mul_of_nonneg_left hJle (by positivity)
    _ ≤ 4 * ℓ ^ 2 * ((C * B ^ 2) * (ℓ ^ 2 * ((1 + 8 / ℓ) * L))) := by
      gcongr
    _ = _ := by ring

end TiltedIsing.V2
