-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeUnfold
public import TiltedIsing.Impl.KSW.KSWSliceInt
public import TiltedIsing.Impl.KSW.KSWLocalizeDefs
public import TiltedIsing.Impl.KSW.KSWWellShapedAPI

/-! # KSW Lemma 6.3, S2: the bulk identity

`∑_{i,j<N} (cell mean of log P(chart(n E⁻¹ (r,s))))` over the rectangular grid
`((c₁+i)/n, (c₂+j)/n)`, with cell half-width `1/n`, equals `(det E)² · 2 bulk P`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix MeasureTheory
open scoped Classical Matrix

noncomputable section

/-- The scaled linear map `F = n E⁻¹` applied to `(r,s)`. -/
def kswF (E : PeriodMatrix) (n : ℕ) (v : ℝ × ℝ) : I2 → ℝ :=
  (n : ℝ) • ((realPeriod E)⁻¹ *ᵥ ![v.1, v.2])

/-- The real matrix `n E⁻¹`. -/
def kswFMat (E : PeriodMatrix) (n : ℕ) : Matrix I2 I2 ℝ := (n : ℝ) • (realPeriod E)⁻¹

theorem kswF_eq (E : PeriodMatrix) (n : ℕ) (v : ℝ × ℝ) :
    kswF E n v = kswFMat E n *ᵥ ![v.1, v.2] := by
  simp [kswF, kswFMat, Matrix.smul_mulVec]

theorem kswFMat_decomp (E : PeriodMatrix) (n : ℕ) (r s : ℝ) :
    kswFMat E n *ᵥ ![r, s] =
      r • (kswFMat E n *ᵥ ![1, 0]) + s • (kswFMat E n *ᵥ ![0, 1]) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem kswFMat_period {E : PeriodMatrix} (hE : 0 < E.det) {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    kswFMat E n *ᵥ ![(a : ℝ) * ((E.det : ℝ) * (1 / (n : ℝ))), (b : ℝ) * ((E.det : ℝ) * (1 / (n : ℝ)))] =
      kswLat (E.adjugate *ᵥ ![a, b]) := by
  have hd : (E.det : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i
  fin_cases i <;>
  · simp [kswFMat, kswRealPeriod_inv hE, kswAdj, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      kswLat, Matrix.adjugate_fin_two]
    field_simp

/-- Linear change of variables on `I2 → ℝ`. -/
theorem ksw_linear_cov (A : Matrix I2 I2 ℝ) (hA : A.det ≠ 0) (h : (I2 → ℝ) → ℝ) :
    ∫ w, h (A *ᵥ w) = |A.det⁻¹| * ∫ x, h x := by
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  have hinj : Function.Injective (fun w : I2 → ℝ => A *ᵥ w) :=
    Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA))
  have hcont : Continuous (fun w : I2 → ℝ => A *ᵥ w) :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hemb := hcont.measurableEmbedding hinj
  have hfun : (⇑(Matrix.toLin' A) : (I2 → ℝ) → (I2 → ℝ)) = fun w => A *ᵥ w := by
    ext w; simp [Matrix.toLin'_apply]
  rw [hfun] at hmap
  rw [← hemb.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem ksw_E_FMat {E : PeriodMatrix} (hE : 0 < E.det) (n : ℕ) (w : I2 → ℝ) :
    realPeriod E *ᵥ (kswFMat E n *ᵥ w) = (n : ℝ) • w := by
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  rw [Matrix.mulVec_mulVec, kswFMat, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hdet,
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem ksw_det_FMat {E : PeriodMatrix} (hE : 0 < E.det) (n : ℕ) :
    (kswFMat E n).det = (n : ℝ) ^ 2 * (E.det : ℝ)⁻¹ := by
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  have h1 : (realPeriod E)⁻¹.det * (E.det : ℝ) = 1 := by
    have := congrArg Matrix.det (Matrix.nonsing_inv_mul _ hdet)
    rwa [Matrix.det_mul, kswRealPeriod_det, Matrix.det_one] at this
  have h2 : (realPeriod E)⁻¹.det = (E.det : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [kswFMat, Matrix.det_smul, h2]; simp

theorem ksw_scalar_iff {n : ℕ} (hn : (0 : ℝ) < n) (N x cc : ℝ) :
    x ∈ Set.Ioc (cc / n) (cc / n + N * (1 / (n : ℝ))) ↔
      (n : ℝ) * x - cc ∈ Set.Ioc (0 : ℝ) N := by
  have e : cc / n + N * (1 / (n : ℝ)) = (cc + N) / n := by field_simp
  rw [e, Set.mem_Ioc, Set.mem_Ioc, div_lt_iff₀ hn, le_div_iff₀ hn]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

theorem ksw_unitBox_integral_eq_Icc (f : (I2 → ℝ) → ℝ) :
    ∫ x in kswUnitBox, f x = ∫ x in Set.Icc (0 : I2 → ℝ) 1, f x := by
  have h1 : kswUnitBox = Set.pi Set.univ (fun i : I2 => Set.Ioc ((0 : I2 → ℝ) i) ((1 : I2 → ℝ) i)) := by
    ext x; simp [kswUnitBox]
  rw [h1]
  exact setIntegral_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc (f := (0 : I2 → ℝ)) (g := 1))

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem ksw_cast_natAbs {E : PeriodMatrix} (hE : 0 < E.det) :
    ((E.det.natAbs : ℕ) : ℝ) = (E.det : ℝ) := by
  rw [← Int.cast_natCast]
  exact congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hE.le)

/-- The model plane: `r u + s v` with `u = F e₁`, `v = F e₂` is uniformly independent. -/
theorem ksw_kswFMat_lower {E : PeriodMatrix} (hE : 0 < E.det) {n : ℕ} (hn : 0 < n) :
    ∃ l : ℝ, 0 < l ∧ ∀ z : ℝ × ℝ,
      l * ‖z‖ ≤ ‖z.1 • (kswFMat E n *ᵥ ![1, 0]) + z.2 • (kswFMat E n *ᵥ ![0, 1])‖ := by
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let Φ : (ℝ × ℝ) →ₗ[ℝ] (I2 → ℝ) :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (kswFMat E n *ᵥ ![1, 0]) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (kswFMat E n *ᵥ ![0, 1])
  have hΦ : ∀ z : ℝ × ℝ, Φ z = kswFMat E n *ᵥ ![z.1, z.2] := by
    intro z
    rw [kswFMat_decomp]
    simp [Φ]
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    rw [hΦ] at hz
    have h1 : (realPeriod E) *ᵥ (kswFMat E n *ᵥ ![z.1, z.2]) = 0 := by rw [hz]; simp
    rw [Matrix.mulVec_mulVec, kswFMat, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hdet,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have h2 : ![z.1, z.2] = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact absurd h hn'
      · exact h
    have a1 := congrFun h2 0
    have a2 := congrFun h2 1
    simp at a1 a2
    exact Prod.ext a1 a2
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith Φ hker
  refine ⟨(K : ℝ)⁻¹, by positivity, fun z => ?_⟩
  have := hanti.le_mul_dist z 0
  simp only [dist_zero_right, map_zero] at this
  have h3 : ‖z‖ ≤ K * ‖Φ z‖ := this
  have hz : Φ z = z.1 • (kswFMat E n *ᵥ ![1, 0]) + z.2 • (kswFMat E n *ᵥ ![0, 1]) := by
    simp [Φ]
  rw [← hz]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [inv_mul_le_iff₀ hKpos]
  exact h3

theorem ksw_loc_bulk (hS : KSWHyp P zeros H) {E : PeriodMatrix} (hE : 0 < E.det) {n : ℕ}
    (hn : 0 < n) (c : ℝ × ℝ) :
    ∑ i : Fin E.det.natAbs, ∑ j : Fin E.det.natAbs,
        kswCellAvg2 (fun r s => Real.log (P (torusChart (kswF E n (r, s)))))
          ((c.1 + i) / n) ((c.2 + j) / n) (1 / (n : ℝ))
      = (E.det : ℝ) ^ 2 * (2 * bulk P) := by
  have hNR := ksw_cast_natAbs hE
  have hNpos : 0 < E.det.natAbs := Int.natAbs_pos.mpr hE.ne'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  set f : (I2 → ℝ) → ℝ := fun x => Real.log ((P ∘ torusChart) x) with hf
  set g : ℝ → ℝ → ℝ := fun r s => f (kswFMat E n *ᵥ ![r, s]) with hg
  have hgF : (fun r s => Real.log (P (torusChart (kswF E n (r, s))))) = g := by
    funext r s; simp [hg, hf, kswF_eq]
  rw [hgF]
  set T : ℝ := (E.det : ℝ) * (1 / (n : ℝ)) with hT
  have hTN : T = (E.det.natAbs : ℝ) * (1 / (n : ℝ)) := by rw [hNR]
  have hfper : ∀ x k, f (x + kswLat k) = f x := fun x k => by
    simp only [hf]; rw [ksw_chart_periodic]
  -- periodicity
  have hg1 : ∀ y', Function.Periodic (fun x' => g x' y') T := by
    intro y' x'
    have e : (![x' + T, y'] : I2 → ℝ) = ![x', y'] +
        ![((1 : ℤ) : ℝ) * T, ((0 : ℤ) : ℝ) * T] := by
      ext i; fin_cases i <;> simp
    simp only [hg]
    rw [e, Matrix.mulVec_add, hT, kswFMat_period hE hn 1 0, hfper]
  have hg2 : ∀ x', Function.Periodic (g x') T := by
    intro x' y'
    have e : (![x', y' + T] : I2 → ℝ) = ![x', y'] +
        ![((0 : ℤ) : ℝ) * T, ((1 : ℤ) : ℝ) * T] := by
      ext i; fin_cases i <;> simp
    simp only [hg]
    rw [e, Matrix.mulVec_add, hT, kswFMat_period hE hn 0 1, hfper]
  -- integrability
  have hI2 : ∀ x' a b, IntervalIntegrable (g x') MeasureTheory.volume a b := by
    intro x' a b
    have hv : (kswFMat E n *ᵥ ![0, 1] : I2 → ℝ) ≠ 0 := by
      intro h0
      obtain ⟨l, hl, hlow⟩ := ksw_kswFMat_lower hE hn
      have h0' : kswFMat E n *ᵥ ![0, 1] = 0 := h0
      have := hlow (0, 1)
      simp only [h0', smul_zero, add_zero] at this
      norm_num at this
      linarith
    have := hS.log_slice_intervalIntegrable (kswFMat E n *ᵥ ![x', 0]) (kswFMat E n *ᵥ ![0, 1]) hv a b
    refine this.congr (fun s _ => ?_)
    simp only [hg, hf]
    have e : kswFMat E n *ᵥ ![x', s] =
        kswFMat E n *ᵥ ![x', 0] + s • (kswFMat E n *ᵥ ![0, 1]) := by
      rw [kswFMat_decomp E n x' s, kswFMat_decomp E n x' 0]; simp
    rw [e]
  have hloc : LocallyIntegrable (fun z : ℝ × ℝ => g z.1 z.2) MeasureTheory.volume := by
    obtain ⟨l, hl, hlow⟩ := ksw_kswFMat_lower hE hn
    have := hS.log_plane_locallyIntegrable 0 (kswFMat E n *ᵥ ![1, 0])
      (kswFMat E n *ᵥ ![0, 1]) hl hlow
    have e : (fun z : ℝ × ℝ => g z.1 z.2) = fun z : ℝ × ℝ => Real.log ((P ∘ torusChart)
        (0 + (z.1 • (kswFMat E n *ᵥ ![1, 0]) + z.2 • (kswFMat E n *ᵥ ![0, 1])))) := by
      funext z; simp only [hg, hf]; rw [kswFMat_decomp, zero_add]
    rw [e]; exact this
  have hK : ∀ c d a b, IntervalIntegrable (fun x' => ∫ v in c..d, g x' v)
      MeasureTheory.volume a b :=
    fun c d a b => ksw_inner_intervalIntegrable hloc c d a b
  have key := ksw_sum_cellAvg2_periodic (g := g) (x0 := c.1 / n) (y0 := c.2 / n)
    (h := 1 / (n : ℝ)) (T1 := T) (T2 := T) (N1 := E.det.natAbs) (N2 := E.det.natAbs)
    hNpos hNpos hh hTN hTN hg2 hg1 hI2 hK
  simp only [Finset.sum_range, mul_one_div, ← add_div] at key
  rw [key]
  have hTpos : 0 < T := by
    have : (0 : ℝ) < E.det := by exact_mod_cast hE
    rw [hT]; positivity
  set cv : I2 → ℝ := ![c.1, c.2] with hcv
  -- the iterated integral as an integral over the skew box
  have hI : ∫ x' in c.1 / n..c.1 / n + T, ∫ v in c.2 / n..c.2 / n + T, g x' v =
      ((E.det : ℝ) / (n : ℝ) ^ 2) * ((E.det : ℝ) * ∫ x in Set.Icc (0 : I2 → ℝ) 1, f x) := by
    have a1 : c.1 / n ≤ c.1 / n + T := by linarith
    have a2 : c.2 / n ≤ c.2 / n + T := by linarith
    simp only [intervalIntegral.integral_of_le a1, intervalIntegral.integral_of_le a2]
    have hint : IntegrableOn (fun z : ℝ × ℝ => g z.1 z.2)
        (Set.Ioc (c.1 / n) (c.1 / n + T) ×ˢ Set.Ioc (c.2 / n) (c.2 / n + T))
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (hloc.integrableOn_isCompact
        ((isCompact_Icc (a := c.1 / n) (b := c.1 / n + T)).prod
          (isCompact_Icc (a := c.2 / n) (b := c.2 / n + T)))).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [← setIntegral_prod (fun z : ℝ × ℝ => g z.1 z.2) hint,
      ← MeasureTheory.Measure.volume_eq_prod]
    have hSm : MeasurableSet (Set.Ioc (c.1 / n) (c.1 / n + T) ×ˢ Set.Ioc (c.2 / n) (c.2 / n + T)) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    set e : (I2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow with he
    rw [← (MeasureTheory.volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      e.measurableEmbedding (fun z : ℝ × ℝ => g z.1 z.2)]
    rw [← integral_indicator (e.measurable hSm)]
    have hpt : ∀ w : I2 → ℝ,
        (e ⁻¹' (Set.Ioc (c.1 / n) (c.1 / n + T) ×ˢ Set.Ioc (c.2 / n) (c.2 / n + T))).indicator
          (fun w => g (e w).1 (e w).2) w =
          ((kswPara E cv).indicator f) (kswFMat E n *ᵥ w) := by
      intro w
      have hw : (![w 0, w 1] : I2 → ℝ) = w := by ext i; fin_cases i <;> rfl
      have hiff : (e w ∈ Set.Ioc (c.1 / n) (c.1 / n + T) ×ˢ Set.Ioc (c.2 / n) (c.2 / n + T)) ↔
          kswFMat E n *ᵥ w ∈ kswPara E cv := by
        have h0 : ∀ i, (realPeriod E *ᵥ (kswFMat E n *ᵥ w)) i = (n : ℝ) * w i := by
          intro i; rw [ksw_E_FMat hE]; simp
        simp only [kswPara, Set.mem_setOf_eq, Fin.forall_fin_two, Set.mem_prod, h0]
        exact and_congr (ksw_scalar_iff hn' (E.det : ℝ) (w 0) c.1)
          (ksw_scalar_iff hn' (E.det : ℝ) (w 1) c.2)
      by_cases hmem : e w ∈ Set.Ioc (c.1 / n) (c.1 / n + T) ×ˢ Set.Ioc (c.2 / n) (c.2 / n + T)
      · have hmem2 := hiff.1 hmem
        rw [Set.indicator_of_mem (by exact hmem), Set.indicator_of_mem hmem2]
        simp only [hg, hf, he]
        rw [show (MeasurableEquiv.finTwoArrow w).1 = w 0 from rfl,
          show (MeasurableEquiv.finTwoArrow w).2 = w 1 from rfl, hw]
      · have hmem2 : kswFMat E n *ᵥ w ∉ kswPara E cv := fun h => hmem (hiff.2 h)
        rw [Set.indicator_of_notMem (by exact hmem), Set.indicator_of_notMem hmem2]
    rw [show (fun w => (e ⁻¹' (Set.Ioc (c.1 / n) (c.1 / n + T) ×ˢ Set.Ioc (c.2 / n) (c.2 / n + T))).indicator
          (fun w => g (e w).1 (e w).2) w) = fun w => ((kswPara E cv).indicator f) (kswFMat E n *ᵥ w)
      from funext hpt]
    have hdetM : (kswFMat E n).det ≠ 0 := by
      rw [ksw_det_FMat hE]
      have : (0 : ℝ) < E.det := by exact_mod_cast hE
      positivity
    rw [ksw_linear_cov _ hdetM, integral_indicator (ksw_para_measurable E cv),
      ksw_unfold hE cv hfper hS.log_locallyIntegrable, ksw_unitBox_integral_eq_Icc]
    have : |(kswFMat E n).det⁻¹| = (E.det : ℝ) / (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < E.det := by exact_mod_cast hE
      rw [ksw_det_FMat hE, mul_inv, inv_inv, abs_of_pos (by positivity)]
      field_simp
    rw [this]
  rw [hI]
  have hbulk : 2 * bulk P = ∫ x in Set.Icc (0 : I2 → ℝ) 1, f x := by
    have : bulk P = (1 / 2) * ∫ x in Set.Icc (0 : I2 → ℝ) 1, f x := rfl
    rw [this]; ring
  rw [hbulk]
  field_simp

end

end TiltedIsing.KSWDraft

