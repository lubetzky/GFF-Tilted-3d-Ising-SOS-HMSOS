-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardSymbolOuter
import TiltedIsing.Impl.RG.ReferenceLatticeWardInterchange
import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The nested cutoff limit of the mixed density covariance -/

public section

open Classical Filter Topology MeasureTheory

namespace TiltedIsing.Impl.RG

private theorem referenceLatticeWardFourier_zeroCorrection
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (x : ℝ × ℝ) (d a z : ℂ) (hda : ‖d * a‖ < 1) :
    (∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter B x k *
      (if k = 0 then z else gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k))) =
    (∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter B x k *
      gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k)) + (z - gmt20WardSymbol d a 0) := by
  let Φ k := gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k)
  let e := referenceLatticeWardFourierCharacter B x
  let δ (k : ℤ × ℤ) := if k = 0 then z - gmt20WardSymbol d a 0 else 0
  have hS : Summable (fun k => e k * Φ k) := by
    refine Summable.of_norm_bounded ((referenceLatticeGaussianSample_summable B hB).mul_left
      (‖d‖ * ‖d * a‖ / (1 - ‖d * a‖ ^ 2))) fun k => ?_
    have he : ‖e k‖ = 1 := by simp [e, referenceLatticeWardFourierCharacter, Complex.norm_exp]
    rw [norm_mul, he, one_mul]
    have h := gmt20WardSymbol_norm_le d a hda (referenceLatticePeriodicMomentum B k)
    have hG : ‖referenceLatticeGaussianSample B k‖ =
        Real.exp (-(1 / 4) * ((referenceLatticePeriodicMomentum B k).1 ^ 2 +
          (referenceLatticePeriodicMomentum B k).2 ^ 2)) := by
      rw [referenceLatticeGaussianSample, momentumNorm, Real.sq_sqrt (by positivity),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      congr 1
      ring
    rw [hG]
    exact h
  have hδ : Summable δ := summable_of_ne_finset_zero (s := {0}) fun k hk => by
    simp only [Finset.mem_singleton] at hk
    simp [δ, hk]
  have hδsum : ∑' k, δ k = z - gmt20WardSymbol d a 0 := by
    rw [tsum_eq_single 0 (fun k hk => by simp [δ, hk])]
    simp [δ]
  rw [← hδsum, ← hS.tsum_add hδ]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · subst k
    have hp : referenceLatticePeriodicMomentum B 0 = 0 := by
      simp [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply]
    simp [e, δ, Φ, hp, referenceLatticeWardFourierCharacter, momentumPairing]
  · simp [δ, Φ, hk, e]

/-- The phase at width `ρ` is transported by inverse dilation of period and position. -/
theorem referenceLatticeWardFourierCharacter_dilate_width
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ρ : ℝ) (hρ : 0 < ρ)
    (x : ℝ × ℝ) (k : ℤ × ℤ) :
    referenceLatticeWardFourierCharacter (ρ⁻¹ • B) (ρ⁻¹ • x) k =
      referenceLatticeWardFourierCharacter B x k := by
  unfold referenceLatticeWardFourierCharacter
  rw [referenceLatticePeriodicMomentum_dilate B hB _ (inv_pos.mpr hρ), inv_inv]
  congr 3
  simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp

/-- The finite lattice sum at width `ρ` equals the unit-width sum on the dilated
grid, with the inverse-volume Jacobian. The specified zero transfer is preserved. -/
private theorem referenceLatticeWardFourier_zeroCorrection_width
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ρ : ℝ) (hρ : 0 < ρ)
    (x : ℝ × ℝ) (d a z : ℂ) (hda : ‖d * a‖ < 1) :
    (∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter B x k *
      (if k = 0 then z else gmt20WardSymbol d a (ρ • referenceLatticePeriodicMomentum B k))) =
    (∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter B x k *
      gmt20WardSymbol d a (ρ • referenceLatticePeriodicMomentum B k)) +
        (z - gmt20WardSymbol d a 0) := by
  have hB' : (ρ⁻¹ • B).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hρ.ne')) hB
  have h := referenceLatticeWardFourier_zeroCorrection (ρ⁻¹ • B) hB' (ρ⁻¹ • x) d a z hda
  simpa only [referenceLatticeWardFourierCharacter_dilate_width B hB ρ hρ,
    referenceLatticePeriodicMomentum_dilate B hB _ (inv_pos.mpr hρ), inv_inv] using h

/-- The compact-shape Fourier sum at width `ρ` converges to the inverse Fourier
integral of the Ward symbol at that width. -/
theorem referenceLatticeWardSymbol_grid_tendsto_integral_of_gaussianWidth
    {ι : Type*} {l : Filter ι} (S : ι → Matrix (Fin 2) (Fin 2) ℝ) (t : ι → ℝ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) (hS : ∀ᶠ i in l, S i ∈ K)
    (ht : Tendsto t l atTop) (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ × ℝ) (d a : ℂ)
    (hda : ‖d * a‖ < 1) :
    Tendsto (fun i =>
      let B := t i • S i
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter B x k *
        gmt20WardSymbol d a (ρ • referenceLatticePeriodicMomentum B k)) l
      (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
        ∫ p : ℝ × ℝ, gmt20WardSymbol d a (ρ • p) * Complex.exp
          (Complex.I * (momentumPairing p x : ℂ)))) := by
  let t' i := ρ⁻¹ * t i
  have ht' : Tendsto t' l atTop := ht.const_mul_atTop (inv_pos.mpr hρ)
  have h := referenceLatticeWardSymbol_grid_tendsto_gaussianSeries S t' K hK hdet hS ht'
    (ρ⁻¹ • x) d a hda
  rw [referenceLatticeWardSymbol_gaussianSeries_eq_integral d a hda (ρ⁻¹ • x)] at h
  have hJ : (∫ p : ℝ × ℝ, gmt20WardSymbol d a (ρ • p) * Complex.exp
      (Complex.I * (momentumPairing p x : ℂ))) =
      (ρ : ℂ)⁻¹ ^ 2 * ∫ p : ℝ × ℝ, gmt20WardSymbol d a p * Complex.exp
        (Complex.I * (momentumPairing p (ρ⁻¹ • x) : ℂ)) := by
    let f p := gmt20WardSymbol d a p * Complex.exp
      (Complex.I * (momentumPairing p (ρ⁻¹ • x) : ℂ))
    have he (p : ℝ × ℝ) : momentumPairing (ρ • p) (ρ⁻¹ • x) = momentumPairing p x := by
      simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have hi := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := MeasureTheory.volume) f ρ (hR := hρ.le)
    rw [hdim] at hi
    simpa only [f, he, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow] using hi
  rw [hJ, mul_left_comm]
  refine (h.const_mul ((ρ : ℂ)⁻¹ ^ 2)).congr' ?_
  filter_upwards [hS, ht.eventually_ge_atTop 1] with i hi hti
  let B := t i • S i
  have hB : B.det ≠ 0 := by
    rw [show B = t i • S i from rfl, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (one_pos.trans_le hti).ne') (hdet _ hi)
  have he : t' i • S i = ρ⁻¹ • B := by simp only [t', B, smul_smul]
  dsimp only
  rw [he, referenceLatticeVolume_dilate]
  simp only [referenceLatticeWardFourierCharacter_dilate_width B hB ρ hρ,
    referenceLatticePeriodicMomentum_dilate B hB _ (inv_pos.mpr hρ), inv_inv,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  have hcancel (v : ℂ) : (ρ : ℂ)⁻¹ ^ 2 * ((ρ : ℂ)⁻¹ ^ 2 * v)⁻¹ = v⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero
      (Complex.ofReal_ne_zero.mpr hρ.ne'))), one_mul]
  rw [← mul_assoc, hcancel]

/-- Statement ([`sec:height-covariance`]).
One small-coupling threshold serves every admissible sequence of shapes in the
compact family and areas tending to infinity. The fixed-volume UV limit is taken
at each actual period matrix, with an eventually nonzero vacuum. Along every
such exhaustion these limits converge to the inverse Fourier integral of the
regular physical Gaussian Ward multiplier, including at zero separation. The
Fourier normalization is `(2π)⁻²`. -/
theorem referenceLatticeMixedDensity_nestedLimit_of_gaussianWidth
    (P : GMT20WardTorusParameters) {ρ δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P ρ) (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ g : ℝ, ‖(g : ℂ)‖ < ε →
      let P' := { P with bareQuartic := g }
      ∀ (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (V : ℕ → ℝ),
        (∀ n, S n ∈ K) → (∀ n, 1 ≤ V n) → Tendsto V atTop atTop →
        let B := fun n => Real.sqrt (V n) • S n
        ∀ hB : ∀ n, (B n).det ≠ 0, ∀ (ω : Bool) (x : ℝ × ℝ),
          let d := referenceLatticeWardBubbleScale P' / ((4 * Real.pi : ℝ) : ℂ)
          let a : ℂ := ((P'.bareQuartic * P'.wavefunction.val ^ 2 : ℝ) : ℂ)
          ∃ F : ℕ → ℂ,
            (∀ n, (∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P' χ (B n) (hB n) N 1 ≠ 0) ∧
              Tendsto (fun N => referenceLatticeTwoEdgeCovariance P' χ (B n) (hB n) N false (!ω) ω
                (referenceLatticeWardDualPosition P' x)) atTop (𝓝 (F n))) ∧
            Tendsto F atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
              ∫ p : ℝ × ℝ, gmt20WardSymbol d a (ρ • p) * Complex.exp
                (Complex.I * (momentumPairing p x : ℂ)))) := by
  obtain ⟨r, C, hr, hC, hfix⟩ := referenceLatticeMixedDensity_fixedVolumeLimit_of_gaussianWidth P hP hδ hρ χ K hK hvol
  let ε := min r (4 * Real.pi * P.discriminant.val)
  have hε : 0 < ε := lt_min hr (mul_pos (by positivity) P.discriminant.property)
  refine ⟨ε, hε, fun g hg => ?_⟩
  intro P' S V hS hV hVlim B hB ω x d a
  have hda : ‖d * a‖ < 1 := referenceLatticeWardSymbol_coupling_norm_lt_one P'
    (hg.trans_le (min_le_right _ _))
  have hdet (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : T ∈ K) : T.det ≠ 0 := by
    intro h
    have hvol' := hvol T hT
    simp [referenceLatticeVolume, h] at hvol'
  have hvolB (n : ℕ) : referenceLatticeVolume (B n) = V n := by
    have hT := hvol (S n) (hS n)
    change |(Real.sqrt (V n) • S n).det| = _
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (sq_nonneg _),
      Real.sq_sqrt (zero_le_one.trans (hV n))]
    change V n * referenceLatticeVolume (S n) = _
    rw [hT, mul_one]
  choose z hz hzVac hzFix using fun n =>
    hfix g (hg.trans_le (min_le_left _ _)) (S n) (hS n) (V n) (hV n) (hB n) ω
  let G n := (referenceLatticeVolume (B n) : ℂ)⁻¹ *
    ∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter (B n) x k *
      gmt20WardSymbol d a (ρ • referenceLatticePeriodicMomentum (B n) k)
  let H n := (z n - gmt20WardSymbol d a 0) / (V n : ℂ)
  refine ⟨fun n => G n + H n, fun n => ⟨hzVac n, ?_⟩, ?_⟩
  · have h := hzFix n x
    dsimp only at h
    rw [referenceLatticeWardFourier_zeroCorrection_width (B n) (hB n) ρ (hδ.trans_le hρ) x d a (z n) hda,
      mul_add] at h
    have hEq : (referenceLatticeVolume (B n) : ℂ)⁻¹ * (z n - gmt20WardSymbol d a 0) = H n := by
      rw [hvolB n, mul_comm]
      exact (div_eq_mul_inv _ _).symm
    rw [hEq] at h
    exact h
  · have ht := Real.tendsto_sqrt_atTop.comp hVlim
    have hG := referenceLatticeWardSymbol_grid_tendsto_integral_of_gaussianWidth S (fun n => Real.sqrt (V n))
      K hK hdet (Eventually.of_forall hS) ht ρ (hδ.trans_le hρ) x d a hda
    have hH : Tendsto H atTop (𝓝 0) := referenceLattice_bounded_zeroTransfer_div_volume_tendsto_zero
      (fun n => z n - gmt20WardSymbol d a 0) V (C + ‖gmt20WardSymbol d a 0‖)
      (fun n => (norm_sub_le _ _).trans (add_le_add (hz n) le_rfl)) hVlim
    simpa only [add_zero] using hG.add hH

/-- The general-period mixed-density limit for the unit-width Gaussian. -/
theorem referenceLatticeMixedDensity_nestedLimit
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ‖(P.bareQuartic : ℂ)‖ < ε →
      ∀ (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (V : ℕ → ℝ),
        (∀ n, S n ∈ K) → (∀ n, 1 ≤ V n) → Tendsto V atTop atTop →
        let B := fun n => Real.sqrt (V n) • S n
        ∀ hB : ∀ n, (B n).det ≠ 0, ∀ (ω : Bool) (x : ℝ × ℝ),
          let d := referenceLatticeWardBubbleScale P / ((4 * Real.pi : ℝ) : ℂ)
          let a : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
          ∃ F : ℕ → ℂ,
            (∀ n, (∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P χ (B n) (hB n) N 1 ≠ 0) ∧
              Tendsto (fun N => referenceLatticeTwoEdgeCovariance P χ (B n) (hB n) N false (!ω) ω
                (referenceLatticeWardDualPosition P x)) atTop (𝓝 (F n))) ∧
            Tendsto F atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
              ∫ p : ℝ × ℝ, gmt20WardSymbol d a p * Complex.exp
                (Complex.I * (momentumPairing p x : ℂ)))) := by
  obtain ⟨ε, hε, h⟩ := referenceLatticeMixedDensity_nestedLimit_of_gaussianWidth P
    (referenceLatticeWardHasGaussianWidth_one P hP) zero_lt_one le_rfl χ K hK hvol
  refine ⟨ε, hε, fun hg => ?_⟩
  simpa only [one_smul] using (h P.bareQuartic hg)

end TiltedIsing.Impl.RG
