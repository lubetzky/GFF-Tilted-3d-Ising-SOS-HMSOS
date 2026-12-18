-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralSchurCompression
import TiltedIsing.Impl.RG.ReferenceLatticeChiralSchurMass
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellMeasurability
import Mathlib.Tactic

/-! # The adaptive high-band contraction under the localized cover bounds -/

public section

open MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- The retained sum of high bands is a contraction at the threshold needed
The hypotheses are spatial amplitude and separation
bounds on a finite family of local pieces. -/
theorem referenceLatticeChiralBandMatrix_sum_norm_le_quarter_of_localized
    (χ : ReferenceLatticeProfile) (d : ℕ) :
    ∃ η : ℝ≥0∞, 0 < η ∧ η < ⊤ ∧
      ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
        (N : ℕ) (ω : Bool) (n : ℕ) (M : Fin n → ℕ)
        (A : Fin n → (ℝ × ℝ) → ℂ) (u : Fin n → ℝ≥0∞)
        (near : (ℝ × ℝ) → Finset (Fin n)),
        let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
        let w := fun i => ENNReal.ofReal ((2 : ℝ) ^ (-(M i : ℤ)))
        (∀ i, Measurable (A i)) → (∀ i, IntegrableOn (A i) D) →
        (∀ i, w i * u i ≤ η) → (∀ i y, ‖A i y‖ₑ ≤ u i) →
        (∀ y, ∑ i, w i * ‖A i y‖ₑ ≤ η) → (∀ x, (near x).card ≤ d) →
        (∀ x y i, i ∉ near x → A i y ≠ 0 → ∀ m : ℤ × ℤ,
          1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom B m)) →
        ‖∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ)
          (fun p => referenceLatticeChiralFieldMoment B hB (A i) p 0)‖ ≤ 1 / 4 := by
  classical
  obtain ⟨C, hC, hmass⟩ := referenceLatticeChiralBand_schur_masses_le χ
  let L : ℝ≥0∞ := C * (d + 1 : ℕ) + 1
  have hL : L < ⊤ := by
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hC (by simp), by simp⟩
  have hL₁ : 1 ≤ L := by simp [L]
  let η : ℝ≥0∞ := ENNReal.ofReal ((1 / 4) / L.toReal)
  have hLpos : 0 < L.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hL₁).ne' hL.ne
  have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
  have hηtop : η < ⊤ := ENNReal.ofReal_lt_top
  have hLη : L * η = ENNReal.ofReal (1 / 4) := by
    calc
      L * η = ENNReal.ofReal L.toReal * η := by rw [ENNReal.ofReal_toReal hL.ne]
      _ = _ := by
        dsimp only [η]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hLpos.ne']
  refine ⟨η, hη, hηtop, ?_⟩
  intro B hB N ω n M A u near D w hA hAI hu hAu hweight hdegree hsep
  let μ : Measure (ℝ × ℝ) := volume.restrict D
  let g := fun i => referenceLatticeChiralBandKernel χ B N (M i : ℤ) ω
  let K := fun z : (ℝ × ℝ) × (ℝ × ℝ) => ∑ i, g i (z.2 - z.1) * A i z.2
  let k := fun z : (ℝ × ℝ) × (ℝ × ℝ) => ∑ i, ‖g i (z.2 - z.1)‖ₑ * ‖A i z.2‖ₑ
  let e := referenceLatticeModeEnumeration χ B hB N
  let P := fun j => referenceLatticeChiralPhase B (e j).1
  have hg (i : Fin n) : Continuous (g i) := by
    unfold g referenceLatticeChiralBandKernel
    exact continuous_finsetSum _ fun _ _ =>
      referenceLatticeTorusShellImageKernel_continuous χ B hB _ ω
  have hk : Measurable k := Finset.measurable_sum _ fun i _ =>
    ((hg i).measurable.comp (measurable_snd.sub measurable_fst)).enorm.mul
      ((hA i).comp measurable_snd).enorm
  have hK (z : (ℝ × ℝ) × (ℝ × ℝ)) : ‖K z‖ₑ ≤ k z := by
    simpa only [enorm_mul] using enorm_sum_le (s := Finset.univ)
      (fun i : Fin n => g i (z.2 - z.1) * A i z.2)
  obtain ⟨hr, hc⟩ := hmass B hB N ω n d M A u η near hA hu hAu hweight hdegree hsep
  have hCL : C * (d + 1 : ℕ) ≤ L := le_self_add
  have hC' : C ≤ L := by
    calc
      C = C * 1 := (mul_one _).symm
      _ ≤ C * (d + 1 : ℕ) := by gcongr; exact_mod_cast Nat.succ_pos d
      _ ≤ L := hCL
  have hrow (x : ℝ × ℝ) : (∫⁻ y, k (x, y) ∂μ) ≤ ENNReal.ofReal (1 / 4) :=
    (hr x).trans ((mul_le_mul' hCL (show η ≤ η from le_rfl)).trans_eq hLη)
  have hcol (y : ℝ × ℝ) : (∫⁻ x, k (x, y) ∂μ) ≤ ENNReal.ofReal (1 / 4) :=
    (hc y).trans ((mul_le_mul' hC' (show η ≤ η from le_rfl)).trans_eq hLη)
  have hP (j) : Continuous (P j) := by unfold P referenceLatticeChiralPhase momentumPairing; fun_prop
  have hPn (j) (x : ℝ × ℝ) : ‖P j x‖ = 1 := by
    simp [P, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hI (l : Fin n) (i j) : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      P i z.1 * (g l (z.2 - z.1) * A l z.2) * conj (P j z.2)) (μ.prod μ) := by
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
    have hbase : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => A l z.2) (μ.prod μ) := by
      simpa using (integrable_const (μ := μ) (1 : ℂ)).mul_prod (hAI l)
    let H := fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      P i z.1 * g l (z.2 - z.1) * conj (P j z.2)
    have hH : Continuous H :=
      (((hP i).comp continuous_fst).mul ((hg l).comp
        (continuous_snd.sub continuous_fst))).mul ((hP j).comp continuous_snd).star
    let G := fun q => referenceLatticeMixedCutoffPropagator χ B (M l : ℤ) N ω (e q).1
    let b := (∑ q, ‖G q‖) / referenceLatticeVolume B
    have hbound (z) : ‖H z‖ ≤ b := by
      simp only [H, norm_mul, Complex.norm_conj, hPn, one_mul, mul_one]
      unfold g
      rw [referenceLatticeChiralBandKernel_eq_fourier χ B hB,
        norm_div, Complex.norm_real, Real.norm_of_nonneg (referenceLatticeVolume_pos B hB).le]
      apply div_le_div_of_nonneg_right _ (referenceLatticeVolume_pos B hB).le
      change ‖∑ q, G q * P q (z.2 - z.1)‖ ≤ ∑ q, ‖G q‖
      exact (norm_sum_le _ _).trans (by simp [hPn])
    convert hbase.bdd_mul hH.aestronglyMeasurable (Filter.Eventually.of_forall hbound) using 1
    ext z
    dsimp only [H]
    ring
  have hsplit (i j) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      P i z.1 * K z * conj (P j z.2) =
        ∑ l, P i z.1 * (g l (z.2 - z.1) * A l z.2) * conj (P j z.2) := by
    simp only [K, Finset.mul_sum, Finset.sum_mul]
  refine referenceLatticeChiralCompression_norm_le_of_schur B hB
    (fun j => (e j).1) (fun _ _ h => e.injective (Subtype.ext h))
    K k hk hK _ (by norm_num) _ hrow hcol ?_ ?_
  · intro i j
    change Integrable (fun z => P i z.1 * K z * conj (P j z.2)) (μ.prod μ)
    simp_rw [hsplit]
    exact integrable_finsetSum _ fun l _ => hI l i j
  · intro i j
    change _ = (∫ z, P i z.1 * K z * conj (P j z.2) ∂μ.prod μ) / _
    simp_rw [hsplit, integral_finsetSum _ (fun l _ => hI l i j), Finset.sum_div]
    simp only [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact referenceLatticeChiralBandMatrix_apply_eq_cell_integral χ B hB N ω
      (M l : ℤ) (A l) (hAI l) i j

end TiltedIsing.Impl.RG
