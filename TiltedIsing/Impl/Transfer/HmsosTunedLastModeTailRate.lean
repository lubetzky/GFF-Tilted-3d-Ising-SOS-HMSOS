-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalRooted
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import Mathlib.Tactic

/-! # Temperature gain from the size of a first-step input tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter
open scoped Classical ENNReal

private noncomputable def halfThinRate {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) : RGAdmissible Ξ :=
  { F with
    c₀ := F.c₀ / 2
    c₀_pos := half_pos F.c₀_pos
    fatSize_lower := fun β hβ =>
      (mul_le_mul_of_nonneg_right (half_le_self F.c₀_pos.le) (Real.sqrt_nonneg β)).trans
        (F.fatSize_lower β hβ)
    planar_thin_envelope := fun β hβ ξ hξ P => (F.planar_thin_envelope β hβ ξ hξ P).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [F.c₀_pos]) (Real.rpow_nonneg (F.beta_positive β hβ).le _))
        (Nat.cast_nonneg _)))
    torus_thin_envelope := fun β hβ ξ hξ T hT P => (F.torus_thin_envelope β hβ ξ hξ T hT P).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [F.c₀_pos]) (Real.rpow_nonneg (F.beta_positive β hβ).le _))
        (Nat.cast_nonneg _))) }

/-- A fixed cap on the number of input pairs charged at each vertex permits a
temperature weight on both labels. The thin envelope spends half its size
decay. For a fat label the pressure reserve and its minimum size
`F.c₀ * √β` pay the capped cost. After summing over connected trees the
spatial row norm and the cap are fixed before temperature (the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_cappedInputSize_patternSeries_rate
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K p G : ℝ) (hK : 0 ≤ K) (hp : 0 < p) (hG : 0 < G) (m : ℕ) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ F.betaRange) (ξ : Ξ), ξ ∈ F.parameterRange →
      ∀ (A : FirstTreeCanonicalInput → ℝ≥0∞),
        (∀ P, A (P, false) ≤ firstTreeThinPatternActivity F β K P) →
        (∀ P, A (P, true) ≤ firstTreeFatPatternActivity F β ξ p P) →
      ∀ (k : HexVertex → HexVertex → ℝ≥0∞), (∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) →
      ∀ x,
        firstTreePatternSeries
          (fun P : FirstTreeCanonicalInput =>
            (rgPlanarPatternSupportFinset P.1).image firstTreePatchVertexEquiv)
          (fun P => ENNReal.ofReal (Real.exp
            (F.c₀ / 2 * Real.rpow β (2 / 5) * ((min m (rgPlanarPatternSize P.1) : ℕ) : ℝ))) * A P)
          k x ≤ ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5))) := by
  let F' := halfThinRate F
  obtain ⟨B, b, hB, hb, hseries⟩ :=
    planarVacuum_patternSeries_rate_uniform F' K (p / 2) (half_pos hp) G hG
  have hlarge : ∀ᶠ β : ℝ in atTop,
      2 * (m : ℝ) / p ≤ Real.rpow β (1 / 10 : ℝ) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10))) _
  refine ⟨B, b, hB, hb, ?_⟩
  filter_upwards [hseries, hlarge] with β hBβ hlarge
  intro hβ ξ hξ A ht hf k hk x
  let w (P : RGPlanarPattern) :=
    Real.exp (F.c₀ / 2 * Real.rpow β (2 / 5) * ((min m (rgPlanarPatternSize P) : ℕ) : ℝ))
  have hβpos := F.beta_positive β hβ
  refine (firstTreeCanonicalPatternSeries_le (fun P => ENNReal.ofReal (w P.1) * A P)
    F' β K ξ (p / 2) ?_ ?_ k x).trans (hBβ hβ ξ hξ k hk x)
  · intro P
    refine (mul_le_mul_right (ht P) _).trans ?_
    have hmin : ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) ≤ rgPlanarPatternSize P :=
      Nat.cast_le.mpr (min_le_right _ _)
    have hthin (H : RGAdmissible Ξ) :
        firstTreeThinPatternActivity H β K P =
          ENNReal.ofReal (Real.exp (-H.c₀ * Real.rpow β (2 / 5) * (rgPlanarPatternSize P : ℝ)) *
            K ^ (2 * rgPlanarPatternSize P)) := by
      unfold firstTreeThinPatternActivity rgFermionThinRate
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
      congr 2
      push_cast
      ring
    rw [hthin F, hthin F', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (pow_nonneg hK _)
    let ν := Real.rpow β (2 / 5)
    change F.c₀ / 2 * ν * ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) +
      -F.c₀ * ν * (rgPlanarPatternSize P : ℝ) ≤
      -(F.c₀ / 2) * ν * (rgPlanarPatternSize P : ℝ)
    have h : F.c₀ / 2 * ν * ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) ≤
        F.c₀ / 2 * ν * (rgPlanarPatternSize P : ℝ) :=
      mul_le_mul_of_nonneg_left hmin
        (mul_nonneg (half_pos F.c₀_pos).le (Real.rpow_nonneg hβpos.le _))
    calc
      _ ≤ F.c₀ / 2 * ν * (rgPlanarPatternSize P : ℝ) + -F.c₀ * ν * (rgPlanarPatternSize P : ℝ) :=
        add_le_add h le_rfl
      _ = _ := by ring
  · intro P
    refine (mul_le_mul_right (hf P) _).trans ?_
    by_cases hfat : F.planarFat β ξ P
    · have hfat' : F'.planarFat β ξ P := hfat
      rw [firstTreeFatPatternActivity, ite_eq_left hfat, firstTreeFatPatternActivity, ite_eq_left hfat',
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hsize := (F.fatSize_lower β hβ).trans (F.planar_fat_size β hβ ξ hξ P hfat)
      have hmin : ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) ≤ m :=
        Nat.cast_le.mpr (min_le_left _ _)
      have hdiv := (div_le_iff₀ hp).mp hlarge
      have hpow : Real.rpow β (2 / 5) * Real.rpow β (1 / 10) = Real.sqrt β := by
        change β ^ (2 / 5 : ℝ) * β ^ (1 / 10 : ℝ) = Real.sqrt β
        rw [← Real.rpow_add hβpos, Real.sqrt_eq_rpow]
        norm_num
      have hcharge : (F.c₀ / 2 * Real.rpow β (2 / 5)) *
          ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) ≤ p / 4 * (rgPlanarPatternSize P : ℝ) := calc
        _ ≤ (F.c₀ / 2 * Real.rpow β (2 / 5)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hmin
            (mul_nonneg (half_pos F.c₀_pos).le (Real.rpow_nonneg hβpos.le (2 / 5 : ℝ)))
        _ = (F.c₀ / 4 * Real.rpow β (2 / 5)) * (2 * (m : ℝ)) := by ring
        _ ≤ (F.c₀ / 4 * Real.rpow β (2 / 5)) * (Real.rpow β (1 / 10) * p) :=
          mul_le_mul_of_nonneg_left hdiv
            (mul_nonneg (by positivity [F.c₀_pos]) (Real.rpow_nonneg hβpos.le (2 / 5 : ℝ)))
        _ = p / 4 * (F.c₀ * Real.sqrt β) := by
          rw [← hpow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
      change _ + _ ≤ _
      linarith only [hcharge]
    · simp [firstTreeFatPatternActivity, hfat]

/-- Capping the size of every input at `m` still charges at least `m`
pairs on a tuple whose total size is at least `m`. -/
theorem lastMode_le_sum_cappedInputSize {I : Type*} [Fintype I]
    (size : I → ℕ) {m : ℕ} (hm : m ≤ ∑ i, size i) :
    m ≤ ∑ i, min m (size i) := by
  classical
  by_cases h : ∃ i, m ≤ size i
  · obtain ⟨i, hi⟩ := h
    calc
      m = min m (size i) := (min_eq_left hi).symm
      _ ≤ ∑ j, min m (size j) :=
        Finset.single_le_sum (f := fun j => min m (size j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · have he (i : I) : min m (size i) = size i :=
      min_eq_right (le_of_not_ge (fun hi => h ⟨i, hi⟩))
    simpa only [he] using hm

end TiltedIsing.Impl.Transfer
