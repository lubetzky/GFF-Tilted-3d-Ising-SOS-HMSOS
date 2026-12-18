-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagBulkRates
public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeTailRate
import Mathlib.Tactic

/-! # Rooted pattern series on the diagonal slices

Diagonal versions of `planarVacuum_patternSeries_rate_uniform`
(`LastModeMovingUltravioletPlanarUniform.lean`) and
`lastMode_cappedInputSize_patternSeries_rate` (`HmsosTunedLastModeTailRate.lean`), for a
temperature-indexed family `F`; the slice at temperature `β` is `F.slice β`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal

noncomputable section

/-- Diagonal version of `planarVacuum_patternSeries_rate_uniform`: a row bound gives one rooted
pattern-series rate for every edge kernel with that bound, on every slice `F.slice β`. -/
theorem planarVacuum_patternSeries_rate_uniform_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K pressure : ℝ) (hP : 0 < pressure)
    (G : ℝ) (hG : 0 < G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      β ∈ (F.slice β).betaRange → ∀ ξ : Ξ, ξ ∈ (F.slice β).parameterRange →
      ∀ (k : HexVertex → HexVertex → ℝ≥0∞), (∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) →
      ∀ x : HexVertex,
        firstTreePatternSeries
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity (F.slice β) β K ξ pressure) k x ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2/5))) := by
  obtain ⟨C,c,hC,hc,hinput⟩ := firstTreeInputSupportActivity_rate_diag F K pressure hP
  let u := pressure/16
  let δ (β : ℝ) := C * Real.exp (-c * Real.rpow β (2/5))
  have hu : 0 < u := by dsimp [u]; positivity
  have hsmall : ∀ᶠ β : ℝ in atTop, δ β < u/(8*(G+1)) :=
    (firstBulkRate_tendsto_zero C c hc).eventually
      (gt_mem_nhds (show 0 < u/(8*(G+1)) by positivity))
  refine ⟨2*C,c,by positivity,hc,?_⟩
  filter_upwards [hinput,hsmall] with β hb hβsmall
  intro hβ ξ hξ k hrow x
  let k' := fun x y => k (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  have hrow' (x : HexVertex) : (∑' y, k' x y) ≤ ENNReal.ofReal G := by
    exact (firstTreePatchVertexEquiv.tsum_eq (fun y => k (firstTreePatchVertexEquiv x) y)).le.trans
      (hrow (firstTreePatchVertexEquiv x))
  rw [firstTreePatternSeries_image, firstTreePatternSeries_eq_supportSeries,
    firstTreeInputPatternActivity_pushforward]
  have hd : 0 ≤ δ β := by dsimp [δ]; positivity
  have hδ : 4*(G*δ β/u) ≤ 1/2 := by
    have hprod := (lt_div_iff₀ (show 0 < 8*(G+1) by positivity)).mp hβsmall
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    nlinarith
  have hq : 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have he := ENNReal.ofReal_le_ofReal hδ
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hu,
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    norm_num at he ⊢
    exact he
  unfold firstTreeLabelledSupportSeries
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*
        (4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))^r :=
      ENNReal.tsum_le_tsum (fun r => firstTreeLabelledSupportOrder_bound r _ _ u hu _ _
        hrow' (hb hβ ξ hξ) (firstTreePatchVertexEquiv.symm x))
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*((2 : ℝ≥0∞)⁻¹)^r :=
      ENNReal.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (a := 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))
        (b := (2 : ℝ≥0∞)⁻¹) (by positivity) hq r) bot_le)
    _ = 2 * ENNReal.ofReal (δ β) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
    _ = _ := by
      rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [δ]
      rw [mul_assoc]

/-- The thin rate of a slice halved (copy of the private `halfThinRate` of
`HmsosTunedLastModeTailRate.lean`). -/
def halfThinRateSlice {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) : RGAdmissible Ξ :=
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

/-- The family of the halved slices. -/
def halfThinFamily {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) :
    TemperatureIndexedFamily Ξ where
  slice := fun β => halfThinRateSlice (F.slice β)
  parameterRange := F.parameterRange
  parameterRange_eq := fun β => F.parameterRange_eq β
  shapeConstant := F.shapeConstant
  shapeConstant_bound := fun β hβ => F.shapeConstant_bound β hβ
  cstar := F.cstar
  cstar_pos := F.cstar_pos
  cstar_bound := fun β hβ => F.cstar_bound β hβ
  c₀ := F.c₀ / 2
  c₀_pos := half_pos F.c₀_pos
  c₀_bound := fun β hβ => by
    have := F.c₀_bound β hβ
    change F.c₀ / 2 ≤ (F.slice β).c₀ / 2
    linarith
  C₀ := F.C₀
  C₀_bound := fun β hβ => F.C₀_bound β hβ
  epsilon_tendsto_zero := F.epsilon_tendsto_zero
  fatRadius_tendsto_top := F.fatRadius_tendsto_top

/-- Diagonal version of `lastMode_cappedInputSize_patternSeries_rate`: a fixed cap on the number of
input pairs charged at each vertex permits a temperature weight on both labels, on every slice. -/
theorem lastMode_cappedInputSize_patternSeries_rate_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K p G : ℝ) (hK : 0 ≤ K) (hp : 0 < p) (hG : 0 < G) (m : ℕ) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ), ξ ∈ (F.slice β).parameterRange →
      ∀ (A : FirstTreeCanonicalInput → ℝ≥0∞),
        (∀ P, A (P, false) ≤ firstTreeThinPatternActivity (F.slice β) β K P) →
        (∀ P, A (P, true) ≤ firstTreeFatPatternActivity (F.slice β) β ξ p P) →
      ∀ (k : HexVertex → HexVertex → ℝ≥0∞), (∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) →
      ∀ x,
        firstTreePatternSeries
          (fun P : FirstTreeCanonicalInput =>
            (rgPlanarPatternSupportFinset P.1).image firstTreePatchVertexEquiv)
          (fun P => ENNReal.ofReal (Real.exp
            ((F.slice β).c₀ / 2 * Real.rpow β (2 / 5) *
              ((min m (rgPlanarPatternSize P.1) : ℕ) : ℝ))) * A P)
          k x ≤ ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5))) := by
  obtain ⟨B, b, hB, hb, hseries⟩ :=
    planarVacuum_patternSeries_rate_uniform_diag (halfThinFamily F) K (p / 2) (half_pos hp) G hG
  have hlarge : ∀ᶠ β : ℝ in atTop,
      2 * (m : ℝ) / p ≤ Real.rpow β (1 / 10 : ℝ) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10))) _
  refine ⟨B, b, hB, hb, ?_⟩
  filter_upwards [hseries, hlarge] with β hBβ hlarge
  intro hβ ξ hξ A ht hf k hk x
  let D := F.slice β
  let F' := halfThinRateSlice D
  let w (P : RGPlanarPattern) :=
    Real.exp (D.c₀ / 2 * Real.rpow β (2 / 5) * ((min m (rgPlanarPatternSize P) : ℕ) : ℝ))
  have hβpos := D.beta_positive β hβ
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
    rw [hthin D, hthin F', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (pow_nonneg hK _)
    let ν := Real.rpow β (2 / 5)
    change D.c₀ / 2 * ν * ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) +
      -D.c₀ * ν * (rgPlanarPatternSize P : ℝ) ≤
      -(D.c₀ / 2) * ν * (rgPlanarPatternSize P : ℝ)
    have h : D.c₀ / 2 * ν * ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) ≤
        D.c₀ / 2 * ν * (rgPlanarPatternSize P : ℝ) :=
      mul_le_mul_of_nonneg_left hmin
        (mul_nonneg (half_pos D.c₀_pos).le (Real.rpow_nonneg hβpos.le _))
    calc
      _ ≤ D.c₀ / 2 * ν * (rgPlanarPatternSize P : ℝ) + -D.c₀ * ν * (rgPlanarPatternSize P : ℝ) :=
        add_le_add h le_rfl
      _ = _ := by ring
  · intro P
    refine (mul_le_mul_right (hf P) _).trans ?_
    by_cases hfat : D.planarFat β ξ P
    · have hfat' : F'.planarFat β ξ P := hfat
      rw [firstTreeFatPatternActivity, ite_eq_left hfat, firstTreeFatPatternActivity, ite_eq_left hfat',
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hsize := (D.fatSize_lower β hβ).trans (D.planar_fat_size β hβ ξ hξ P hfat)
      have hmin : ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) ≤ m :=
        Nat.cast_le.mpr (min_le_left _ _)
      have hdiv := (div_le_iff₀ hp).mp hlarge
      have hpow : Real.rpow β (2 / 5) * Real.rpow β (1 / 10) = Real.sqrt β := by
        change β ^ (2 / 5 : ℝ) * β ^ (1 / 10 : ℝ) = Real.sqrt β
        rw [← Real.rpow_add hβpos, Real.sqrt_eq_rpow]
        norm_num
      have hcharge : (D.c₀ / 2 * Real.rpow β (2 / 5)) *
          ((min m (rgPlanarPatternSize P) : ℕ) : ℝ) ≤ p / 4 * (rgPlanarPatternSize P : ℝ) := calc
        _ ≤ (D.c₀ / 2 * Real.rpow β (2 / 5)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hmin
            (mul_nonneg (half_pos D.c₀_pos).le (Real.rpow_nonneg hβpos.le (2 / 5 : ℝ)))
        _ = (D.c₀ / 4 * Real.rpow β (2 / 5)) * (2 * (m : ℝ)) := by ring
        _ ≤ (D.c₀ / 4 * Real.rpow β (2 / 5)) * (Real.rpow β (1 / 10) * p) :=
          mul_le_mul_of_nonneg_left hdiv
            (mul_nonneg (by positivity [D.c₀_pos]) (Real.rpow_nonneg hβpos.le (2 / 5 : ℝ)))
        _ = p / 4 * (D.c₀ * Real.sqrt β) := by
          rw [← hpow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
      change _ + _ ≤ _
      linarith only [hcharge]
    · have hfat0 : ¬ (F.slice β).planarFat β ξ P := hfat
      simp [firstTreeFatPatternActivity, hfat0]

end

end TiltedIsing.Impl.RG.Weak51

