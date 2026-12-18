-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmMoment
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TiltedIsing.Impl.V2.CoordinateErrorRateVolume
import all TiltedIsing.Impl.Transfer.QuantitativeCoordinateErrorNode
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Pinned local coordinate-change error and its square-integral bound -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ContDiff ENNReal

/-- The centered physical density minus the diagonal density transported to physical
coordinates. The rank-one inverse of `A` sends `v` to `v + (1,1) (θ · v)`. -/
noncomputable def coordinateChangeErrorDensity
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+)
    (v : DiagonalPoint) : ℝ :=
  let ρ := lozengeOrientationDensity L 2
  let θ₁ := lozengeOrientationDensity L 0 / ρ
  let θ₂ := lozengeOrientationDensity L 1 / ρ
  let u : DiagonalPoint := ((k : ℝ) * v.1, (k : ℝ) * v.2)
  let z : ℤ × ℤ := (⌊u.1⌋, ⌊u.2⌋)
  let shift := θ₁ * u.1 + θ₂ * u.2
  (physicalPalmReferenceHeight M z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ) -
    ρ⁻¹ * coordinateChangeCenteredHeight L M (u.1 + shift, u.2 + shift)

/-- Subtract the pairing against the unit-total pinning test before applying the spatial
cutoff (the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
noncomputable def coordinateChangePinnedLocalizedError
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+)
    (χ ψ : DiagonalPoint → ℝ) (v : DiagonalPoint) : ℝ :=
  χ v * (coordinateChangeErrorDensity L M k v -
    ∫ w, coordinateChangeErrorDensity L M k w * ψ w)

/-- The localized square-integral estimate (the proof of Proposition 6.6 [`prop:physical-height-transfer`]).
The same localization event covers both supports and the constant is uniform in scale,
matching and localization radius. -/
def CoordinateChangePinnedLocalizedErrorL2Bound
    (L : StationaryErgodicLozengeLaw) (χ ψ : DiagonalPoint → ℝ) : Prop :=
  ContDiff ℝ ∞ χ → HasCompactSupport χ →
  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ v, ψ v = 1) →
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (M : PlaneHoneycombMatching) (k : ℕ+) (C : ℝ), 0 ≤ C →
        M ∈ physicalPalmSection →
        coordinateChangeSharedLocalizationEvent L M (tsupport χ ∪ tsupport ψ)
          (k : ℝ) (C * (k : ℝ)) →
        MemLp (coordinateChangePinnedLocalizedError L M k χ ψ) 2 volume ∧
          (∫ v, coordinateChangePinnedLocalizedError L M k χ ψ v ^ 2) ≤
            B * (1 + coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M / (k : ℝ) ^ 2)

private noncomputable def weightedSlice (a b z : ℝ) : ℝ :=
  |((if z < b then (1 : ℝ) else 0) - (if z < a then 1 else 0)) * (z - a)|

private theorem weightedSlice_measurable {X : Type*} [MeasurableSpace X]
    {a b z : X → ℝ} (ha : Measurable a) (hb : Measurable b) (hz : Measurable z) :
    Measurable (fun x => weightedSlice (a x) (b x) (z x)) :=
  (((Measurable.ite (measurableSet_lt hz hb) measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_lt hz ha) measurable_const measurable_const)).mul
      (hz.sub ha)).abs

private theorem weightedSlice_lintegral (a b : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal |((if z < b then (1 : ℝ) else 0) -
      (if z < a then 1 else 0)) * (z - a)|) = ENNReal.ofReal ((b - a) ^ 2 / 2) := by
  let f : ℝ → ℝ := fun z => |((if z < b then (1 : ℝ) else 0) -
    (if z < a then 1 else 0)) * (z - a)|
  have hm : Measurable f :=
    weightedSlice_measurable measurable_const measurable_const measurable_id
  have hbdd (z : ℝ) : f z ≤
      (Set.uIcc a b).indicator (fun z => |z - a|) z := by
    by_cases hza : z < a <;> by_cases hzb : z < b
    · simp [f, hza, hzb, Set.indicator_nonneg]
    · have hz : z ∈ Set.uIcc a b :=
        Set.mem_uIcc.mpr (Or.inr ⟨le_of_not_gt hzb, hza.le⟩)
      simp [f, hza, hzb, hz]
    · have hz : z ∈ Set.uIcc a b :=
        Set.mem_uIcc.mpr (Or.inl ⟨le_of_not_gt hza, hzb.le⟩)
      simp [f, hza, hzb, hz]
    · simp [f, hza, hzb, Set.indicator_nonneg]
  have hi : Integrable f := by
    have hI : Integrable ((Set.uIcc a b).indicator (fun z => |z - a|)) :=
      ((continuous_id.sub continuous_const).abs.continuousOn.integrableOn_compact
        isCompact_uIcc).integrable_indicator measurableSet_uIcc
    exact hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hbdd z)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)]
  exact congrArg ENNReal.ofReal (coordinateChangeWeightedVerticalSlice a b)

private theorem plane_lintegral_linear (f : DiagonalPoint → ℝ≥0∞) (hf : Measurable f)
    (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (∫⁻ x : DiagonalPoint, f (a * x.1 + b * x.2, c * x.1 + d * x.2)) =
      ENNReal.ofReal |(a * d - b * c)⁻¹| * ∫⁻ x, f x := by
  let e : (Fin 2 → ℝ) ≃ᵐ DiagonalPoint := MeasurableEquiv.finTwoArrow
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hA : A.det = a * d - b * c := by simp [A, Matrix.det_fin_two]
  have hm : Measurable (Matrix.toLin' A) := (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hfun (x : Fin 2 → ℝ) :
      e (Matrix.toLin' A x) = (a * (e x).1 + b * (e x).2, c * (e x).1 + d * (e x).2) := by
    ext <;> simp [e, A, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
  calc
    _ = ∫⁻ x : Fin 2 → ℝ, f (e (Matrix.toLin' A x)) := by
      simp_rw [hfun]
      exact (he.lintegral_comp (by fun_prop : Measurable fun x : DiagonalPoint =>
        f (a * x.1 + b * x.2, c * x.1 + d * x.2))).symm
    _ = ∫⁻ x, f (e x) ∂Measure.map (Matrix.toLin' A) volume :=
      (lintegral_map (hf.comp e.measurable) hm).symm
    _ = _ := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (show A.det ≠ 0 by rwa [hA]), hA, lintegral_smul_measure,
        he.lintegral_comp hf, smul_eq_mul]

private theorem physicalHeight_sq_lintegral
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (K : Set DiagonalPoint) (hK : MeasurableSet K)
    (k R : ℝ) (hE : coordinateChangeSharedLocalizationEvent L M K k R) :
    let α := coordinateChangeAlpha L
    let ρ := 1 - α.1 - α.2
    (∫⁻ u : DiagonalPoint, (coordinateChangeRescale k ⁻¹' K).indicator
      (fun u => ENNReal.ofReal
        (((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
          (α.1 / ρ) * u.1 + (α.2 / ρ) * u.2) ^ 2 / 2)) u) ≤
      ENNReal.ofReal (coordinateChangeLocalizedHeightEnergy L R M / (2 * ρ)) := by
  intro α ρ
  have hρeq : ρ = lozengeOrientationDensity L 2 := by
    dsimp [ρ, α, coordinateChangeAlpha]
    linarith [lozengeOrientationDensity_sum L]
  have hρ : 0 < ρ := by rw [hρeq]; exact L.density_positive 2
  let S := coordinateChangeRescale k ⁻¹' K
  have hS : MeasurableSet S := hK.preimage (by fun_prop [coordinateChangeRescale])
  let W : DiagonalPoint → ℝ≥0∞ := S.indicator 1
  have hW : Measurable W := measurable_const.indicator hS
  let a : DiagonalPoint → ℝ := fun u => -((α.1 / ρ) * u.1 + (α.2 / ρ) * u.2)
  let b : DiagonalPoint → ℝ := fun u => physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋)
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hb : Measurable b :=
    (measurable_of_countable (fun z : ℤ × ℤ =>
      (physicalPalmReferenceHeight M z : ℝ))).comp (by fun_prop)
  have hrewrite (p : DiagonalPoint × ℝ) :
      coordinateChangePhysicalSignedVolumeDensity M α 1 1 p *
        (p.2 + (α.1 / ρ) * p.1.1 + (α.2 / ρ) * p.1.2) =
      ((if p.2 < b p.1 then 1 else 0) - (if p.2 < a p.1 then 1 else 0)) *
        (p.2 - a p.1) := by
    have hplane : p.2 + (α.1 / ρ) * p.1.1 + (α.2 / ρ) * p.1.2 = p.2 - a p.1 := by
      dsimp [a]; ring
    simp [coordinateChangePhysicalSignedVolumeDensity, b, ρ, hplane]
  have hm : Measurable (fun p : DiagonalPoint × ℝ =>
      W p.1 * ENNReal.ofReal (weightedSlice (a p.1) (b p.1) p.2)) := by
    have hap := ha.comp (show Measurable (Prod.fst : DiagonalPoint × ℝ → DiagonalPoint) from measurable_fst)
    have hbp := hb.comp (show Measurable (Prod.fst : DiagonalPoint × ℝ → DiagonalPoint) from measurable_fst)
    exact (hW.comp measurable_fst).mul
      (weightedSlice_measurable hap hbp measurable_snd).ennreal_ofReal
  have hphy :
      (∫⁻ p : DiagonalPoint × ℝ, W p.1 * ENNReal.ofReal
        |coordinateChangePhysicalSignedVolumeDensity M α 1 1 p *
          (p.2 + (α.1 / ρ) * p.1.1 + (α.2 / ρ) * p.1.2)|
            ∂((volume : Measure DiagonalPoint).prod volume)) =
      ∫⁻ u : DiagonalPoint, S.indicator (fun u =>
        ENNReal.ofReal ((b u - a u) ^ 2 / 2)) u := by
    simp_rw [hrewrite]
    change (∫⁻ p, W p.1 * ENNReal.ofReal (weightedSlice (a p.1) (b p.1) p.2)
      ∂((volume : Measure DiagonalPoint).prod volume)) = _
    rw [lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ S
    · simpa [W, Set.indicator_of_mem hu, weightedSlice] using weightedSlice_lintegral (a u) (b u)
    · simp [W, hu]
  let g := coordinateChangeCenteredHeight L M
  have hg : Continuous g := coordinateChangeCenteredHeight_continuous L M
  have hdiag (t : DiagonalPoint) (r : ℝ) :
      |coordinateChangeDiagonalSignedVolumeDensity M α 1 1 (t, r) * (r / ρ)| =
      weightedSlice 0 (g t) r / ρ := by
    simp [coordinateChangeDiagonalSignedVolumeDensity, g, coordinateChangeCenteredHeight, α,
      weightedSlice, div_eq_mul_inv, mul_assoc, abs_mul, abs_of_nonneg (inv_nonneg.mpr hρ.le)]
  have hmajor (t : DiagonalPoint) (r : ℝ) :
      W (coordinateChangePhysicalBase α t r) *
        ENNReal.ofReal (weightedSlice 0 (g t) r / ρ) ≤
        (Metric.closedBall (0 : DiagonalPoint) R).indicator
          (fun t => ENNReal.ofReal (weightedSlice 0 (g t) r / ρ)) t := by
    by_cases ht : t ∈ Metric.closedBall (0 : DiagonalPoint) R
    · simpa [ht] using mul_le_mul_left
        (by by_cases hu : coordinateChangePhysicalBase α t r ∈ S <;> simp [W, hu] :
          W (coordinateChangePhysicalBase α t r) ≤ 1)
        (ENNReal.ofReal (weightedSlice 0 (g t) r / ρ))
    · by_cases hr : r ∈ Set.uIcc (0 : ℝ) (g t)
      · have hn : coordinateChangePhysicalBase α t r ∉ S := (hE t ht).1 r hr
        simp [W, ht, hn]
      · rcases lt_or_ge r 0 with hneg | hpos
        · have hrg : r < g t := by
            by_contra! hh
            exact hr (Set.mem_uIcc.mpr (Or.inr ⟨hh, hneg.le⟩))
          simp [weightedSlice, hrg, hneg, ht]
        · have hrg : ¬ r < g t := fun hh =>
            hr (Set.mem_uIcc.mpr (Or.inl ⟨hpos, hh.le⟩))
          simp [weightedSlice, hrg, not_lt_of_ge hpos, ht]
  have hmass :
      (∫⁻ p : DiagonalPoint × ℝ, (Metric.closedBall (0 : DiagonalPoint) R).indicator
        (fun t => ENNReal.ofReal (weightedSlice 0 (g t) p.2 / ρ)) p.1
        ∂((volume : Measure DiagonalPoint).prod volume)) =
      ENNReal.ofReal (coordinateChangeLocalizedHeightEnergy L R M / (2 * ρ)) := by
    have hmslice : Measurable (fun p : DiagonalPoint × ℝ =>
        ENNReal.ofReal (weightedSlice 0 (g p.1) p.2 / ρ)) := by
      have hg' := hg.measurable.comp (show Measurable (Prod.fst : DiagonalPoint × ℝ → DiagonalPoint) from measurable_fst)
      exact ((weightedSlice_measurable measurable_const hg' measurable_snd).div_const
        ρ).ennreal_ofReal
    have hmprod : Measurable (fun p : DiagonalPoint × ℝ =>
        (Metric.closedBall (0 : DiagonalPoint) R).indicator
          (fun t => ENNReal.ofReal (weightedSlice 0 (g t) p.2 / ρ)) p.1) := by
      exact hmslice.indicator (measurableSet_closedBall.preimage measurable_fst)
    rw [lintegral_prod _ hmprod.aemeasurable]
    have hf (t : DiagonalPoint) :
        (∫⁻ r, (Metric.closedBall (0 : DiagonalPoint) R).indicator
          (fun t => ENNReal.ofReal (weightedSlice 0 (g t) r / ρ)) t) =
        (Metric.closedBall (0 : DiagonalPoint) R).indicator
          (fun t => ENNReal.ofReal (g t ^ 2 / (2 * ρ))) t := by
      by_cases ht : t ∈ Metric.closedBall (0 : DiagonalPoint) R
      · simp only [ht, Set.indicator_of_mem, div_eq_mul_inv,
          ENNReal.ofReal_mul' (inv_nonneg.mpr hρ.le)]
        rw [lintegral_mul_const (f := fun r : ℝ => ENNReal.ofReal (weightedSlice 0 (g t) r)) _
          (weightedSlice_measurable measurable_const measurable_const measurable_id).ennreal_ofReal, show (∫⁻ r, ENNReal.ofReal (weightedSlice 0 (g t) r)) =
            ENNReal.ofReal (g t ^ 2 / 2) by simpa [weightedSlice] using weightedSlice_lintegral 0 (g t)]
        rw [← ENNReal.ofReal_mul' (inv_nonneg.mpr hρ.le)]
        congr 1
        ring
      · simp [ht]
    simp_rw [hf]
    have hi : IntegrableOn (fun t => g t ^ 2 / (2 * ρ))
        (Metric.closedBall (0 : DiagonalPoint) R) :=
      ((hg.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).div_const _
    rw [lintegral_indicator measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hρ.le)),
      integral_div]
    rfl
  calc
    _ = ∫⁻ u, S.indicator (fun u => ENNReal.ofReal ((b u - a u) ^ 2 / 2)) u := by
      simp only [b, a, sub_neg_eq_add, add_assoc, S]
    _ ≤ ENNReal.ofReal (coordinateChangeLocalizedHeightEnergy L R M / (2 * ρ)) := by
      rw [← hphy, coordinateChangeWeightedSignedVolume_chart M hM.1 α hρ W hW, ← hmass]
      apply lintegral_mono
      rintro ⟨t, r⟩
      change W (coordinateChangePhysicalBase α t r) * ENNReal.ofReal
        |coordinateChangeDiagonalSignedVolumeDensity M α 1 1 (t, r) * (r / ρ)| ≤ _
      rw [hdiag]
      exact hmajor t r

private theorem memLp_two_of_sq_lintegral_le {f : DiagonalPoint → ℝ}
    (hf : Measurable f) {A : ℝ}
    (hA : (∫⁻ u, ENNReal.ofReal (f u ^ 2)) ≤ ENNReal.ofReal A) :
    MemLp f 2 volume ∧ (∫ u, f u ^ 2) ≤ max A 0 := by
  have hi : Integrable (fun u => f u ^ 2) := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact hA.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at hA
  simpa [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), ENNReal.toReal_ofReal']
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hA

private theorem coordinateChangeCutError_sq_bound
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (K : Set DiagonalPoint) (hK : IsCompact K)
    (k : ℕ+) (R : ℝ) (hE : coordinateChangeSharedLocalizationEvent L M K (k : ℝ) R) :
    let ρ := lozengeOrientationDensity L 2
    let Θ := lozengeOrientationDensity L 0 / ρ + lozengeOrientationDensity L 1 / ρ
    MemLp (K.indicator (coordinateChangeErrorDensity L M k)) 2 volume ∧
      (∫ v, K.indicator (coordinateChangeErrorDensity L M k) v ^ 2) ≤
        3 * (2 / ρ * (coordinateChangeLocalizedHeightEnergy L R M / (k : ℝ) ^ 2) +
          Θ ^ 2 * volume.real K) := by
  classical
  intro ρ Θ
  let α := coordinateChangeAlpha L
  let θ₁ := α.1 / ρ
  let θ₂ := α.2 / ρ
  let n : ℝ := k
  let E := coordinateChangeLocalizedHeightEnergy L R M
  have hρ : 0 < ρ := L.density_positive 2
  have hn : 0 < n := by
    dsimp [n]; exact_mod_cast k.pos
  have hρeq : ρ = 1 - α.1 - α.2 := by
    dsimp [ρ, α, coordinateChangeAlpha]
    linarith [lozengeOrientationDensity_sum L]
  have hE₀ : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hθ₁ : 0 ≤ θ₁ := div_nonneg (L.density_positive 0).le hρ.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg (L.density_positive 1).le hρ.le
  let u : DiagonalPoint → DiagonalPoint := fun v => (n * v.1, n * v.2)
  let inv : DiagonalPoint → DiagonalPoint := fun v =>
    ((u v).1 + (θ₁ * (u v).1 + θ₂ * (u v).2), (u v).2 + (θ₁ * (u v).1 + θ₂ * (u v).2))
  let V := coordinateChangeRescale n ∘ coordinateChangeLinearBase α
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hinv : Continuous inv := by dsimp [inv]; fun_prop
  have hV : Continuous V := by dsimp [V]; fun_prop [coordinateChangeRescale, coordinateChangeLinearBase]
  have hVu (v : DiagonalPoint) : coordinateChangeRescale n (u v) = v := by
    ext <;> simp [coordinateChangeRescale, u, hn.ne']
  have hVinv (v : DiagonalPoint) : V (inv v) = v := by
    have hdot : α.1 * ((u v).1 + (θ₁ * (u v).1 + θ₂ * (u v).2)) +
        α.2 * ((u v).2 + (θ₁ * (u v).1 + θ₂ * (u v).2)) =
        θ₁ * (u v).1 + θ₂ * (u v).2 := by
      dsimp [θ₁, θ₂]
      rw [hρeq] at hρ ⊢
      field_simp
      ring
    simpa only [V, Function.comp_apply, inv, coordinateChangeLinearBase, hdot, add_sub_cancel_right]
      using hVu v
  let height : DiagonalPoint → ℝ := fun u =>
    (physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) + θ₁ * u.1 + θ₂ * u.2
  let p := K.indicator (height ∘ u)
  let d := K.indicator (fun v => ρ⁻¹ * coordinateChangeCenteredHeight L M (inv v))
  let c := K.indicator (fun v =>
    θ₁ * ((u v).1 - (⌊(u v).1⌋ : ℤ)) + θ₂ * ((u v).2 - (⌊(u v).2⌋ : ℤ)))
  have hheight : Measurable height := by
    have hz : Measurable (fun u : DiagonalPoint =>
        (physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ)) :=
      (measurable_of_countable (fun z : ℤ × ℤ => (physicalPalmReferenceHeight M z : ℝ))).comp
        (by fun_prop)
    dsimp [height]
    fun_prop
  have hp : Measurable p := (hheight.comp hu.measurable).indicator hK.measurableSet
  have hG := coordinateChangeCenteredHeight_continuous L M
  have hd : Measurable d :=
    (measurable_const.mul (hG.measurable.comp hinv.measurable)).indicator hK.measurableSet
  have hc : Measurable c := by
    apply Measurable.indicator _ hK.measurableSet
    have hu' := hu.measurable
    fun_prop
  have hp2 : MemLp p 2 volume ∧ (∫ v, p v ^ 2) ≤ E / (ρ * n ^ 2) := by
    let f : DiagonalPoint → ℝ≥0∞ := (coordinateChangeRescale n ⁻¹' K).indicator
      (fun v => ENNReal.ofReal (height v ^ 2 / 2))
    have hf : Measurable f :=
      ((hheight.pow_const 2).div_const 2).ennreal_ofReal.indicator
        (hK.measurableSet.preimage (by fun_prop [coordinateChangeRescale]))
    have hphys : (∫⁻ v, f v) ≤ ENNReal.ofReal (E / (2 * ρ)) := by
      simpa only [f, E, height, θ₁, θ₂, hρeq] using
        physicalHeight_sq_lintegral L M hM K hK.measurableSet n R hE
    have heq (v : DiagonalPoint) : ENNReal.ofReal (p v ^ 2) = 2 * f (u v) := by
      by_cases hv : v ∈ K
      · simp only [p, f, Function.comp_apply, Set.indicator_of_mem hv,
          Set.indicator_of_mem (show u v ∈ coordinateChangeRescale n ⁻¹' K from by change coordinateChangeRescale n (u v) ∈ K; rwa [hVu])]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      · have hv' : u v ∉ coordinateChangeRescale n ⁻¹' K := by simpa [hVu] using hv
        simp [p, f, hv, hv']
    have hscale : (∫⁻ v, f (u v)) =
        ENNReal.ofReal (n ^ 2)⁻¹ * ∫⁻ v, f v := by
      simpa only [u, mul_zero, zero_mul, add_zero, zero_add, ← pow_two,
        zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg n))] using
        plane_lintegral_linear f hf n 0 0 n (by simpa using mul_ne_zero hn.ne' hn.ne')
    have hb : 0 ≤ E / (ρ * n ^ 2) := by positivity
    rw [← max_eq_left hb]
    apply memLp_two_of_sq_lintegral_le hp
    simp_rw [heq]
    rw [lintegral_const_mul (f := fun v => f (u v)) _ (hf.comp hu.measurable), hscale]
    calc
      _ ≤ 2 * (ENNReal.ofReal (n ^ 2)⁻¹ * ENNReal.ofReal (E / (2 * ρ))) := by gcongr
      _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n ^ 2)⁻¹),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        field_simp
  have hd2 : MemLp d 2 volume ∧ (∫ v, d v ^ 2) ≤ E / (ρ * n ^ 2) := by
    let f : DiagonalPoint → ℝ≥0∞ := (V ⁻¹' K).indicator
      (fun t => ENNReal.ofReal ((ρ⁻¹ * coordinateChangeCenteredHeight L M t) ^ 2))
    have hf : Measurable f := ((measurable_const.mul hG.measurable).pow_const 2).ennreal_ofReal.indicator
      (hK.measurableSet.preimage hV.measurable)
    have heq (v : DiagonalPoint) : ENNReal.ofReal (d v ^ 2) = f (inv v) := by
      by_cases hv : v ∈ K
      · have hv' : inv v ∈ V ⁻¹' K := by change V (inv v) ∈ K; rwa [hVinv]
        simp [d, f, hv, hv']
      · have hv' : inv v ∉ V ⁻¹' K := by change V (inv v) ∉ K; rwa [hVinv]
        simp [d, f, hv, hv']
    have hdet : (n * (1 + θ₁)) * (n * (1 + θ₂)) - (n * θ₂) * (n * θ₁) = n ^ 2 / ρ := by
      dsimp [θ₁, θ₂]
      rw [hρeq] at hρ ⊢
      field_simp
      ring
    have hscale : (∫⁻ v, f (inv v)) =
        ENNReal.ofReal (ρ / n ^ 2) * ∫⁻ v, f v := by
      have hbase (v : DiagonalPoint) :
          inv v = (n * (1 + θ₁) * v.1 + n * θ₂ * v.2,
            n * θ₁ * v.1 + n * (1 + θ₂) * v.2) := by ext <;> dsimp [inv, u] <;> ring
      simp_rw [hbase]
      rw [plane_lintegral_linear f hf _ _ _ _ (by rw [hdet]; positivity),
        hdet, inv_div, abs_of_nonneg (by positivity)]
    have henergy : (∫⁻ t, f t) ≤ ENNReal.ofReal (ρ⁻¹ ^ 2 * E) := by
      calc
        _ ≤ ∫⁻ t : DiagonalPoint, (Metric.closedBall (0 : DiagonalPoint) R).indicator
              (fun t => ENNReal.ofReal ((ρ⁻¹ * coordinateChangeCenteredHeight L M t) ^ 2)) t := by
          apply lintegral_mono
          intro t
          by_cases ht : t ∈ Metric.closedBall (0 : DiagonalPoint) R
          · by_cases hv : t ∈ V ⁻¹' K <;> simp [f, hv, ht]
          · have hv : t ∉ V ⁻¹' K := (hE t ht).2
            simp [f, hv, ht]
        _ = _ := by
          rw [lintegral_indicator measurableSet_closedBall]
          have hi : IntegrableOn (fun t => (ρ⁻¹ * coordinateChangeCenteredHeight L M t) ^ 2)
              (Metric.closedBall (0 : DiagonalPoint) R) :=
            ((continuous_const.mul hG).pow 2).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 R)
          rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
          simp_rw [mul_pow, integral_const_mul, E, coordinateChangeLocalizedHeightEnergy]
    have hb : 0 ≤ E / (ρ * n ^ 2) := by positivity
    rw [← max_eq_left hb]
    apply memLp_two_of_sq_lintegral_le hd
    simp_rw [heq]
    rw [hscale]
    calc
      _ ≤ ENNReal.ofReal (ρ / n ^ 2) * ENNReal.ofReal (ρ⁻¹ ^ 2 * E) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ρ / n ^ 2)]
        congr 1
        field_simp
  have hc2 : MemLp c 2 volume ∧ (∫ v, c v ^ 2) ≤ Θ ^ 2 * volume.real K := by
    have hb : 0 ≤ Θ ^ 2 * volume.real K := by positivity
    rw [← max_eq_left hb]
    apply memLp_two_of_sq_lintegral_le hc
    calc
      _ ≤ ∫⁻ v, K.indicator (fun _ => ENNReal.ofReal (Θ ^ 2)) v := by
        apply lintegral_mono
        intro v
        by_cases hv : v ∈ K
        · simp only [c, hv, Set.indicator_of_mem]
          apply ENNReal.ofReal_le_ofReal
          have hbounds (x : ℝ) : 0 ≤ x - (⌊x⌋ : ℤ) ∧ x - (⌊x⌋ : ℤ) ≤ 1 :=
            ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
          have hlo := add_nonneg (mul_nonneg hθ₁ (hbounds (u v).1).1)
            (mul_nonneg hθ₂ (hbounds (u v).2).1)
          have hhi := add_le_add (mul_le_mul_of_nonneg_left (hbounds (u v).1).2 hθ₁)
            (mul_le_mul_of_nonneg_left (hbounds (u v).2).2 hθ₂)
          simp only [mul_one] at hhi
          exact pow_le_pow_left₀ hlo hhi 2
        · simp [c, hv]
      _ = _ := by
        rw [lintegral_indicator hK.measurableSet, lintegral_const, Measure.restrict_apply_univ,
          measureReal_def, ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_toReal hK.measure_lt_top.ne]
  have hfun : K.indicator (coordinateChangeErrorDensity L M k) = fun v => p v - d v - c v := by
    funext v
    by_cases hv : v ∈ K
    · simp only [coordinateChangeErrorDensity, p, d, c, height, inv, u, ρ, θ₁, θ₂, α, n,
        coordinateChangeAlpha, Function.comp_apply, Set.indicator_of_mem hv]
      ring
    · simp [p, d, c, hv]
  have hLp : MemLp (K.indicator (coordinateChangeErrorDensity L M k)) 2 volume := by
    rw [hfun]
    exact (hp2.1.sub hd2.1).sub hc2.1
  refine ⟨hLp, ?_⟩
  have hineq (v : DiagonalPoint) :
      K.indicator (coordinateChangeErrorDensity L M k) v ^ 2 ≤
      3 * (p v ^ 2 + d v ^ 2 + c v ^ 2) := by
    rw [hfun]
    nlinarith [sq_nonneg (p v + d v), sq_nonneg (p v + c v), sq_nonneg (d v - c v)]
  calc
    _ ≤ ∫ v, 3 * (p v ^ 2 + d v ^ 2 + c v ^ 2) :=
      integral_mono hLp.integrable_sq
        (((hp2.1.integrable_sq.add hd2.1.integrable_sq).add hc2.1.integrable_sq).const_mul _)
        hineq
    _ ≤ _ := by
      rw [integral_const_mul]
      have hi : Integrable (fun v => p v ^ 2 + d v ^ 2) :=
        hp2.1.integrable_sq.add hd2.1.integrable_sq
      rw [integral_add hi hc2.1.integrable_sq, integral_add hp2.1.integrable_sq hd2.1.integrable_sq]
      dsimp [E, n] at hp2 hd2
      rw [show 2 / ρ * (coordinateChangeLocalizedHeightEnergy L R M / (k : ℝ) ^ 2) =
        coordinateChangeLocalizedHeightEnergy L R M / (ρ * (k : ℝ) ^ 2) +
          coordinateChangeLocalizedHeightEnergy L R M / (ρ * (k : ℝ) ^ 2) by ring]
      linarith [hp2.2, hd2.2, hc2.2]

/-- The pinned coordinate-change error has a uniform local square-integral bound on the
shared localization event (the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem coordinateChangePinnedLocalizedErrorL2Bound
    (L : StationaryErgodicLozengeLaw) (χ ψ : DiagonalPoint → ℝ) :
    CoordinateChangePinnedLocalizedErrorL2Bound L χ ψ := by
  classical
  intro hχ hχc hψ hψc _
  let K := tsupport χ ∪ tsupport ψ
  have hK : IsCompact K := hχc.union hψc
  have hLpχ : MemLp χ 2 volume := hχ.continuous.memLp_of_hasCompactSupport hχc
  have hLpψ : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  obtain ⟨H, hH⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hH₀ : 0 ≤ H := (norm_nonneg (χ 0)).trans (hH 0)
  let Sχ := ∫ v, χ v ^ 2
  let Sψ := ∫ v, ψ v ^ 2
  have hSχ : 0 ≤ Sχ := integral_nonneg fun _ => sq_nonneg _
  have hSψ : 0 ≤ Sψ := integral_nonneg fun _ => sq_nonneg _
  let ρ := lozengeOrientationDensity L 2
  have hρ : 0 < ρ := L.density_positive 2
  let Θ := lozengeOrientationDensity L 0 / ρ + lozengeOrientationDensity L 1 / ρ
  let A := 3 * (2 / ρ + Θ ^ 2 * volume.real K)
  let Q := 2 * (H ^ 2 + Sχ * Sψ)
  have hV : 0 ≤ volume.real K := measureReal_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Q * A, mul_nonneg hQ hA, ?_⟩
  intro M k C _ hM hE
  let D := coordinateChangeErrorDensity L M k
  let f := K.indicator D
  let pin : ℝ := ∫ v, D v * ψ v
  let m := coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M / (k : ℝ) ^ 2
  have hm : 0 ≤ m := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  obtain ⟨hf, hfbd⟩ := coordinateChangeCutError_sq_bound L M hM K hK k (C * (k : ℝ)) hE
  have hpin : pin = ∫ v, f v * ψ v := by
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ K
    · simp [f, hv]
    · have hψv : ψ v = 0 := image_eq_zero_of_notMem_tsupport
        (fun hv' => hv (Or.inr hv'))
      simp [hψv]
  let Sf := ∫ v, f v ^ 2
  have hSf : 0 ≤ Sf := integral_nonneg fun _ => sq_nonneg _
  have hpin2 : pin ^ 2 ≤ Sf * Sψ := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hf : MemLp f (ENNReal.ofReal 2) volume)
      (by simpa using hLpψ : MemLp ψ (ENNReal.ofReal 2) volume)
    have hrpow (x : ℝ) : ‖x‖ ^ (2 : ℝ) = x ^ 2 := by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    simp_rw [hrpow, ← Real.sqrt_eq_rpow] at hcs
    have habs : |pin| ≤ Real.sqrt Sf * Real.sqrt Sψ := by
      rw [hpin]
      have hi : |∫ v, f v * ψ v| ≤ ∫ v, ‖f v‖ * ‖ψ v‖ := by
        simpa only [Real.norm_eq_abs, abs_mul] using
          (norm_integral_le_integral_norm (fun v => f v * ψ v))
      exact hi.trans hcs
    calc
      pin ^ 2 = |pin| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt Sf * Real.sqrt Sψ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hSf, Real.sq_sqrt hSψ]
  have hfun : coordinateChangePinnedLocalizedError L M k χ ψ =
      fun v => χ v * f v - pin * χ v := by
    funext v
    by_cases hv : v ∈ K
    · simp [coordinateChangePinnedLocalizedError, D, pin, f, hv]
      ring
    · have hχv : χ v = 0 := image_eq_zero_of_notMem_tsupport
        (fun hv' => hv (Or.inl hv'))
      simp [coordinateChangePinnedLocalizedError, hχv]
  have hLp : MemLp (coordinateChangePinnedLocalizedError L M k χ ψ) 2 volume := by
    rw [hfun]
    exact ((hχ.continuous.memLp_top_of_hasCompactSupport hχc volume).mul hf).sub
      (hLpχ.const_mul pin)
  refine ⟨hLp, ?_⟩
  have hcontrol (v : DiagonalPoint) :
      coordinateChangePinnedLocalizedError L M k χ ψ v ^ 2 ≤
        (2 * H ^ 2) * f v ^ 2 + (2 * pin ^ 2) * χ v ^ 2 := by
    rw [hfun]
    have hsq : χ v ^ 2 ≤ H ^ 2 := by
      rw [← sq_abs (χ v)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hH v) 2
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (f v))
    calc
      _ ≤ 2 * (χ v * f v) ^ 2 + 2 * (pin * χ v) ^ 2 := by
        nlinarith [sq_nonneg (χ v * f v + pin * χ v)]
      _ ≤ _ := by simp only [mul_pow]; linarith
  calc
    _ ≤ ∫ v, (2 * H ^ 2) * f v ^ 2 + (2 * pin ^ 2) * χ v ^ 2 :=
      integral_mono hLp.integrable_sq
        ((hf.integrable_sq.const_mul _).add (hLpχ.integrable_sq.const_mul _)) hcontrol
    _ ≤ Q * Sf := by
      rw [integral_add (hf.integrable_sq.const_mul _) (hLpχ.integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul]
      change 2 * H ^ 2 * Sf + 2 * pin ^ 2 * Sχ ≤ Q * Sf
      dsimp only [Q]
      nlinarith [mul_le_mul_of_nonneg_right hpin2 hSχ]
    _ ≤ Q * (A * (1 + m)) := by
      apply mul_le_mul_of_nonneg_left _ hQ
      change Sf ≤ A * (1 + m)
      refine hfbd.trans ?_
      change 3 * (2 / ρ * m + Θ ^ 2 * volume.real K) ≤ A * (1 + m)
      dsimp only [A]
      nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hρ.le,
        mul_nonneg (mul_nonneg (sq_nonneg Θ) hV) hm]
    _ = Q * A * (1 + m) := (mul_assoc _ _ _).symm

end TiltedIsing.Impl.Transfer
