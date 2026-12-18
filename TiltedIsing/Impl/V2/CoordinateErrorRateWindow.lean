-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoordinateErrorRatePinned
import all TiltedIsing.Impl.V2.CoordinateErrorRatePinned
import TiltedIsing.Impl.V2.CoordinateErrorRate
import TiltedIsing.Impl.Height.HeightTestSummable
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringNode
import all TiltedIsing.Impl.Transfer.QuantitativeCoordinateErrorNode
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCentering
public import TiltedIsing.Frozen.V2.Defs.IsWindowCutoff
public import TiltedIsing.Frozen.V2.Defs.PinnedMode

/-! # Windowed negative Sobolev bound for the coordinate-change error -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.V2
open scoped ContDiff ENNReal NNReal

/-- In each window a single localization event controls the entire weighted square sum
of the error coefficients (the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
def CoordinateChangeWindowErrorH3Bound
    (L : StationaryErgodicLozengeLaw) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ x, ψ x = 1) → IsWindowCutoff χ →
    ∀ j : ℕ, ∃ B Cj : ℝ, 0 ≤ B ∧ 0 ≤ Cj ∧
      ∀ (M : PlaneHoneycombMatching) (k : ℕ+) (C : ℝ), 0 ≤ C →
        M ∈ physicalPalmSection →
        coordinateChangeSharedLocalizationEvent L M
          (coordinateChangeEuclideanProductMeasurableEquiv ''
            (tsupport (χ j) ∪ tsupport ψ)) (k : ℝ) (C * (k : ℝ)) →
        let integrand (i : (ℤ × ℤ) × Bool) (x : EuclideanSpace ℝ (Fin 2)) :=
          coordinateChangeErrorDensity L M k (coordinateChangeEuclideanProductMeasurableEquiv x) *
            pinnedMode 0 ψ χ j i x
        let term (i : (ℤ × ℤ) × Bool) :=
          modeWeight 3 i.1 ^ 2 * (∫ x, integrand i x) ^ 2
        (∀ i, Integrable (integrand i) volume) ∧ Summable term ∧
          (∑' i, term i) ≤ Cj *
            ((B + coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M / (k : ℝ) ^ 2) /
              (k : ℝ)) ^ 2

private theorem plane_integral_linear (f : DiagonalPoint → ℝ) (hf : Measurable f)
    (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (∫ x : DiagonalPoint, f (a * x.1 + b * x.2, c * x.1 + d * x.2)) =
      |(a * d - b * c)⁻¹| * ∫ x, f x := by
  let e : (Fin 2 → ℝ) ≃ᵐ DiagonalPoint := MeasurableEquiv.finTwoArrow
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hA : A.det = a * d - b * c := by simp [A, Matrix.det_fin_two]
  have hm : Measurable (Matrix.toLin' A) := (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hfun (x : Fin 2 → ℝ) :
      e (Matrix.toLin' A x) = (a * (e x).1 + b * (e x).2, c * (e x).1 + d * (e x).2) := by
    ext <;> simp [e, A, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
  calc
    _ = ∫ x : Fin 2 → ℝ, f (e (Matrix.toLin' A x)) := by
      simp_rw [hfun]
      exact (he.integral_comp' _).symm
    _ = ∫ x, f (e x) ∂Measure.map (Matrix.toLin' A) volume :=
      (integral_map hm.aemeasurable (hf.comp e.measurable).aestronglyMeasurable).symm
    _ = _ := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (show A.det ≠ 0 by rwa [hA]), hA,
        integral_smul_measure, he.integral_comp']
      simp

private theorem coordinateChangeErrorDensity_integral
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hFc : HasCompactSupport F)
    (hD : Integrable (fun v => coordinateChangeErrorDensity L M k v * F v) volume) :
    (∫ v, coordinateChangeErrorDensity L M k v * F v) =
      TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
        (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) -
      coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F (k : ℝ) := by
  let ρ := lozengeOrientationDensity L 2
  let α := coordinateChangeAlpha L
  let θ₁ := α.1 / ρ
  let θ₂ := α.2 / ρ
  let n : ℝ := k
  let u : DiagonalPoint → DiagonalPoint := fun v => (n * v.1, n * v.2)
  let inv : DiagonalPoint → DiagonalPoint := fun v =>
    ((u v).1 + (θ₁ * (u v).1 + θ₂ * (u v).2), (u v).2 + (θ₁ * (u v).1 + θ₂ * (u v).2))
  let V := coordinateChangeRescale n ∘ coordinateChangeLinearBase α
  let corner : ℤ × ℤ → ℝ := fun z =>
    (physicalPalmReferenceHeight M z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ)
  let p : DiagonalPoint → ℝ := fun v => corner (⌊(u v).1⌋, ⌊(u v).2⌋) * F v
  let d : DiagonalPoint → ℝ := fun v => ρ⁻¹ * coordinateChangeCenteredHeight L M (inv v) * F v
  have hρ : 0 < ρ := L.density_positive 2
  have hn : 0 < n := by dsimp [n]; exact_mod_cast k.pos
  have hρeq : ρ = 1 - α.1 - α.2 := by
    dsimp [ρ, α, coordinateChangeAlpha]
    linarith [lozengeOrientationDensity_sum L]
  have hsplit (v : DiagonalPoint) :
      coordinateChangeErrorDensity L M k v * F v = p v - d v := by
    simp only [coordinateChangeErrorDensity, p, d, corner, inv, u, θ₁, θ₂, α, n,
      ρ, coordinateChangeAlpha]
    ring
  have hdcont : Continuous d := by
    have hg := coordinateChangeCenteredHeight_continuous L M
    dsimp [d, inv, u]
    fun_prop
  have hdi : Integrable d volume :=
    hdcont.integrable_of_hasCompactSupport hFc.mul_left
  have hpi : Integrable p volume := by
    convert hD.add hdi using 1
    ext v
    simp only [Pi.add_apply, hsplit]
    ring
  have hfloors (v : DiagonalPoint) (z : ℤ × ℤ) :
      v ∈ coordinateChangeProductScaledTestCell k z ↔ (⌊(u v).1⌋, ⌊(u v).2⌋) = z := by
    obtain ⟨z₁, z₂⟩ := z
    change ((z₁ : ℝ) / n ≤ v.1 ∧ v.1 < ((z₁ : ℝ) + 1) / n ∧
      (z₂ : ℝ) / n ≤ v.2 ∧ v.2 < ((z₂ : ℝ) + 1) / n) ↔ _
    simp only [div_le_iff₀ hn, lt_div_iff₀ hn, Prod.mk.injEq, u, Int.floor_eq_iff]
    rw [mul_comm n v.1, mul_comm n v.2]
    tauto
  have hp : (∫ v, p v) = TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
      k (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) := by
    have hpart : (⋃ z : ℤ × ℤ, coordinateChangeProductScaledTestCell k z) = Set.univ := by
      ext v
      simp [Set.mem_iUnion, hfloors]
    have hdis : Pairwise (fun z w => Disjoint (coordinateChangeProductScaledTestCell k z)
        (coordinateChangeProductScaledTestCell k w)) := by
      intro z w hzw
      exact Set.disjoint_left.mpr fun v hz hw => hzw ((hfloors v z).mp hz ▸ (hfloors v w).mp hw)
    have hmeas (z : ℤ × ℤ) : MeasurableSet (coordinateChangeProductScaledTestCell k z) := by
      convert (measurableSet_Ico (a := (z.1 : ℝ) / n) (b := ((z.1 : ℝ) + 1) / n)).prod
        (measurableSet_Ico (a := (z.2 : ℝ) / n) (b := ((z.2 : ℝ) + 1) / n)) using 1
      ext v
      simp only [coordinateChangeProductScaledTestCell, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ico]
      tauto
    rw [← setIntegral_univ, ← hpart, integral_iUnion hmeas hdis (by rw [hpart]; exact hpi.integrableOn),
      coordinateChangePalm_testPairing_cellwise]
    apply tsum_congr
    intro z
    rw [coordinateChangePhysicalHeightCellTestIntegral_eq_productCellIntegral]
    change (∫ v in coordinateChangeProductScaledTestCell k z, p v) =
      corner z * ∫ v in coordinateChangeProductScaledTestCell k z, F v
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (hmeas z) fun v hv => by simp [p, (hfloors v z).mp hv]
  have hinv (v : DiagonalPoint) : inv (V v) = v := by
    have hsum : α.1 + α.2 + ρ = 1 := by linarith
    have hres : u (V v) = coordinateChangeLinearBase α v := by
      ext <;> dsimp [u, V, coordinateChangeRescale] <;> field_simp
    have hshift : θ₁ * (u (V v)).1 + θ₂ * (u (V v)).2 = α.1 * v.1 + α.2 * v.2 := by
      rw [hres]
      simp only [coordinateChangeLinearBase, θ₁, θ₂]
      field_simp [hρ.ne']
      linear_combination -(α.1 * v.1 + α.2 * v.2) * hsum
    change ((u (V v)).1 + (θ₁ * (u (V v)).1 + θ₂ * (u (V v)).2),
      (u (V v)).2 + (θ₁ * (u (V v)).1 + θ₂ * (u (V v)).2)) = v
    rw [hshift, hres]
    exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
  have hV (v : DiagonalPoint) :
      V v = ((1 - α.1) / n * v.1 + (-α.2 / n) * v.2,
        (-α.1 / n) * v.1 + ((1 - α.2) / n) * v.2) := by
    ext <;> simp [V, coordinateChangeLinearBase, coordinateChangeRescale] <;> ring
  have hdet : (1 - α.1) / n * ((1 - α.2) / n) - (-α.2 / n) * (-α.1 / n) = ρ / n ^ 2 := by
    rw [hρeq]
    ring
  have htransport : (∫ v, d (V v)) = n ^ 2 / ρ * ∫ v, d v := by
    simp_rw [hV]
    rw [plane_integral_linear d hdcont.measurable _ _ _ _ (by rw [hdet]; positivity),
      hdet, inv_div, abs_of_nonneg (by positivity)]
  have hd : (∫ v, d v) = coordinateChangeReferenceIntegral M α F n := by
    have heq (v : DiagonalPoint) : d (V v) =
        ρ⁻¹ * (coordinateChangeCenteredHeight L M v * F (V v)) := by simp only [d, hinv]; ring
    simp_rw [heq, integral_const_mul] at htransport
    change (∫ v, d v) = n⁻¹ ^ 2 * ∫ v, coordinateChangeCenteredHeight L M v * F (V v)
    calc
      (∫ v, d v) = (ρ⁻¹ * ∫ v, coordinateChangeCenteredHeight L M v * F (V v)) /
          (n ^ 2 / ρ) := by
        apply (eq_div_iff_mul_eq (by positivity : n ^ 2 / ρ ≠ 0)).2
        rw [mul_comm, ← htransport]
      _ = _ := by field_simp
  simp_rw [hsplit]
  rw [integral_sub hpi hdi, hp, hd]

private noncomputable def modeSize (m : ℤ × ℤ) : ℝ :=
  1 + |(m.1 : ℝ)| + |(m.2 : ℝ)|

private theorem summable_windowModeMajorant :
    Summable fun i : (ℤ × ℤ) × Bool => modeWeight 3 i.1 ^ 2 * modeSize i.1 ^ 2 := by
  let f : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ 2)⁻¹
  have hf : Summable f := TiltedIsing.Impl.Height.summable_inv_one_add_abs_sq
  let g : ℤ × ℤ → ℝ := fun m => 12 * (f m.1 * f m.2)
  have hg₀ (m : ℤ × ℤ) : 0 ≤ g m := by dsimp [g, f]; positivity
  have hg : Summable g := by
    apply (summable_prod_of_nonneg hg₀).2
    constructor
    · intro x
      simpa only [g, ← mul_assoc] using hf.mul_left (12 * f x)
    · simp only [g, ← mul_assoc, tsum_mul_left]
      simpa only [mul_assoc] using (hf.mul_left 12).mul_right (∑' y, f y)
  have hg' : Summable (fun i : (ℤ × ℤ) × Bool => g i.1) := by
    apply (summable_prod_of_nonneg (fun i => hg₀ i.1)).2
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul, two_mul] using hg.mul_left 2
  refine hg'.of_nonneg_of_le (fun _ => by positivity) fun i => ?_
  let x := |(i.1.1 : ℝ)|
  let y := |(i.1.2 : ℝ)|
  let b := 1 + x ^ 2 + y ^ 2
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hb : 0 < b := by dsimp [b]; positivity
  have hx2 : (1 + x) ^ 2 ≤ 2 * b := by dsimp [b]; nlinarith [sq_nonneg (x - 1)]
  have hy2 : (1 + y) ^ 2 ≤ 2 * b := by dsimp [b]; nlinarith [sq_nonneg (y - 1)]
  have hsize : (1 + x + y) ^ 2 ≤ 3 * b := by
    dsimp [b]
    nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1), sq_nonneg (x - y)]
  have hw : modeWeight 3 i.1 ^ 2 = (b ^ 3)⁻¹ := by
    unfold modeWeight
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    have hbase : (1 + (i.1.1 : ℝ) ^ 2 + (i.1.2 : ℝ) ^ 2) = b := by
      simp [b, x, y, sq_abs]
    rw [hbase, show (-((3 : ℝ)) / 2) * 2 = -3 by norm_num, Real.rpow_neg hb.le]
    norm_num
  rw [hw]
  change (b ^ 3)⁻¹ * (1 + x + y) ^ 2 ≤ 12 * (((1 + x) ^ 2)⁻¹ * ((1 + y) ^ 2)⁻¹)
  rw [inv_mul_eq_div, ← mul_inv, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ (3 * b) * ((2 * b) * (2 * b)) := by gcongr
    _ = _ := by ring

private theorem windowMode_tests
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψone : (∫ x, ψ x) = 1)
    (hχ : IsWindowCutoff χ) (j : ℕ) :
    let e := coordinateChangeEuclideanProductMeasurableEquiv
    let K := e '' (tsupport (χ j) ∪ tsupport ψ)
    IsCompact K ∧ ∃ A : ℝ, 0 < A ∧
      ∀ i : (ℤ × ℤ) × Bool,
        let F : DiagonalPoint → ℝ := pinnedMode 0 ψ χ j i ∘ e.symm
        HasCompactSupport F ∧ (∫ v, F v) = 0 ∧ (∀ v ∉ K, F v = 0) ∧
          ∀ v w, |F v - F w| ≤ A * modeSize i.1 * dist v w := by
  intro e K
  let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] DiagonalPoint :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
      ((LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv)
  have hE (x : EuclideanSpace ℝ (Fin 2)) : E x = e x := rfl
  have hEinv (v : DiagonalPoint) : E.symm v = e.symm v :=
    e.injective (by rw [← hE, E.apply_symm_apply, e.apply_symm_apply])
  let cutoff := χ j ∘ E.symm
  let pin := ψ ∘ E.symm
  have hcχ : HasCompactSupport (χ j) := by
    apply IsCompact.of_isClosed_subset
      ((isCompact_Icc.prod isCompact_Icc : IsCompact
        (Set.Icc (-(2 * ((j : ℝ) + 2))) (2 * ((j : ℝ) + 2)) ×ˢ
         Set.Icc (-(2 * ((j : ℝ) + 2))) (2 * ((j : ℝ) + 2)))).image E.symm.continuous)
      (isClosed_tsupport _)
    intro x hx
    refine ⟨E x, ?_, E.symm_apply_apply x⟩
    have hb := (hχ j).2.2 hx
    exact ⟨⟨(abs_lt.mp (hb 0)).1.le, (abs_lt.mp (hb 0)).2.le⟩,
      ⟨(abs_lt.mp (hb 1)).1.le, (abs_lt.mp (hb 1)).2.le⟩⟩
  have hK : IsCompact K := by
    change IsCompact (e '' _)
    simp_rw [← hE]
    exact (hcχ.union hψc).image E.continuous
  have hχcont : Continuous cutoff := (hχ j).1.continuous.comp E.symm.continuous
  have hcut0 (v : DiagonalPoint) (hv : v ∉ K) : cutoff v = 0 := by
    change χ j (E.symm v) = 0
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hv ⟨E.symm v, Or.inl h, by rw [← hE, E.apply_symm_apply]⟩
  have hpin0 (v : DiagonalPoint) (hv : v ∉ K) : pin v = 0 := by
    change ψ (E.symm v) = 0
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hv ⟨E.symm v, Or.inr h, by rw [← hE, E.apply_symm_apply]⟩
  have hcutc : HasCompactSupport cutoff :=
    HasCompactSupport.of_support_subset_isCompact hK (fun v hv => by
      by_contra h; exact hv (hcut0 v h))
  have hpinc : HasCompactSupport pin :=
    HasCompactSupport.of_support_subset_isCompact hK (fun v hv => by
      by_contra h; exact hv (hpin0 v h))
  have hpinone : ∫ v, pin v = 1 := by
    simp only [pin, Function.comp_apply, hEinv]
    exact ((coordinateChangeEuclideanProduct_measurePreserving).symm.integral_comp' ψ).trans hψone
  obtain ⟨H, hH⟩ := hcutc.exists_bound_of_continuous hχcont
  have hH₀ : 0 ≤ H := (norm_nonneg (cutoff 0)).trans (hH 0)
  obtain ⟨Lχ, hLχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcχ (hχ j).1 (by simp)
  obtain ⟨Lψ, hLψ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψc hψ (by simp)
  let l : ℝ≥0 := ‖E.symm.toContinuousLinearMap‖₊
  have hcutLip : LipschitzWith (Lχ * l) cutoff := hLχ.comp E.symm.toContinuousLinearMap.lipschitzWith
  have hpinLip : LipschitzWith (Lψ * l) pin := hLψ.comp E.symm.toContinuousLinearMap.lipschitzWith
  let J := ∫ v, |cutoff v|
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  let T := 2 * Real.pi / (4 * ((j : ℝ) + 2))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let A := 1 + ((Lχ * l : ℝ≥0) : ℝ) + H * T + J * ((Lψ * l : ℝ≥0) : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨hK, A, hA, ?_⟩
  intro i F
  let phase : DiagonalPoint → ℝ := fun v => T * ((i.1.1 : ℝ) * v.1 + (i.1.2 : ℝ) * v.2)
  let trig := if i.2 then Real.sin else Real.cos
  let b : DiagonalPoint → ℝ := fun v => cutoff v * trig (phase v)
  have htrig : LipschitzWith 1 trig := by
    cases h : i.2 <;> simp [trig, h, Real.lipschitzWith_cos, Real.lipschitzWith_sin]
  have htrigbd (v : DiagonalPoint) : |trig (phase v)| ≤ 1 := by
    cases h : i.2 <;> simp [trig, h, Real.abs_sin_le_one, Real.abs_cos_le_one]
  have hbcont : Continuous b := by
    apply hχcont.mul (htrig.continuous.comp _)
    dsimp [phase]; fun_prop
  have hbc : HasCompactSupport b := hcutc.mul_right
  have hbI : Integrable b := hbcont.integrable_of_hasCompactSupport hbc
  have hbJ : |∫ v, b v| ≤ J := by
    refine (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm b :
      |∫ v, b v| ≤ ∫ v, |b v|).trans ?_
    apply integral_mono hbI.abs (hχcont.abs.integrable_of_hasCompactSupport (hcutc.comp_left abs_zero))
    intro v
    change |b v| ≤ |cutoff v|
    rw [show |b v| = |cutoff v| * |trig (phase v)| by simp [b, abs_mul]]
    simpa using mul_le_mul_of_nonneg_left (htrigbd v) (abs_nonneg (cutoff v))
  have hphase (v w : DiagonalPoint) :
      |phase v - phase w| ≤ T * modeSize i.1 * dist v w := by
    have h1 : |v.1 - w.1| ≤ dist v w := by simp [Prod.dist_eq, Real.dist_eq]
    have h2 : |v.2 - w.2| ≤ dist v w := by simp [Prod.dist_eq, Real.dist_eq]
    rw [show phase v - phase w =
        T * ((i.1.1 : ℝ) * (v.1 - w.1) + (i.1.2 : ℝ) * (v.2 - w.2)) by dsimp [phase]; ring,
      abs_mul, abs_of_nonneg hT]
    calc
      _ ≤ T * (|(i.1.1 : ℝ)| * |v.1 - w.1| + |(i.1.2 : ℝ)| * |v.2 - w.2|) := by
        gcongr
        simpa only [abs_mul] using abs_add_le ((i.1.1 : ℝ) * (v.1 - w.1)) ((i.1.2 : ℝ) * (v.2 - w.2))
      _ ≤ T * (|(i.1.1 : ℝ)| * dist v w + |(i.1.2 : ℝ)| * dist v w) := by gcongr
      _ ≤ _ := by dsimp [modeSize]; nlinarith [mul_nonneg hT (dist_nonneg (x := v) (y := w))]
  have hbLip (v w : DiagonalPoint) :
      |b v - b w| ≤ ((Lχ * l : ℝ≥0) : ℝ) * dist v w + H * (T * modeSize i.1 * dist v w) := by
    have htr : |trig (phase v) - trig (phase w)| ≤ T * modeSize i.1 * dist v w :=
      (by simpa [Real.dist_eq] using htrig.dist_le_mul (phase v) (phase w) :
        |trig (phase v) - trig (phase w)| ≤ |phase v - phase w|).trans (hphase v w)
    have hcv : |cutoff v - cutoff w| ≤ ((Lχ * l : ℝ≥0) : ℝ) * dist v w := by
      simpa [Real.dist_eq] using hcutLip.dist_le_mul v w
    rw [show b v - b w = (cutoff v - cutoff w) * trig (phase v) +
        cutoff w * (trig (phase v) - trig (phase w)) by dsimp [b]; ring]
    calc
      _ ≤ |cutoff v - cutoff w| * |trig (phase v)| +
          |cutoff w| * |trig (phase v) - trig (phase w)| := by
        simpa only [abs_mul] using
          abs_add_le ((cutoff v - cutoff w) * trig (phase v))
            (cutoff w * (trig (phase v) - trig (phase w)))
      _ ≤ _ := by
        have hcw : |cutoff w| ≤ H := by simpa [Real.norm_eq_abs] using hH w
        calc
          _ ≤ (((Lχ * l : ℝ≥0) : ℝ) * dist v w) * 1 +
              H * (T * modeSize i.1 * dist v w) := by gcongr; exact htrigbd v
          _ = _ := by rw [mul_one]
  have hwindow (v : DiagonalPoint) : b v = windowMode χ j i (e.symm v) := by
    have hcoords : (e.symm v 0, e.symm v 1) = v := e.apply_symm_apply v
    have h0 : e.symm v 0 = v.1 := congrArg Prod.fst hcoords
    have h1 : e.symm v 1 = v.2 := congrArg Prod.snd hcoords
    simp only [b, cutoff, Function.comp_apply, hEinv, windowMode, trig, phase, T, h0, h1]
    congr 2
    ring_nf
  have hB : (∫ v, b v) = ∫ x, windowMode χ j i x := by
    simp_rw [hwindow]
    exact (coordinateChangeEuclideanProduct_measurePreserving).symm.integral_comp' _
  have hF : F = fun v => b v - (∫ w, b w) * pin v := by
    funext v
    change pinnedMode 0 ψ χ j i (e.symm v) = _
    have hweight : modeWeight 0 i.1 = 1 := by simp [modeWeight]
    rw [pinnedMode, hweight, one_mul, ← hwindow v, hB]
    rw [show pin v = ψ (e.symm v) by simp only [pin, Function.comp_apply, hEinv]]
  have hsupp (v : DiagonalPoint) (hv : v ∉ K) : F v = 0 := by
    rw [hF]
    simp [b, hcut0 v hv, hpin0 v hv]
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK (fun v hv => by
    by_contra h; exact hv (hsupp v h)), ?_, hsupp, ?_⟩
  · rw [hF, integral_sub hbI ((hψ.continuous.comp E.symm.continuous).integrable_of_hasCompactSupport
      hpinc |>.const_mul _), integral_const_mul, hpinone, mul_one, sub_self]
  · intro v w
    have hpd : |pin v - pin w| ≤ ((Lψ * l : ℝ≥0) : ℝ) * dist v w := by
      simpa [Real.dist_eq] using hpinLip.dist_le_mul v w
    have hsize : 1 ≤ modeSize i.1 := by dsimp [modeSize]; linarith [abs_nonneg (i.1.1 : ℝ), abs_nonneg (i.1.2 : ℝ)]
    have hconst : 0 ≤ ((Lχ * l : ℝ≥0) : ℝ) + J * ((Lψ * l : ℝ≥0) : ℝ) := by positivity
    rw [show F v - F w = (b v - b w) - (∫ z, b z) * (pin v - pin w) by simp only [hF]; ring]
    calc
      _ ≤ |b v - b w| + |∫ z, b z| * |pin v - pin w| := by
        simpa only [← sub_eq_add_neg, abs_neg, abs_mul] using
          abs_add_le (b v - b w) (-((∫ z, b z) * (pin v - pin w)))
      _ ≤ ((Lχ * l : ℝ≥0) : ℝ) * dist v w + H * (T * modeSize i.1 * dist v w) +
          J * (((Lψ * l : ℝ≥0) : ℝ) * dist v w) := by gcongr; exact hbLip v w
      _ ≤ _ := by
        dsimp [A]
        simp only [NNReal.coe_mul] at hconst
        nlinarith only [mul_nonneg (mul_nonneg hconst (sub_nonneg.mpr hsize)) (dist_nonneg (x := v) (y := w)),
          mul_nonneg (zero_le_one.trans hsize) (dist_nonneg (x := v) (y := w))]

/-- Apply the shared test-function bound to the normalized pinned modes of each window. -/
theorem coordinateChangeWindowErrorH3Bound
    (L : StationaryErgodicLozengeLaw) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    CoordinateChangeWindowErrorH3Bound L ψ χ := by
  intro hψ hψc hψone hχ j
  let e := coordinateChangeEuclideanProductMeasurableEquiv
  let K := e '' (tsupport (χ j) ∪ tsupport ψ)
  let majorant : (ℤ × ℤ) × Bool → ℝ := fun i => modeWeight 3 i.1 ^ 2 * modeSize i.1 ^ 2
  have hmajor : Summable majorant := summable_windowModeMajorant
  obtain ⟨hK, A, hA, hmodes⟩ := windowMode_tests ψ χ hψ hψc hψone hχ j
  obtain ⟨B, hB, hshared⟩ := coordinateChangeCenteredError_le_of_sharedLocalization L K hK
  refine ⟨B, A ^ 2 * ∑' i, majorant i, hB, mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => by
    dsimp [majorant]; positivity), ?_⟩
  intro M k C hC hM hE integrand term
  let D := coordinateChangeErrorDensity L M k
  let r := (B + coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M / (k : ℝ) ^ 2) / (k : ℝ)
  have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
  have hr : 0 ≤ r := by
    have hm : 0 ≤ coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M :=
      integral_nonneg fun _ => sq_nonneg _
    dsimp [r]
    positivity
  obtain ⟨hD, _⟩ := coordinateChangeCutError_sq_bound L M hM K hK k (C * (k : ℝ)) hE
  have htests (i : (ℤ × ℤ) × Bool) : Integrable (integrand i) volume ∧
      |∫ x, integrand i x| ≤ A * modeSize i.1 * r := by
    let F : DiagonalPoint → ℝ := pinnedMode 0 ψ χ j i ∘ e.symm
    let c := A * modeSize i.1
    have hc : 0 < c := by dsimp [c, modeSize]; positivity
    obtain ⟨hFc, hFzero, hFoff, hFlip⟩ := hmodes i
    change (∫ v, F v) = 0 at hFzero
    change ∀ v ∉ K, F v = 0 at hFoff
    have hF : LipschitzWith ⟨c, hc.le⟩ F :=
      LipschitzWith.of_dist_le_mul fun v w => by
        rw [Real.dist_eq]
        exact hFlip v w
    let G : DiagonalPoint → ℝ := fun v => c⁻¹ * F v
    have hGoff (v : DiagonalPoint) (hv : v ∉ K) : G v = 0 := by simp [G, hFoff v hv]
    have hGc : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact hK (fun v hv => by
      by_contra h; exact hv (hGoff v h))
    have hGzero : (∫ v, G v) = 0 := by simp [G, integral_const_mul, hFzero]
    have hGlip : LipschitzWith 1 G := by
      apply LipschitzWith.of_dist_le_mul
      intro v w
      simp only [G, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      calc
        _ ≤ c⁻¹ * (c * dist v w) := mul_le_mul_of_nonneg_left (hFlip v w) (inv_nonneg.mpr hc.le)
        _ = _ := by field_simp
    have hDF : Integrable (fun v => D v * F v) volume := by
      have hLpF : MemLp F 2 volume := hF.continuous.memLp_of_hasCompactSupport hFc
      have hi : Integrable (K.indicator D * F) volume := hD.integrable_mul hLpF
      apply hi.congr
      filter_upwards with v
      by_cases hv : v ∈ K <;> simp [hv, hFoff, Pi.mul_apply]
    have hDG : Integrable (fun v => D v * G v) volume := by
      convert hDF.const_mul c⁻¹ using 1
      ext v
      dsimp [G]
      ring
    have hbd : |∫ v, D v * G v| ≤ r := by
      rw [coordinateChangeErrorDensity_integral L M k G hGlip.continuous hGc hDG]
      exact hshared M k C hC hM hE G hGc hGzero hGoff hGlip
    have hcomp (x : EuclideanSpace ℝ (Fin 2)) : integrand i x = D (e x) * F (e x) := by
      simp [integrand, F, D, e, Function.comp_apply]
    have hie := coordinateChangeEuclideanProduct_measurePreserving
    constructor
    · rw [show integrand i = (fun v => D v * F v) ∘ e from funext hcomp]
      exact (hie.integrable_comp_emb e.measurableEmbedding).2 hDF
    · simp_rw [hcomp]
      rw [hie.integral_comp' (fun v => D v * F v)]
      have hscale : (∫ v, D v * F v) = c * ∫ v, D v * G v := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with v
        dsimp [G]
        field_simp
      rw [hscale, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hbd hc.le
  have hterm (i : (ℤ × ℤ) × Bool) : term i ≤ (A ^ 2 * r ^ 2) * majorant i := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (htests i).2 2
    rw [sq_abs] at hsq
    calc
      term i ≤ modeWeight 3 i.1 ^ 2 * (A * modeSize i.1 * r) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by dsimp [majorant]; ring
  have hupper := hmajor.mul_left (A ^ 2 * r ^ 2)
  have hsum := hupper.of_nonneg_of_le (fun i => by dsimp [term]; positivity) hterm
  refine ⟨fun i => (htests i).1, hsum, ?_⟩
  calc
    _ ≤ ∑' i, (A ^ 2 * r ^ 2) * majorant i := hsum.tsum_le_tsum hterm hupper
    _ = _ := by rw [tsum_mul_left]; ring

end TiltedIsing.Impl.Transfer
