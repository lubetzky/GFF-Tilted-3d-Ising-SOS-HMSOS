-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCovariance
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowError
import TiltedIsing.Impl.Sos.ConditionalLocalityImageAveraging

/-! # Decomposing covariance under the actual SOS image and history weights -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical NNReal ENNReal
noncomputable section

local instance sosTotalCovarianceMatchingFintype (n a b : ℕ+) :
    Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _

private theorem sosImageExpectation_abs_sub_le (β : ℝ) {n a b : ℕ+}
    (f g : RootingVolumeTorusTiling n a b → ℝ) :
    |sosImageExpectation β f - sosImageExpectation β g| ≤
      sosImageExpectation β (fun M => |f M - g M|) := by
  let w (M : RootingVolumeTorusTiling n a b) := physicalSosMatchingPartition β M
  let Z := ∑ M, w M
  have hw (M) : 0 ≤ w M := sosImageWeight_nonneg β M
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun M _ => hw M)
  unfold sosImageExpectation
  simp only [tsum_fintype]
  change |(∑ M, w M * f M) / Z - (∑ M, w M * g M) / Z| ≤
    (∑ M, w M * |f M - g M|) / Z
  rw [← sub_div, abs_div, abs_of_nonneg hZ, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply div_le_div_of_nonneg_right _ hZ
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro M _
  rw [abs_mul, abs_of_nonneg (hw M)]

/-- Replacing the two conditional means by their cutoff cylinder
approximations costs at most twice their summed mean absolute errors. -/
theorem sosImageCovariance_error_le
    {n a b : ℕ+} {β : ℝ} (hβ : 0 < β)
    (f g f' g' : RootingVolumeTorusTiling n a b → ℝ)
    (hf : ∀ M, |f M| ≤ 1) (hg' : ∀ M, |g' M| ≤ 1) :
    let avg := sosImageExpectation (n := n) (Θ₁ := a) (Θ₂ := b) β
    let cov (p q : RootingVolumeTorusTiling n a b → ℝ) :=
      avg (fun M => p M * q M) - avg p * avg q
    |cov f g - cov f' g'| ≤
      2 * (avg (fun M => |f M - f' M|) + avg (fun M => |g M - g' M|)) := by
  intro avg cov
  have hmul (x y x' y' : ℝ) (hx : |x| ≤ 1) (hy' : |y'| ≤ 1) :
      |x * y - x' * y'| ≤ |x - x'| + |y - y'| := calc
    _ = |(x - x') * y' + x * (y - y')| := by congr 1 <;> ring
    _ ≤ |x - x'| * |y'| + |x| * |y - y'| := by
      simpa only [abs_mul] using abs_add_le ((x - x') * y') (x * (y - y'))
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy')
      (mul_le_of_le_one_left (abs_nonneg _) hx)
  have hmean (p : RootingVolumeTorusTiling n a b → ℝ) (hp : ∀ M, |p M| ≤ 1) :
      |avg p| ≤ 1 := by
    rw [abs_le]
    exact ⟨by simpa only [sosImageExpectation_const β hβ] using
        sosImageExpectation_mono β hβ (fun M => (abs_le.mp (hp M)).1),
      by simpa only [sosImageExpectation_const β hβ] using
        sosImageExpectation_mono β hβ (fun M => (abs_le.mp (hp M)).2)⟩
  have h₁ := sosImageExpectation_abs_sub_le β (fun M => f M * g M) (fun M => f' M * g' M)
  have h₂ := sosImageExpectation_mono β hβ
    (fun M => hmul (f M) (g M) (f' M) (g' M) (hf M) (hg' M))
  have h₃ := hmul (avg f) (avg g) (avg f') (avg g') (hmean f hf) (hmean g' hg')
  have h₄ := sosImageExpectation_abs_sub_le β f f'
  have h₅ := sosImageExpectation_abs_sub_le β g g'
  have hd : cov f g - cov f' g' =
      (avg (fun M => f M * g M) - avg (fun M => f' M * g' M)) -
        (avg f * avg g - avg f' * avg g') := by dsimp [cov]; ring
  rw [hd]
  apply (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  rw [sosImageExpectation_add] at h₂
  dsimp only [avg] at *
  linarith

/-- The absolute covariance of the joint image and history is bounded
by the source annealed conditional covariance and the covariance of
the two conditional expectations over the reference tiling. -/
theorem sosPhysicalImage_totalCovariance_le
    {n a b : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n a b β)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (f g : ∀ M : RootingVolumeTorusTiling n a b, Finset (SosPhysicalImageComponent B M) → ℝ) :
    let π (M : RootingVolumeTorusTiling n a b) :=
      sosOverlapFullLaw B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) hβ
    let a := fun M => expectation (π M) (f M)
    let b := fun M => expectation (π M) (g M)
    let c := fun M => expectation (π M) (fun X => f M X * g M X)
    |sosImageExpectation β c - sosImageExpectation β a * sosImageExpectation β b| ≤
      sosImageExpectation β (sosPhysicalImageCovariance B hβ f g) +
        |sosImageExpectation β (fun M => a M * b M) -
          sosImageExpectation β a * sosImageExpectation β b| := by
  intro π a b c
  refine (abs_sub_le _ (sosImageExpectation β (fun M => a M * b M)) _).trans ?_
  exact add_le_add (sosImageExpectation_abs_sub_le β c (fun M => a M * b M)) le_rfl

private theorem gasExpectation_event {G : GasTypeCarrier} {z : G.Carrier → NNReal}
    {L : Set G.Carrier} (π : Law z L)
    {D : Type*} [MeasurableSpace D] (f : Finset G.Carrier → D)
    (E : Set D) (hE : MeasurableSet E) :
    ((lawPMF π).map (fun X => f X.val.val)).toMeasure.real E =
      expectation π (fun X => if f X ∈ E then 1 else 0) := by
  let A := GasAllowedFamily (G := G) L
  letI : MeasurableSpace A := ⊤
  letI : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩
  let g : A → D := fun x => f x.val.val
  have hg : Measurable g := fun _ _ => trivial
  rw [Measure.real, PMF.toMeasure_map_apply _ _ _ hg hE, PMF.toMeasure_apply_eq_tsum]
  let v := (g ⁻¹' E).indicator (lawPMF π : A → ℝ≥0∞)
  have hv (x : A) : v x ≠ ⊤ := by
    by_cases he : g x ∈ E
    · rw [show v x = lawPMF π x by simp [v, he]]
      exact (lawPMF π).apply_ne_top x
    · simp [v, he]
  change (∑' x, v x).toReal = _
  rw [ENNReal.tsum_toReal_eq hv]
  apply tsum_congr
  intro x
  change (v x).toReal = probability π x * (if g x ∈ E then 1 else 0)
  by_cases he : g x ∈ E <;> simp [v, he, probability]

/-- Event probabilities in the actual two-step fiber are expectations
of the corresponding indicators on the complete gas family. -/
theorem sosCompleteHistoryPMF_event_eq_gasExpectation
    {n a b : ℕ+} {β : ℝ} {D : Type*} [MeasurableSpace D]
    (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (f : Finset (SosOverlapComponent B φ hφ) → D)
    (E : Set D) (hE : MeasurableSet E) :
    let e := sosHistory_overlapGasEquiv B φ hφ
    ((sosCompleteHistoryPMF B φ hφ hβ).map (fun h => f (e h).val)).toMeasure.real E =
      expectation (sosOverlapFullLaw B φ hφ hβ) (fun X => if f X ∈ E then 1 else 0) := by
  intro e
  let F := sosHistory_overlapFullEquiv B φ hφ
  let π := sosOverlapFullLaw B φ hφ hβ
  change (((lawPMF π).map F.symm).map (fun h => f (e h).val)).toMeasure.real E = _
  rw [PMF.map_comp, ← gasExpectation_event π f E hE]
  apply congrArg (fun p : PMF D => p.toMeasure.real E)
  congr 1
  funext X
  change f (F (F.symm X)).val.val = f X.val.val
  rw [F.apply_symm_apply]

/-- Conditional-event averages for any number of queried lists are
computed in the complete overlap-gas family of the actual atom. -/
theorem sosPhysicalDiagonalMeasure_event_eq_gasExpectation
    {n a b : ℕ+} {β : ℝ} {D : Type*} [MeasurableSpace D]
    (B : SosEnlargedCoefficientScales n a b β)
    (hβpos : 0 < β) (hβ : sosKernelTemperatureThreshold ≤ β)
    (f : ∀ M : RootingVolumeTorusTiling n a b, Finset (SosPhysicalImageComponent B M) → D)
    (E : Set (PhysicalPalmDiagonalData D)) (hE : MeasurableSet E) :
    let decorate (p : SosPhysicalDiagonalHistory n a b) := f p.1
      (sosHistory_overlapGasEquiv B (sosPhysicalImageReference p.1)
        (sosPhysicalImageReference_monotone p.1) p.2).val
    (sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)).real E =
      sosImageExpectation β (fun M : RootingVolumeTorusTiling n a b =>
        expectation (sosOverlapFullLaw B (sosPhysicalImageReference M)
          (sosPhysicalImageReference_monotone M) hβ) (fun X =>
            if (hmsosPhysicalReferenceEdgeField M, f M X) ∈ E then 1 else 0)) := by
  intro decorate
  rw [sosPhysicalDiagonalMeasure_event_eq_imageExpectation B hβpos hβ decorate E hE]
  congr 1
  funext M
  let U : Set D := {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E}
  have hU : MeasurableSet U := (measurable_const.prodMk measurable_id) hE
  exact sosCompleteHistoryPMF_event_eq_gasExpectation B (sosPhysicalImageReference M)
    (sosPhysicalImageReference_monotone M) hβ (f M) U hU

/-- For two events of an actual decorated Gibbs law, the conditional
covariance contribution is exactly the source's gas covariance. The
other contribution is the covariance of the two conditional event
probabilities under the reference tiling law. -/
theorem sosPhysicalDiagonalMeasure_eventCovariance_le
    {n a b : ℕ+} {β : ℝ} {D : Type*} [MeasurableSpace D]
    (B : SosEnlargedCoefficientScales n a b β)
    (hβpos : 0 < β) (hβ : sosKernelTemperatureThreshold ≤ β)
    (decode : ∀ M : RootingVolumeTorusTiling n a b, Finset (SosPhysicalImageComponent B M) → D)
    (E F : Set (PhysicalPalmDiagonalData D)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    let decorate (p : SosPhysicalDiagonalHistory n a b) := decode p.1
      (sosHistory_overlapGasEquiv B (sosPhysicalImageReference p.1)
        (sosPhysicalImageReference_monotone p.1) p.2).val
    let P := sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)
    let f (M : RootingVolumeTorusTiling n a b) (X : Finset (SosPhysicalImageComponent B M)) : ℝ :=
      if (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ E then 1 else 0
    let g (M : RootingVolumeTorusTiling n a b) (X : Finset (SosPhysicalImageComponent B M)) : ℝ :=
      if (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ F then 1 else 0
    let π (M : RootingVolumeTorusTiling n a b) :=
      sosOverlapFullLaw B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) hβ
    let fmean := fun M => expectation (π M) (f M)
    let gmean := fun M => expectation (π M) (g M)
    |P.real (E ∩ F) - P.real E * P.real F| ≤
      sosImageExpectation β (sosPhysicalImageCovariance B hβ f g) +
        |sosImageExpectation β (fun M => fmean M * gmean M) -
          sosImageExpectation β fmean * sosImageExpectation β gmean| := by
  intro decorate P f g π fmean gmean
  have hf : P.real E = sosImageExpectation β fmean :=
    sosPhysicalDiagonalMeasure_event_eq_gasExpectation B hβpos hβ decode E hE
  have hg : P.real F = sosImageExpectation β gmean :=
    sosPhysicalDiagonalMeasure_event_eq_gasExpectation B hβpos hβ decode F hF
  have hp : P.real (E ∩ F) = sosImageExpectation β
      (fun M => expectation (π M) (fun X => f M X * g M X)) := by
    refine (sosPhysicalDiagonalMeasure_event_eq_gasExpectation B hβpos hβ decode
      (E ∩ F) (hE.inter hF)).trans ?_
    apply congrArg (sosImageExpectation β)
    funext M
    apply congrArg (expectation (π M))
    funext X
    by_cases h₁ : (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ E <;>
      by_cases h₂ : (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ F <;>
      simp [f, g, h₁, h₂]
  rw [hp, hf, hg]
  exact sosPhysicalImage_totalCovariance_le B hβ f g

end
end TiltedIsing.Impl.Transfer
end
