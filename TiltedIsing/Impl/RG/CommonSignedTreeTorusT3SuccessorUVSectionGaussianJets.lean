-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionTaylorLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # Finite connected Gaussian orders at a mixed Taylor coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped ContDiff FirstSourceGaussianBanach Topology

noncomputable local instance sectionGaussianRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance sectionGaussianSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem gaussianMoment_radialSeries {n d : ℕ}
    (F : Algebra n →L[ℂ] Algebra d) (Y : Algebra n) :
    let p := firstSourceExternalMomentSeries F.toLinearMap Y
    let Z (z : ℂ) := F (NormedSpace.exp (z • Y))
    AnalyticAt ℂ Z 0 ∧
      ∀ k, (k.factorial : ℂ)⁻¹ • iteratedDeriv k Z 0 = PowerSeries.coeff k p := by
  intro p Z
  let u : ℂ →L[ℂ] Algebra n := (ContinuousLinearMap.id ℂ ℂ).smulRight Y
  have hExp : HasFPowerSeriesAt NormedSpace.exp (NormedSpace.expSeries ℂ (Algebra n)) (u 0) := by
    rw [map_zero]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  obtain ⟨r, hr⟩ := hExp.compContinuousLinearMap
  have h := F.comp_hasFPowerSeriesOnBall hr
  refine ⟨h.analyticAt, fun k => ?_⟩
  have hk := h.factorial_smul 1 k
  change k.factorial • F (NormedSpace.expSeries ℂ (Algebra n) k (fun _ => u 1)) =
    iteratedFDeriv ℂ k Z 0 (fun _ => 1) at hk
  rw [← iteratedDeriv_eq_iteratedFDeriv, show u 1 = Y by simp [u],
    NormedSpace.expSeries_apply_eq, map_smul] at hk
  rw [← hk, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by exact_mod_cast k.factorial_ne_zero)]
  simp only [p, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe]

private theorem normalizedLog_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {Z : E → Algebra d} {t₀ : E} (hZ : AnalyticAt ℂ Z t₀)
    (hZ₀ : grassmannScalarPart d (Z t₀) ≠ 0) :
    AnalyticAt ℂ (fun t => finiteVolumeConnectedInteraction
      (((grassmannScalarPart d) (Z t))⁻¹ • Z t)) t₀ := by
  let a := grassmannScalarPart d
  let u (t : E) := (a (Z t))⁻¹ • Z t
  let scalar := (Algebra.linearMap ℂ (Algebra d)).toContinuousLinearMap
  have ha := ((a.toContinuousLinearMap.analyticAt _).comp hZ).inv hZ₀
  have hu : AnalyticAt ℂ u t₀ := by
    apply (((scalar.analyticAt _).comp ha).fun_mul hZ).congr
      (Filter.Eventually.of_forall fun t => ?_)
    change algebraMap ℂ (Algebra d) (a (Z t))⁻¹ * Z t = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  change AnalyticAt ℂ (fun t => finiteVolumeConnectedInteraction (u t)) t₀
  unfold finiteVolumeConnectedInteraction
  apply Finset.analyticAt_fun_sum
  intro r _
  let c : ℂ := (-1) ^ (r - 1) / (r : ℂ)
  apply ((analyticAt_const (v := algebraMap ℂ (Algebra d) c)).fun_mul
    ((hu.fun_sub (analyticAt_const (v := (1 : Algebra d)))).fun_pow r)).congr
    (Filter.Eventually.of_forall fun t => ?_)
  change algebraMap ℂ (Algebra d) c * (u t - 1)^r = c • (u t - 1)^r
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private theorem comp_iteratedFDeriv_eq_partialSum
    {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    {f : A → B} {p : FormalMultilinearSeries ℂ A B} (hf : HasFPowerSeriesAt f p 0)
    {Y : E → A} (hY : AnalyticAt ℂ Y 0) (hY₀ : Y 0 = 0) (k K : ℕ) (hk : k ≤ K) :
    iteratedFDeriv ℂ k (f ∘ Y) 0 =
      iteratedFDeriv ℂ k (fun t => ∑ r ∈ Finset.range (K+1), p r (fun _ => Y t)) 0 := by
  change iteratedFDeriv ℂ k (f ∘ Y) 0 = iteratedFDeriv ℂ k (p.partialSum (K+1) ∘ Y) 0
  let p' : FormalMultilinearSeries ℂ A B := fun r => if r ≤ K then p r else 0
  have hFin : HasFiniteFPowerSeriesOnBall (p.partialSum (K+1)) p' 0 (K+1) 1 := by
    apply HasFiniteFPowerSeriesOnBall.mk'
    · intro r hr
      exact ite_eq_right (by omega)
    · exact zero_lt_one
    · intro y _
      rw [zero_add, FormalMultilinearSeries.partialSum]
      exact Finset.sum_congr rfl fun r hr => by
        rw [show p' r = p r from ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  obtain ⟨q, hq⟩ := hY
  have hf' : HasFPowerSeriesAt f p (Y 0) := by rwa [hY₀]
  have hp' : HasFPowerSeriesAt (p.partialSum (K+1)) p' (Y 0) := by
    rw [hY₀]
    exact hFin.toHasFPowerSeriesOnBall.hasFPowerSeriesAt
  obtain ⟨_, hFull⟩ := hf'.comp hq
  obtain ⟨_, hTrunc⟩ := hp'.comp hq
  have hSame : (p.comp q) k = (p'.comp q) k := by
    simp only [FormalMultilinearSeries.comp]
    apply Finset.sum_congr rfl
    intro c _
    rw [FormalMultilinearSeries.compAlongComposition, FormalMultilinearSeries.compAlongComposition,
      show p' c.length = p c.length from ite_eq_left (c.length_le.trans hk)]
  ext v
  rw [hFull.iteratedFDeriv_eq_sum_of_completeSpace, hTrunc.iteratedFDeriv_eq_sum_of_completeSpace,
    hSame]

/-- At any mixed Taylor coefficient of total order (k), a finite Gaussian
logarithm of an analytic interaction based at zero uses the complete
connected orders through (k). The vacuum is normalized on the same
carrier. The interaction may itself be a connected logarithm, so this
applies also to the second plane stage. -/
theorem uvSection_gaussianLog_iteratedFDeriv_eq_orders
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n d : ℕ}
    (F : Algebra n →L[ℂ] Algebra d) (hF : F 1 = 1)
    (Y : E → Algebra n) (hY : AnalyticAt ℂ Y 0) (hY₀ : Y 0 = 0) (k K : ℕ) (hk : k ≤ K) :
    let a := grassmannScalarPart d
    let Z (t : E) := F (NormedSpace.exp (Y t))
    let c (r : ℕ) (t : E) :=
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (Y t)) r
    iteratedFDeriv ℂ k (fun t => finiteVolumeConnectedInteraction ((a (Z t))⁻¹ • Z t)) 0 =
      iteratedFDeriv ℂ k (fun t => ∑ r ∈ Finset.range (K+1), (c r t - a (c r t) • 1)) 0 := by
  intro a Z c
  let M (B : Algebra n) := F (NormedSpace.exp B)
  let V (B : Algebra n) := finiteVolumeConnectedInteraction ((a (M B))⁻¹ • M B)
  have hM : AnalyticAt ℂ M 0 := (F.analyticAt _).comp (NormedSpace.exp_analytic 0)
  have hM₀ : M 0 = 1 := by simp [M, hF]
  have hV : AnalyticAt ℂ V 0 := normalizedLog_analyticAt hM (by
    rw [hM₀]
    exact (referenceUV_scalarPart_one d).trans_ne one_ne_zero)
  obtain ⟨p, hp⟩ := hV
  have hCoeff (j : ℕ) (B : Algebra n) :
      p j (fun _ => B) =
        let w := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap B) j
        w - a w • 1 := by
    let u : ℂ →L[ℂ] Algebra n := (ContinuousLinearMap.id ℂ ℂ).smulRight B
    have hu : HasFPowerSeriesAt V p (u 0) := by rwa [map_zero]
    obtain ⟨_, h⟩ := hu.compContinuousLinearMap
    have hDiag := h.factorial_smul 1 j
    change j.factorial • p j (fun _ => u 1) = iteratedFDeriv ℂ j
      (fun z : ℂ => V (z • B)) 0 (fun _ => 1) at hDiag
    rw [← iteratedDeriv_eq_iteratedFDeriv, show u 1 = B by simp [u]] at hDiag
    obtain ⟨hAnalytic, hPower⟩ := gaussianMoment_radialSeries F B
    have hZ₀ : F (NormedSpace.exp ((0 : ℂ) • B)) = 1 := by simp [hF]
    have hRead := uvSection_normalizedLog_radialTaylor
      (fun z : ℂ => F (NormedSpace.exp (z • B))) hAnalytic hZ₀ j
    have hMoment : (PowerSeries.mk fun i =>
        (i.factorial : ℂ)⁻¹ • iteratedDeriv i (fun z : ℂ => F (NormedSpace.exp (z • B))) 0) =
        firstSourceExternalMomentSeries F.toLinearMap B := by
      ext i
      rw [PowerSeries.coeff_mk]
      exact hPower i
    simp only [hMoment] at hRead
    change (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun z : ℂ => V (z • B)) 0 = _ at hRead
    rw [← hDiag, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (by exact_mod_cast j.factorial_ne_zero)] at hRead
    exact hRead
  have hSum : (fun t => ∑ r ∈ Finset.range (K+1), p r (fun _ => Y t)) =
      fun t => ∑ r ∈ Finset.range (K+1), (c r t - a (c r t) • 1) := by
    funext t
    exact Finset.sum_congr rfl fun r _ => hCoeff r (Y t)
  exact (comp_iteratedFDeriv_eq_partialSum hp hY hY₀ k K hk).trans
    (congrArg (fun f : E → Algebra d => iteratedFDeriv ℂ k f 0) hSum)

/-- The second Gaussian stage only reads the Taylor coefficients of its
prepared input through the order being tested. This allows a finite
connected expansion of the first stage to be used as its input. -/
theorem uvSection_gaussianLog_iteratedFDeriv_congr_of_inputJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n d : ℕ}
    (F : Algebra n →L[ℂ] Algebra d) (hF : F 1 = 1)
    (Y Y' : E → Algebra n) (hY : AnalyticAt ℂ Y 0) (hY' : AnalyticAt ℂ Y' 0)
    (hY₀ : Y 0 = 0) (hY'₀ : Y' 0 = 0) (k : ℕ)
    (hJet : ∀ r ≤ k, iteratedFDeriv ℂ r Y 0 = iteratedFDeriv ℂ r Y' 0) :
    let a := grassmannScalarPart d
    let M (B : Algebra n) := F (NormedSpace.exp B)
    let V (B : Algebra n) := finiteVolumeConnectedInteraction ((a (M B))⁻¹ • M B)
    iteratedFDeriv ℂ k (V ∘ Y) 0 = iteratedFDeriv ℂ k (V ∘ Y') 0 := by
  intro a M V
  have hM : AnalyticAt ℂ M 0 := (F.analyticAt _).comp (NormedSpace.exp_analytic 0)
  have hM₀ : M 0 = 1 := by simp [M, hF]
  have hV : AnalyticAt ℂ V 0 := normalizedLog_analyticAt hM (by
    rw [hM₀]
    exact (referenceUV_scalarPart_one d).trans_ne one_ne_zero)
  have hVC : ContDiffAt ℂ (k : ℕ∞ω) V (Y 0) := by rw [hY₀]; exact hV.contDiffAt
  have hVC' : ContDiffAt ℂ (k : ℕ∞ω) V (Y' 0) := by rw [hY'₀]; exact hV.contDiffAt
  rw [iteratedFDeriv_comp hVC hY.contDiffAt le_rfl,
    iteratedFDeriv_comp hVC' hY'.contDiffAt le_rfl]
  simp only [hY₀, hY'₀, FormalMultilinearSeries.taylorComp]
  apply Finset.sum_congr rfl
  intro c _
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition]
  exact congrArg (c.compAlongOrderedFinpartition (ftaylorSeries ℂ V 0 c.length))
    (funext fun i => hJet (c.partSize i) (c.partSize_le i))

end TiltedIsing.Impl.RG.Packet3
