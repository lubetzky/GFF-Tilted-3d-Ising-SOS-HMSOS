-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantHessianAverage
public import TiltedIsing.Impl.Transfer.DeletedDeterminantSmoothedMajorant
import Mathlib.Tactic

/-! # Centered-cell quadrature for the regularized log dispersion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set MeasureTheory Topology
open scoped ContDiff

local notation "X" => (ℝ × ℝ)
local notation "Hess" => (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ)
local notation "U" => rgClosedUnitCell
local notation "I" => (Icc (-Real.pi) Real.pi)

private theorem rgFourierProjection_quotient :
    IsQuotientMap rgFourierProjection := by
  let Q := AddCircle (2 * Real.pi)
  have hop : IsOpenMap (fun x : ℝ => (x : Q)) := QuotientAddGroup.isOpenMap_coe
  have hcont : Continuous (fun x : ℝ => (x : Q)) := continuous_quotient_mk'
  exact (hop.prodMap hop).isQuotientMap (hcont.prodMap hcont) rgFourierProjection_surjective

private theorem rgFourierProjection_measurePreserving :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    MeasurePreserving rgFourierProjection (volume.restrict (I ×ˢ I)) volume := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  have hμ : (volume : Measure ℝ).restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) =
      volume.restrict I := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hq := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [hμ] at hq
  have h := hq.prod hq
  rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h

private theorem rgPeriodicHessian_eq_of_projection_eq (f : X → ℝ)
    (hperiod : ∀ x (m n : ℤ), f (x + (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ))) = f x)
    {x y : X} (h : rgFourierProjection x = rgFourierProjection y) :
    iteratedFDeriv ℝ 2 f x = iteratedFDeriv ℝ 2 f y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (x.1 : AddCircle (2*Real.pi)) = y.1 at h₁
  change (x.2 : AddCircle (2*Real.pi)) = y.2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  let b : X := (2*Real.pi*(m : ℝ), 2*Real.pi*(n : ℝ))
  have hxy : x = y + b := by
    rw [zsmul_eq_mul] at hm hn
    apply Prod.ext
    · change x.1 = y.1 + 2*Real.pi*(m : ℝ)
      linarith
    · change x.2 = y.2 + 2*Real.pi*(n : ℝ)
      linarith
  rw [hxy, ← iteratedFDeriv_comp_add_right (f := f) 2 b y]
  congr 2
  exact funext fun p => hperiod p m n

private theorem rgSmoothedLog_contDiff {μ : X → ℂ} (hμ : ContDiff ℝ 3 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 3 (rgQuarticLogRegularization ε ∘ μ) := by
  have hr : ContDiff ℝ 3 (fun p => (μ p).re) := Complex.reCLM.contDiff.comp hμ
  have hi : ContDiff ℝ 3 (fun p => (μ p).im) := Complex.imCLM.contDiff.comp hμ
  have hnorm : ContDiff ℝ 3 (fun p => Complex.normSq (μ p)) := by
    simpa only [Complex.normSq_apply] using (hr.mul hr).add (hi.mul hi)
  have h := (hnorm.pow 2).add (contDiff_const (c := ε^4))
  exact (h.log (fun _ => by positivity)).div_const 4

/-- The complete periodic quadrature for the smoothed dressed symbol.
The same cubic majorant pays the two sampling errors and the averaged
periodic Hessian cancels (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLog_gridQuadrature
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) {H : ℝ} (hH : 0 < H) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    let D := rgDressedFourierDispersion (F.physicalSetup y)
    ∃ C : ℝ, 0 < C ∧ ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → 2*H < (T.scale : ℝ) →
      ∀ (θ : ℝ × ℝ),
        let f := rgQuarticLogRegularization (T.scale : ℝ)⁻¹ ∘ D
        |(∑ k ∈ rgMomentumGrid T.basis θ, f k) -
          ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * ∫ k : FourierTorus, f k| ≤ C := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  intro D
  obtain ⟨C, hC, hmajorant⟩ := rgDressedQuarticLog_cellMajorant F y hH
  refine ⟨C, hC, ?_⟩
  intro T hT hN θ fT
  let ε := (T.scale : ℝ)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by exact_mod_cast T.scale.pos)
  let P := F.physicalSetup y
  let μ := physicalDressedDispersion P
  let f := rgQuarticLogRegularization ε ∘ μ
  have hμ : ContDiff ℝ 3 μ :=
    (F.toSmall.physicalDressedDispersion_isGevreyTwo y).1.of_le (by simp)
  have hf : ContDiff ℝ 3 f := rgSmoothedLog_contDiff hμ hε
  have hproj (x : X) : fT (rgFourierProjection x) = f x := by
    simp only [fT, f, D, μ, P, ε, Function.comp_apply, rgDressedFourierDispersion_projection]
  have hft : Continuous fT := rgFourierProjection_quotient.continuous_iff.mpr
    (by simpa only [Function.comp_def, hproj] using hf.continuous)
  let z (k : FourierTorus) : X := Classical.choose (rgFourierProjection_surjective k)
  have hz (k : FourierTorus) : rgFourierProjection (z k) = k :=
    Classical.choose_spec (rgFourierProjection_surjective k)
  let L := 2*Real.pi*H / (T.scale : ℝ)
  let A := rgCenteredReciprocalCLM T.basis
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hA (e : X) (he : e ∈ U) : ‖A e‖ ≤ L := rgCenteredReciprocalCLM_norm_le T hT he
  let B := rgUnitHessianAverage A hA
  let J (k : FourierTorus) : Hess := iteratedFDeriv ℝ 2 f (z k)
  have hperiod (x : X) (m n : ℤ) :
      f (x + (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ))) = f x := by
    simp only [f, μ, Function.comp_apply, physicalDressedDispersion_periodic]
  have hJ (x : X) : J (rgFourierProjection x) = iteratedFDeriv ℝ 2 f x :=
    rgPeriodicHessian_eq_of_projection_eq f hperiod (hz _)
  have hJc : Continuous J := rgFourierProjection_quotient.continuous_iff.mpr
    (by simpa only [Function.comp_def, hJ] using hf.continuous_iteratedFDeriv (m := 2) (by norm_num))
  have hJintegrable : Integrable J volume :=
    hJc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJzero : (∫ k, J k) = 0 := by
    have hm := integral_map rgFourierProjection_measurePreserving.measurable.aemeasurable
      (μ := (volume : Measure X).restrict (I ×ˢ I)) hJc.aestronglyMeasurable
    rw [rgFourierProjection_measurePreserving.map_eq] at hm
    rw [hm]
    simp_rw [hJ]
    exact rgPeriodicHessian_integral_zero_multilinear f (hf.of_le (by norm_num))
      (fun x => by simpa using hperiod x 1 0) (fun x => by simpa using hperiod x 0 1)
  let Hf (k : FourierTorus) := B (J k)
  have hHf : Continuous Hf := B.continuous.comp hJc
  have hHfzero : (∫ k, Hf k) = 0 := by
    change (∫ k, B (J k)) = 0
    rw [B.integral_comp_comm hJintegrable, hJzero, map_zero]
  let G := rgMomentumGrid T.basis θ
  let σ := (2*Real.pi)^2 / (rgTorusVolume T : ℝ)
  have hV : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hsum (g : FourierTorus → ℝ) (hg : Continuous g) :
      (∫ k, g k) = σ * ∑ k ∈ G, ∫ e in U, g (rgFourierProjection (z k+A e)) := by
    rw [rgIntegral_eq_sum_centeredFourierCells T.basis θ g
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h := rgIntegral_centeredFourierCell_eq_unitAverage T hT hN (z k) g hg.measurable
    rwa [hz] at h
  obtain ⟨m, hm, hmass, hbound⟩ := hmajorant T hT θ
  let error (k : FourierTorus) := (∫ e in U, fT (rgFourierProjection (z k + A e))) - fT k -
    (∫ e in U, Hf (rgFourierProjection (z k + A e))) / 2
  have herr (k : FourierTorus) : |error k| ≤ m k * L^3 := by
    have h := rgCenteredCellAverage_sub_hessianAverage_le f hf A (z k) (hm k) hL hA
      (fun u hu => by simpa only [f, μ, P, ε, hz] using hbound (z k) u hu)
    have hcenter := hproj (z k)
    rw [hz] at hcenter
    simpa only [error, Hf, hJ, hproj, hcenter, B] using h
  have hsumH : (∑ k ∈ G, ∫ e in U, Hf (rgFourierProjection (z k + A e))) = 0 := by
    have h := hsum Hf hHf
    rw [hHfzero, eq_comm, mul_eq_zero] at h
    exact h.resolve_left hσ.ne'
  have hpref :
      ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * (∫ k, fT k) =
        ∑ k ∈ G, ∫ e in U, fT (rgFourierProjection (z k + A e)) := by
    rw [hsum fT hft, ← mul_assoc]
    have h : ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * σ = 1 := by
      dsimp [σ]
      field_simp [hV.ne', Real.pi_ne_zero]
    rw [h, one_mul]
  rw [hpref, ← abs_neg, neg_sub]
  have heq : (∑ k ∈ G, error k) =
      (∑ k ∈ G, ∫ e in U, fT (rgFourierProjection (z k + A e))) - ∑ k ∈ G, fT k := by
    simp only [error, Finset.sum_sub_distrib, ← Finset.sum_div, hsumH, zero_div, sub_zero]
  rw [← heq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun k _ => herr k)).trans (by
      rw [← Finset.sum_mul]
      exact hmass))

end TiltedIsing.Impl.Transfer
end
