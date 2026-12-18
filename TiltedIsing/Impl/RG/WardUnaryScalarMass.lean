-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUnaryScalarPoint
public import TiltedIsing.Impl.RG.WardRootedCarryReadout
import TiltedIsing.Impl.Reference.ReceivingSeries
import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters Packet7R1 TwoBlock

private theorem wardUnaryScalar_measure_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) {f m : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) (hDirs : ∀ l, (dirs l).length ≤ 2)
    (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation] :
    let R := ((2 : ℝ)^j)⁻¹
    ‖scalarPart (partialWick (nativeReceivingCovariance D g L j)
      (substitute (rootedJetWord D L β dirs U)))‖ₑ ≤
      ENNReal.ofReal ((16*(384/Real.pi^2))^(f/2) * R^(f/2 + ordinaryJetOrder dirs)) *
        U.variation Set.univ := by
  classical
  intro R
  let c := packet7InitialRadius D
  let T := c/2*L
  let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let Cov := nativeReceivingCovariance D g L j
  let Y (y : Slots f m) := ExteriorAlgebra.ιMulti ℂ f (fun l =>
    nativeOrdinaryOccurrenceJet c L T amp (β l) ((dirs l).map ![(1,0),(0,1)]) (y (.inl l)))
  let read := (scalarPart (m := irDim c L)).comp ((partialWick Cov).comp substitute.toLinearMap)
  let p (y : Slots f m) := read (Y y)
  let K : ℝ := (16*(384/Real.pi^2))^(f/2) * R^(f/2 + ordinaryJetOrder dirs)
  have hP (y : Slots f m) : ‖p y‖ ≤ K := wardUnaryScalar_point_le D g j hL hz β dirs hDirs (y ∘ Sum.inl)
  have hY (u : Finset (Fin (4*irDim c L))) :
      Measurable (fun y : Slots f m => (basis _).coord u (Y y)) := by
    obtain ⟨hm, -, -⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T amp
      ((basis _).coord u) β (fun l => (dirs l).map ![(1,0),(0,1)])
    exact hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin f ⊕ Fin m))
  have hp : U.Integrable p := by
    refine Integrable.of_bound ?_ K (Filter.Eventually.of_forall hP)
    have hSum : p = fun y => ∑ u, (basis _).coord u (Y y) * read (basis _ u) := by
      funext y
      change read (Y y) = _
      simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] using
        congrArg read ((basis _).sum_repr (Y y)).symm
    rw [hSum]
    exact (Finset.measurable_sum _ (fun u _ => (hY u).mul_const _)).aestronglyMeasurable
  have hSingle (A : Field D L) :
      phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal Cov)
        (fun _ : Fin 1 => splitAlg (substitute A))) = partialWick Cov (substitute A) := by
    rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
    exact (LinearMap.congr_fun (partialWick_eq_external Cov) (substitute A)).symm
  have h := rootedJetWord_cumulant_eq_integral (b := 1) D L
    (fun _ => β) (fun _ => dirs) (fun _ => U) (Matrix.diagonal Cov) scalarPart
  dsimp only at h
  simp only [Fin.eq_zero, hSingle] at h
  change scalarPart (partialWick Cov (substitute (rootedJetWord D L β dirs U))) =
    ∫ᵛ y, p (y 0) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (fun _ : Fin 1 => U)] at h
  have hPair := referenceUV_coefficientProduct_pair (fun _ : Fin 1 => U) (fun _ => p) (fun _ => hp)
  rw [Fin.prod_univ_one] at hPair
  simp only [Fin.prod_univ_one] at hPair
  rw [h, hPair]
  have hm := VectorMeasure.enorm_integral_le_of_enorm_le_const
    (μ := U) (B := ContinuousLinearMap.mul ℝ ℂ) (f := p)
    (Filter.Eventually.of_forall (fun y => (ofReal_norm (p y)) ▸ ENNReal.ofReal_le_ofReal (hP y)))
  simpa only [ContinuousLinearMap.opENorm_mul, mul_one] using hm

/-- Bound the zero-ordinary-order scalar coefficient of a native marked
logarithm on a single rooted word. The fugacity reserve pays all fully
contracted pairs and includes the incoming field divisor. -/
theorem wardUnaryScalar_zeroOrder_mass_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D/2*L))]
    (w : RootedWardWord) :
    let R := ((2 : ℝ)^j)⁻¹
    let T := packet7InitialRadius D/2*L
    let ζ := (nativeDivisor D g j)⁻¹
    let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
    δ ≤ 1 →
    ∀ X : Field D L,
      ‖scalarPart (PowerSeries.coeff 0 (markedStepLogSeries
        (partialWick (nativeReceivingCovariance D g L j)) X
        (substitute (rescaleEven ζ (rootedJetWord D L w.colors w.directions w.coefficient)))))‖ₑ ≤
      ENNReal.ofReal δ * rootedJetMass T κ ρ R w.directions w.coefficient := by
  intro R T ζ δ hδ X
  have hR : 0 < R := by dsimp only [R]; positivity
  letI : Nonempty (Fin w.fields ⊕ Fin w.sources) := ⟨Sum.inl ⟨0,w.positive⟩⟩
  letI := w.finite_variation
  rw [coeff_zero_markedStepLogSeries, rootedJetWord_rescaleEven]
  have hm := wardUnaryScalar_measure_le D g j hL hz w.colors w.directions w.directions_le
    (ζ^(w.fields/2) • w.coefficient)
  rw [VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def] at hm
  refine hm.trans ?_
  have hWeight : w.coefficient.variation Set.univ ≤
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂w.coefficient.variation := by
    simpa only [lintegral_one] using
      (lintegral_mono (μ := w.coefficient.variation) fun y =>
        referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun l => R • y l))
  obtain ⟨n, hn⟩ := w.even
  have hn₀ : 0 < n := by have := w.positive; omega
  have hnHalf : w.fields/2 = n := by omega
  have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hScale :
      ((16*(384/Real.pi^2))^(w.fields/2) * R^(w.fields/2 + ordinaryJetOrder w.directions)) *
        ‖ζ^(w.fields/2)‖ = δ^n * ((ρ * Real.sqrt R)^w.fields * R^(ordinaryJetOrder w.directions)) := by
    have hField : (ρ * Real.sqrt R)^w.fields = (ρ^2*R)^n := by
      rw [hn, ← two_mul, pow_mul, mul_pow, Real.sq_sqrt hR.le]
    rw [hnHalf, hField, norm_pow, pow_add R]
    dsimp only [δ]
    rw [div_pow, mul_pow (16*(384/Real.pi^2) : ℝ), mul_pow (ρ^2)]
    field_simp [hρ.ne']
  have hδn : δ^n ≤ δ := by
    calc
      δ^n ≤ δ^1 := pow_le_pow_of_le_one hδ₀ hδ (by omega)
      _ = δ := pow_one _
  change ENNReal.ofReal ((16*(384/Real.pi^2))^(w.fields/2) *
    R^(w.fields/2 + ordinaryJetOrder w.directions)) *
    (‖ζ^(w.fields/2)‖ₑ * w.coefficient.variation Set.univ) ≤
      ENNReal.ofReal δ * rootedJetMass T κ ρ R w.directions w.coefficient
  unfold rootedJetMass
  rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), hScale,
    ENNReal.ofReal_mul (pow_nonneg hδ₀ _), ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hδn) le_rfl) hWeight

end TiltedIsing.Impl.RG.Weak51.WardMerger
