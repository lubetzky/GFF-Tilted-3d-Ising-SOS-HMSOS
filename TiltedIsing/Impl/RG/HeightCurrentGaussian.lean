-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentPairing
public import TiltedIsing.Impl.RG.HeightCurrentLimitIngredients
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import TiltedIsing.External.Defs.TranslatePlaneMatching

/-! # Transfer of the annular height cumulants (the proof of Theorem 5.58 [`thm:dimer-height-gff`]) -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Probability

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Frozen height test pairings are measurable in the height field. -/
theorem packet10_heightPairing_measurable (μ : Measure (Packet10Site → ℤ)) (k : ℕ+)
    (F : Plane → ℝ) : Measurable (TiltedIsing.testPairing μ k F) := by
  unfold TiltedIsing.testPairing
  apply Measurable.tsum
  intro x
  exact (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
    (measurable_pi_apply x)).sub_const _).mul_const _

/-- The higher cumulants of the actual annular height pairing tend to zero. -/
theorem packet10_annularHeightHigherCumulant_tendsto_zero
    (ν : StationaryErgodicLozengeLaw) (hP9 : Packet10AnnularEdgeSourceCumulantAt ν)
    (F : 𝓢(Plane, ℝ)) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R)
    (hs : tsupport (logKernelFourierTransform F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R})
    (m : ℕ) (hm : 3 ≤ m) :
    Tendsto (fun k : ℕ+ => realCumulant (hmsosDiagonalHeightLaw ν : Measure _)
      (TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F) m) atTop (𝓝 0) := by
  obtain ⟨S, a, ha, hpair⟩ := packet10_annularHeightCurrentProfileTransfer F hε hR hs
  have ha' : Packet10UniformAnnularEdgeProfiles ε R S (fun _ : Fin m => a) :=
    ⟨ha.1, ha.2.1, ha.2.2.1, fun _ => ha.2.2.2.1 0, fun p n _ => ha.2.2.2.2 p n 0⟩
  refine (packet10_edgeSourceHigherCumulant_tendsto_zero ν hP9 a m hm ε R S ha').congr' ?_
  filter_upwards [hpair] with k hk
  let μ : Measure (Packet10Site → ℤ) := hmsosDiagonalHeightLaw ν
  let X := TiltedIsing.testPairing μ k F
  have hX : Measurable X := packet10_heightPairing_measurable μ k F
  have hM : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hμ : μ = ν.measure.map matchingHeight := ProbabilityMeasure.toMeasure_map _
  change realCumulant ν.measure (packet10EdgeSourceObservable ν a k) m = realCumulant μ X m
  unfold realCumulant
  congr 1
  funext n
  rw [hμ, integral_map hM.aemeasurable (hX.pow_const n).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun M => by dsimp [X, μ]; rw [hk ν M])

/-- Every edge observable is bounded and centered under the same stationary law. -/
theorem packet10_edgeSource_moments (ν : StationaryErgodicLozengeLaw)
    (a : EdgeSourceProfiles) (k : ℕ+) :
    (∀ m : ℕ, MemLp (packet10EdgeSourceObservable ν a k) m ν.measure) ∧
      (∫ M, packet10EdgeSourceObservable ν a k M ∂ν.measure) = 0 := by
  letI : IsProbabilityMeasure ν.measure := ν.probability
  let ρ := lozengeOrientationDensity ν
  let C := 1 + ∑ r, |ρ r|
  let A (z : Packet10Site × Fin 3) := smoothEdgeAmplitude a k z.1 z.2
  let W (z : Packet10Site × Fin 3) : Set PlaneHoneycombMatching :=
    {M | M.val (blackVertex z.1) = z.2}
  let B (z : Packet10Site × Fin 3) : PlaneHoneycombMatching → ℝ :=
    fun M => A z * ((W z).indicator 1 M - ρ z.2)
  have hW (z) : MeasurableSet (W z) := orientation_event_measurable _ _
  have hB (z) : Measurable (B z) := by
    have hi : Measurable ((W z).indicator (1 : PlaneHoneycombMatching → ℝ)) :=
      Measurable.indicator measurable_const (hW z)
    exact measurable_const.mul (hi.sub_const _)
  have hC (r : Fin 3) : 1 + |ρ r| ≤ C :=
    add_le_add_right (Finset.single_le_sum (fun i _ => abs_nonneg (ρ i)) (Finset.mem_univ r)) 1
  have hCb (z) (M) : ‖B z M‖ ≤ ‖A z‖ * C := by
    rw [show B z M = A z * ((W z).indicator 1 M - ρ z.2) from rfl, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have h : ‖(W z).indicator (1 : PlaneHoneycombMatching → ℝ) M‖ ≤ 1 := by
      by_cases hm : M ∈ W z <;> simp [hm]
    exact (add_le_add_left h ‖ρ z.2‖).trans (by simpa [Real.norm_eq_abs] using hC z.2)
  have hA : Summable (fun z => ‖A z‖) := by
    have h := (smooth_edge_source_equations a (fun _ _ => true) (fun _ => 0)).1 k
    simpa [A] using h
  have hbound : Summable (fun z => ‖A z‖ * C) := hA.mul_right C
  have hI (z) : Integrable (B z) ν.measure :=
    Integrable.of_bound (hB z).aestronglyMeasurable _ (Eventually.of_forall (hCb z))
  have hBnorm : Summable (fun z => ∫ M, ‖B z M‖ ∂ν.measure) := by
    apply hbound.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro z
    have h := integral_mono (hI z).norm (integrable_const (‖A z‖ * C)) (hCb z)
    simpa using h
  have hev (M) : packet10EdgeSourceObservable ν a k M = ∑' z, B z M := by
    apply tsum_congr
    intro z
    have hI : (if packet10EdgeSourceIndicators M z.1 z.2 then (1 : ℝ) else 0) =
        (W z).indicator 1 M := by
      by_cases hz : M ∈ W z
      · rw [Set.indicator_of_mem hz]
        simp [packet10EdgeSourceIndicators, show M.val (blackVertex z.1) = z.2 from hz]
      · rw [Set.indicator_of_notMem hz]
        simp [packet10EdgeSourceIndicators, show M.val (blackVertex z.1) ≠ z.2 from hz]
    change A z * (_ - ρ z.2) = B z M
    rw [hI]
  have hM : Measurable (packet10EdgeSourceObservable ν a k) := by
    rw [funext hev]
    exact Measurable.tsum hB
  constructor
  · intro m
    apply MemLp.of_bound hM.aestronglyMeasurable (∑' z, ‖A z‖ * C)
    filter_upwards with M
    rw [hev]
    have hs := hbound.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => hCb z M)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun z => hCb z M) hbound)
  · simp_rw [hev]
    rw [← integral_tsum_of_summable_integral_norm hI hBnorm]
    suffices hz : ∀ z, ∫ M, B z M ∂ν.measure = 0 by simp [hz]
    intro z
    have hz : ν.measure.real (W z) = ρ z.2 := by
      let U : Set PlaneHoneycombMatching := {M | M.val (blackVertex (0, 0)) = z.2}
      have he : W z = TiltedIsing.Impl.Dimers.translatePlaneMatching (-z.1) ⁻¹' U := by
        ext M
        simp only [W, U, mem_ofPred_eq, mem_preimage, TiltedIsing.Impl.Dimers.translatePlaneMatching,
          blackVertex, translateHex, neg_neg]
        rw [show ((0, 0) : Packet10Site) = 0 from rfl, zero_add]
      rw [he]
      unfold Measure.real
      rw [ν.stationary_set _ _ (orientation_event_measurable _ _)]
      rfl
    have hconst : Integrable ((W z).indicator (1 : PlaneHoneycombMatching → ℝ)) ν.measure :=
      (integrable_const 1).indicator (hW z)
    change ∫ M, A z * ((W z).indicator 1 M - ρ z.2) ∂ν.measure = 0
    rw [integral_const_mul, integral_sub hconst (integrable_const _),
      integral_indicator_one (hW z), integral_const]
    simp [hz, smul_eq_mul]

/-- The scalar Gaussian limit for an annular test with the second-moment convergence supplied
and the higher edge cumulants supplied. -/
theorem packet10_annularHeightGaussian_of_secondMoment_and_P9
    (ν : StationaryErgodicLozengeLaw) (hP9 : Packet10AnnularEdgeSourceCumulantAt ν)
    (F : 𝓢(Plane, ℝ)) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R)
    (hs : tsupport (logKernelFourierTransform F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R})
    (V : ℝ) (hX₂ : Tendsto (fun k : ℕ+ => ∫ h,
      (TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F h) ^ 2
        ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop (𝓝 V)) :
    TendstoInDistribution (fun k : ℕ+ =>
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F) atTop id
      (fun _ => (hmsosDiagonalHeightLaw ν : Measure _)) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨S, a, ha, hpair⟩ := packet10_annularHeightCurrentProfileTransfer F hε hR hs
  letI : IsProbabilityMeasure ν.measure := ν.probability
  let μ : Measure (Packet10Site → ℤ) := hmsosDiagonalHeightLaw ν
  letI : IsProbabilityMeasure μ := (hmsosDiagonalHeightLaw ν).prop
  let X (k : ℕ+) := TiltedIsing.testPairing μ k F
  let Y (k : ℕ+) := packet10EdgeSourceObservable ν a k
  have hX (k : ℕ+) : Measurable (X k) := packet10_heightPairing_measurable μ k F
  have hM : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hmap : μ = ν.measure.map matchingHeight := ProbabilityMeasure.toMeasure_map _
  have hYvar : Tendsto (fun k : ℕ+ => Var[Y k; ν.measure]) atTop (𝓝 V) := by
    refine hX₂.congr' ?_
    filter_upwards [hpair] with k hk
    have he (M : PlaneHoneycombMatching) : X k (matchingHeight M) = Y k M := hk ν M
    rw [variance_eq_sub ((packet10_edgeSource_moments ν a k).1 2),
      (packet10_edgeSource_moments ν a k).2, zero_pow (by decide : 2 ≠ 0), sub_zero]
    change (∫ h, X k h ^ 2 ∂μ) = ∫ M, Y k M ^ 2 ∂ν.measure
    rw [hmap, integral_map hM.aemeasurable ((hX k).pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun M => congrArg (fun y : ℝ => y ^ 2) (he M))
  have hV : 0 ≤ V := ge_of_tendsto' hYvar fun k => variance_nonneg _ _
  let e := OrderIso.pnatIsoNat
  have hc (m : ℕ) (hm : 3 ≤ m) :
      Tendsto (fun k : ℕ+ => realCumulant ν.measure (Y k) m) atTop (𝓝 0) :=
    packet10_edgeSourceHigherCumulant_tendsto_zero ν hP9 a m hm ε R S
      ⟨ha.1, ha.2.1, ha.2.2.1, fun _ => ha.2.2.2.1 0, fun p n _ => ha.2.2.2.2 p n 0⟩
  have hgauss := tendstoInDistribution_gaussian_of_cumulants
    (fun _ : ℕ => ν.measure) (fun n => Y (e.symm n)) (a := 0) (V := V.toNNReal)
    (fun n m => (packet10_edgeSource_moments ν a (e.symm n)).1 m)
    (by simp_rw [Y, fun k => (packet10_edgeSource_moments ν a k).2]; exact tendsto_const_nhds)
    (by simpa only [Real.coe_toNNReal _ hV, Function.comp_def] using hYvar.comp e.symm.tendsto_atTop)
    (fun m hm => (hc m hm).comp e.symm.tendsto_atTop)
  refine ⟨fun k => (hX k).aemeasurable, measurable_id.aemeasurable, ?_⟩
  refine (hgauss.tendsto.comp e.tendsto_atTop).congr' ?_
  filter_upwards [hpair] with k hk
  apply Subtype.ext
  change ν.measure.map (Y (e.symm (e k))) = μ.map (X k)
  rw [OrderIso.symm_apply_apply, hmap, Measure.map_map (hX k) hM]
  congr 1
  exact funext fun M => (hk ν M).symm

/-- Step (v) for one annular test. The Gaussian may be degenerate. -/
theorem packet10_annularHeightGaussian_of_packets8_and9
    (ν : StationaryErgodicLozengeLaw) (AD : Plane ≃ₗ[ℝ] Plane)
    (hP8 : Packet10HeightCovarianceAt ν AD) (hP9 : Packet10AnnularEdgeSourceCumulantAt ν)
    (F : 𝓢(Plane, ℝ)) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R)
    (hs : tsupport (logKernelFourierTransform F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) :
    ∃ aStar : ℝ, ∃ Ld : Plane ≃ₗ[ℝ] Plane,
      HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν) aStar AD Ld ∧
      TendstoInDistribution (fun k : ℕ+ =>
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F) atTop id
        (fun _ => (hmsosDiagonalHeightLaw ν : Measure _))
        (gaussianReal 0 (diagonalHeightFourierCovariance aStar AD F F).re.toNNReal) := by
  obtain ⟨aStar, Ld, hparams, _, htested, _⟩ := hP8
  let V := (diagonalHeightFourierCovariance aStar AD F F).re
  have hF : (∫ u, F u) = 0 := by
    have hz : logKernelFourierTransform F 0 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => by
        have h := (hs hz).1
        simpa [norm_zero, not_le.mpr hε] using h)
    rw [logKernelFourierTransform_zero] at hz
    exact Complex.ofReal_eq_zero.mp hz
  have hX₂ : Tendsto (fun k : ℕ+ => ∫ h,
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F h ^ 2
        ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop (𝓝 V) := by
    have h := (Complex.continuous_re.tendsto _).comp (htested F F hF hF).2
    simpa only [Function.comp_def, Complex.ofReal_re, pow_two, V] using h
  exact ⟨aStar, Ld, hparams,
    packet10_annularHeightGaussian_of_secondMoment_and_P9 ν hP9 F hε hR hs V hX₂⟩

end TiltedIsing.Impl.RG.Weak51
