-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalControl
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
import TiltedIsing.Impl.RG.SharpTwoEdgeWardRiemannSum
import Mathlib.Tactic

/-! # A common momentum section for the two absorbed planar lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge MeasureTheory Transfer Weak51
open scoped Topology

/-- The external multiplier is exactly one where the moving
outer slow covariance is active, including a periodic representative
of that support. -/
theorem vacuumPlanarSection_external_eq_one_of_movingSupport
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hF : F.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ d)
    (hboundary : 2 * d < firstIntegrationBoundaryScale w)
    (hsep : 6 * d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (k : ℝ × ℝ) (hk : physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0) :
    firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * d) k = 1 := by
  obtain ⟨t, m, n, hshift, hr⟩ := firstStepFamilyMoving_support_lift F z k hk
  have hp : Complex.equivRealProd (F.source.chart.p 0) = liquidRootPlus w := by
    simp [hF, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  have hm : Complex.equivRealProd (F.source.chart.p 1) = liquidRootMinus w := by
    simp [hF, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  rw [hp, hm] at hr
  have hball : ‖t - liquidRootPlus w‖ ≤ 2 * d ∨ ‖t - liquidRootMinus w‖ ≤ 2 * d :=
    hr.imp (fun h => h.trans (hscale.trans (by linarith)))
      (fun h => h.trans (hscale.trans (by linarith)))
  rw [hshift]
  exact firstStepFamilyPeriodicExternal_one_of_lift w firstParametersProfile.support
    firstParametersProfile.plateau (by positivity) hboundary (by linarith) t m n hball

/-- The unabsorbed diagonal sampled at a relative momentum. The two
cutoffs use the same sites and the same compensator. -/
@[expose] noncomputable def vacuumPlanarSectionDiagonal
    (O : AdaptedInfraredCutoffData) (j w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  ((adaptedInfraredCutoff O 0 q -
      nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q : ℝ) : ℂ) /
    localDispersion O.shell w q

/-- The relative-momentum symbol of the common compensating jet. -/
@[expose] noncomputable def vacuumPlanarSectionJet
    (P : PhysicalDispersionSetup) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q

/-- On a momentum section the diagonal absorption is the physical local
correction. This also covers the inactive part of the common band. -/
theorem vacuumPlanarSectionDiagonal_absorb
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (j w : Fin 2)
    (q : ℝ × ℝ) :
    let C := vacuumPlanarSectionDiagonal O j w q
    C / (1 + C * vacuumPlanarSectionJet P w q) = physicalTorusUVLocalCorrection P O j w q := by
  intro C
  let b : ℂ := ((adaptedInfraredCutoff O 0 q -
    nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q : ℝ) : ℂ)
  let D := localDispersion O.shell w q
  let J := vacuumPlanarSectionJet P w q
  change (b / D) / (1 + b / D * J) = b / (D + b * J)
  by_cases hD : D = 0
  · have hb : b = 0 := by
      have h := physicalTorusUVCutoffs_eq_of_localZero O j w q hD
      simp [b, h]
    simp [hb]
  have hfactor : 1 + b / D * J = (D + b * J) / D := by
    rw [add_div, div_self hD]
    ring
  rw [hfactor, div_div_div_cancel_right₀ hD]

/-- The same finite rectangle is used for both cutoffs and both flavours.
The radius is in the product norm of the relative momentum. -/
@[expose] noncomputable def vacuumPlanarSectionModes (R h : ℝ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ⌈R / h⌉
  Finset.Icc (-m) m ×ˢ Finset.Icc (-m) m

private theorem mem_sectionModes_of_norm_le {R h : ℝ} (hh : 0 < h) (k : ℤ × ℤ)
    (hk : ‖(h * (k.1 : ℝ), h * (k.2 : ℝ))‖ ≤ R) :
    k ∈ vacuumPlanarSectionModes R h := by
  let m : ℤ := ⌈R / h⌉
  have hm : R / h ≤ (m : ℝ) := Int.le_ceil _
  have hi (a : ℤ) (ha : ‖h * (a : ℝ)‖ ≤ R) : a ∈ Finset.Icc (-m) m := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh] at ha
    have hab : |(a : ℝ)| ≤ (m : ℝ) := ((le_div_iff₀ hh).2
      (by simpa only [mul_comm] using ha : |(a : ℝ)| * h ≤ R)).trans hm
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp hab
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast ha₁
    · exact_mod_cast ha₂
  rw [vacuumPlanarSectionModes, Finset.mem_product]
  exact ⟨hi _ ((norm_fst_le _).trans hk), hi _ ((norm_snd_le _).trans hk)⟩

/-- The finite sampled absorbed pairing, including the Fourier weights
on the two slow legs. The phase of the moving zero is kept outside the
relative Fourier sum, as in the bare planar row. -/
@[expose] noncomputable def vacuumPlanarSectionLine
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (R h : ℝ) (j w : Fin 2) (x : ℝ × ℝ) : ℂ :=
  ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) : ℂ) * (h : ℂ) ^ 2 *
    ∑ k ∈ vacuumPlanarSectionModes R h,
      let q : ℝ × ℝ := (h * (k.1 : ℝ), h * (k.2 : ℝ))
      let C := vacuumPlanarSectionDiagonal O j w q
      C / (1 + C * vacuumPlanarSectionJet P w q) *
        Complex.exp (Complex.I * (momentumPairing q x : ℂ))

/-- A fixed momentum mesh has spatial aliases on the relative lattice.
The mesh limit is therefore taken on a fixed endpoint window. -/
theorem vacuumPlanarSectionLine_alias
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (R : ℝ)
    (N : ℕ) (hN : N ≠ 0) (j w : Fin 2) (a : ℤ) :
    vacuumPlanarSectionLine P O R (2 * Real.pi / N) j w ((N : ℝ) * a, 0) =
      vacuumPlanarSectionLine P O R (2 * Real.pi / N) j w 0 := by
  let h := 2 * Real.pi / (N : ℝ)
  unfold vacuumPlanarSectionLine
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  let q : ℝ × ℝ := (h * (k.1 : ℝ), h * (k.2 : ℝ))
  have hphase : momentumPairing q ((N : ℝ) * a, 0) =
      ((k.1 * a : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp [q, h, momentumPairing]
    push_cast
    field_simp [show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hN]
    <;> ring
  have he : Complex.exp (Complex.I * (momentumPairing q ((N : ℝ) * a, 0) : ℂ)) = 1 := by
    rw [hphase]
    convert Complex.exp_int_mul_two_pi_mul_I (k.1 * a) using 1
    push_cast
    ring
  change _ * Complex.exp (Complex.I * (momentumPairing q ((N : ℝ) * a, 0) : ℂ)) =
    _ * Complex.exp (Complex.I * (momentumPairing q 0 : ℂ))
  rw [he]
  simp [momentumPairing]

/-- A nonzero sampled local entry cannot have a summable spatial
envelope even on a single ray of aliases at that mesh. -/
theorem vacuumPlanarSectionLine_not_summable_on_aliases
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (R : ℝ)
    (N : ℕ) (hN : N ≠ 0) (j w : Fin 2)
    (hne : vacuumPlanarSectionLine P O R (2 * Real.pi / N) j w 0 ≠ 0) :
    ¬ Summable (fun k : ℕ =>
      ‖vacuumPlanarSectionLine P O R (2 * Real.pi / N) j w
        ((N : ℝ) * ((k : ℤ) : ℝ), 0)‖) := by
  intro h
  simp_rw [vacuumPlanarSectionLine_alias P O R N hN] at h
  have hzero : ‖vacuumPlanarSectionLine P O R (2 * Real.pi / N) j w 0‖ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero
  exact hne (norm_eq_zero.mp hzero)

private theorem localCorrection_norm_support (O : AdaptedInfraredCutoffData)
    {I : ℝ} (hI : 0 ≤ I) (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    {q : ℝ × ℝ} (hq : momentumNorm (O.A q) ≤ 2 * O.shell.dStar.val) :
    ‖q‖ ≤ I * (2 * O.shell.dStar.val) := calc
  ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
  _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ := O.A.symm.toContinuousLinearMap.le_opNorm _
  _ ≤ I * (2 * O.shell.dStar.val) :=
    mul_le_mul hmap ((momentumProductNorm_le _).trans hq) (norm_nonneg _) hI

/-- The pointwise chart reserve makes each finite diagonal absorption
well defined, including the modes where the unabsorbed covariance is zero. -/
theorem vacuumPlanarSectionFactor_ne_zero_of_chartBounds
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hsP : P.s0 = O.shell.dStar)
    (hparam : physicalChartParameterNorm P.y ≤ O.shell.dStar.val)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j w : Fin 2) (q : ℝ × ℝ) :
    1 + vacuumPlanarSectionDiagonal O j w q * vacuumPlanarSectionJet P w q ≠ 0 := by
  let χ := adaptedInfraredCutoff O 0 q
  let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q
  let b : ℂ := ((χ - ν : ℝ) : ℂ)
  let D := localDispersion O.shell w q
  let J := vacuumPlanarSectionJet P w q
  change 1 + (b / D) * J ≠ 0
  by_cases hχ : χ = ν
  · have hb : b = 0 := by simp [b, hχ]
    simp [hb]
  have hD : D ≠ 0 := fun hd => hχ (physicalTorusUVCutoffs_eq_of_localZero O j w q hd)
  have hq := cutoffDifference_window O j hχ
  have hL := (physicalTorusUVLocalCorrection_control_of_chartBounds P O hsP hparam I E hI hE
    hmap hderiv hcapD hcapJ j w).2.2.2 q hq
  have hn : D + b * J ≠ 0 :=
    norm_pos_iff.mp ((div_pos O.shell.dStar.property (by norm_num)).trans_le hL)
  have hfactor : 1 + b / D * J = (D + b * J) / D := by
    rw [add_div, div_self hD]
    ring
  rw [hfactor]
  exact div_ne_zero hn hD

/-- A common family of finite momentum sections converges to the
absorbed local planar pairing, for either cutoff and any fixed
displacement. The slow momenta are sampled before absorption. -/
theorem vacuumPlanarSectionLine_tendsto_of_chartBounds
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hsP : P.s0 = O.shell.dStar)
    (hparam : physicalChartParameterNorm P.y ≤ O.shell.dStar.val)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j w : Fin 2) (x : ℝ × ℝ) :
    let R := I * (2 * O.shell.dStar.val)
    Tendsto (fun h => vacuumPlanarSectionLine P O R h j w x) (𝓝[>] 0)
      (𝓝 (shellInverseFourierInterpolation (physicalTorusUVLocalCorrection P O j w) x)) := by
  intro R
  let s := O.shell.dStar.val
  let G := physicalTorusUVLocalCorrection P O j w
  let f (q : ℝ × ℝ) := G q * Complex.exp (Complex.I * (momentumPairing q x : ℂ))
  let a : ℂ := ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) : ℂ)
  obtain ⟨hG, hsupport, hbound, _⟩ :=
    physicalTorusUVLocalCorrection_control_of_chartBounds P O hsP hparam I E hI hE
      hmap hderiv hcapD hcapJ j w
  have hf : Continuous f := hG.continuous.mul (by fun_prop [momentumPairing])
  have hr (q : ℝ × ℝ) (hq : G q ≠ 0) : ‖q‖ ≤ R :=
    localCorrection_norm_support O hI.le hmap (hsupport hq).2
  have hnorm (q : ℝ × ℝ) : ‖f q‖ = ‖G q‖ := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hnon : 0 ≤ 16 / s := div_nonneg (by norm_num) O.shell.dStar.property.le
  have hmajor (q : ℝ × ℝ) :
      ‖f q‖ ≤ ((16 / s) * Real.exp (2 * R ^ 2)) * Real.exp (-(1 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
    rw [hnorm]
    by_cases hq : G q = 0
    · rw [hq, norm_zero]
      exact mul_nonneg (mul_nonneg hnon (Real.exp_nonneg _)) (Real.exp_nonneg _)
    have hq' := hr q hq
    have h₁ : |q.1| ≤ R := (norm_fst_le q).trans hq'
    have h₂ : |q.2| ≤ R := (norm_snd_le q).trans hq'
    have hsq : q.1 ^ 2 + q.2 ^ 2 ≤ 2 * R ^ 2 := by
      have h₁' := pow_le_pow_left₀ (abs_nonneg q.1) h₁ 2
      have h₂' := pow_le_pow_left₀ (abs_nonneg q.2) h₂ 2
      rw [sq_abs] at h₁' h₂'
      linarith
    calc
      ‖G q‖ ≤ 16 / s := hbound q
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right hnon (Real.one_le_exp (by linarith))
  have h := (latticeRiemannSum_tendsto f hf _ 1 one_pos hmajor).const_mul a
  have hlim : a * (∫ q, f q) = shellInverseFourierInterpolation G x := by
    rw [shellInverseFourierInterpolation, Complex.real_smul, ← Measure.volume_eq_prod]
    simp only [a, f, Complex.ofReal_inv]
  rw [hlim] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  unfold vacuumPlanarSectionLine
  simp_rw [vacuumPlanarSectionDiagonal_absorb]
  have hsum : (∑' k : ℤ × ℤ, f (t * (k.1 : ℝ), t * (k.2 : ℝ))) =
      ∑ k ∈ vacuumPlanarSectionModes R t, f (t * (k.1 : ℝ), t * (k.2 : ℝ)) := by
    apply tsum_eq_sum
    intro k hk
    have hz : G (t * (k.1 : ℝ), t * (k.2 : ℝ)) = 0 := by
      by_contra hz
      exact hk (mem_sectionModes_of_norm_le ht' k (hr _ hz))
    simp [f, hz]
  rw [hsum]
  change a * ((t : ℂ) ^ 2 * _) = a * (t : ℂ) ^ 2 * _
  rw [mul_assoc]

/-- The original spatial fast row plus the finite slow pairing at both
moving zeros. The same sample rectangle is used at zero and one. -/
@[expose] noncomputable def physicalVacuumPlanarSectionRow
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (R h : ℝ) (j : Fin 2) (x : HexCoord) : ℂ :=
  dressedSourceFastSpatialMatrixElement F z x +
    ∑ w : Fin 2, Complex.exp (Complex.I * (momentumPairing (O.shell.p w) (x.1,x.2) : ℂ)) *
      vacuumPlanarSectionLine (sourceFastSetup F z) O R h j w (x.1,x.2)

/-- Pointwise convergence on the original site carrier for the two
physical covariances used by the bare vacuum histories. -/
theorem physicalVacuumPlanarSectionRow_tendsto_of_chartBounds
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData)
    (hsP : (sourceFastSetup F z).s0 = O.shell.dStar)
    (hparam : physicalChartParameterNorm (sourceFastSetup F z).y ≤ O.shell.dStar.val)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) (x : HexCoord) :
    let R := I * (2 * O.shell.dStar.val)
    Tendsto (fun h => physicalVacuumPlanarSectionRow F z O R h j x) (𝓝[>] 0)
      (𝓝 (physicalVacuumNativeLatticeRow F z O j x)) := by
  intro R
  unfold physicalVacuumPlanarSectionRow physicalVacuumNativeLatticeRow
  apply Tendsto.add tendsto_const_nhds
  apply tendsto_finsetSum
  intro w _
  exact (vacuumPlanarSectionLine_tendsto_of_chartBounds (sourceFastSetup F z) O hsP
    hparam I E hI hE hmap hderiv hcapD hcapJ j w (x.1,x.2)).const_mul _

/-- The common mesh and both absorption reserves can be chosen using
the uniform support bound before choosing a moving member. -/
theorem physicalVacuumPlanarSection_uniform_of_supportBound
    (B : ℝ) (hB : 0 < B) :
    ∃ cap I : ℝ, 0 < cap ∧ 0 < I ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ cap →
      ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
      S2PhysicalChart F z O →
      let R := I * (2 * O.shell.dStar.val)
      (∀ j w q, 1 + vacuumPlanarSectionDiagonal O j w q *
        vacuumPlanarSectionJet (sourceFastSetup F z) w q ≠ 0) ∧
      (∀ j x, Tendsto (fun h => physicalVacuumPlanarSectionRow F z O R h j x) (𝓝[>] 0)
        (𝓝 (physicalVacuumNativeLatticeRow F z O j x))) := by
  obtain ⟨I, M, S₀, A, R, E, Q, hI, _, hS₀, _, _, hE, _, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E) * (2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  refine ⟨min S₀ (min capD capJ), I, lt_min hS₀ (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity)), hI, ?_⟩
  intro w F hw hsup hcap z O hO radius
  obtain ⟨hmap, _, hjets, _⟩ :=
    hcharts w F hw hsup (hcap.trans (min_le_left _ _)) z O hO
  have hs : O.shell.dStar = F.s₀ := hO.1
  have hsP : (sourceFastSetup F z).s0 = O.shell.dStar := hs.symm
  have hderiv q : ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ 4 * E := by
    have h := hjets 0 q
    norm_num at h ⊢
    linarith
  have hcapD : (4*E) * (2*I)^2 * O.shell.dStar.val ≤ 1/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < (4*E) * (2*I)^2)).mp
      (hcap.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [hs]
    simpa only [mul_comm F.s₀.val] using h
  have hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16 := by
    have h := (le_div_iff₀ (by positivity : 0 < (1+4*I))).mp
      (hcap.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hs]
    simpa only [mul_comm F.s₀.val] using h
  have hparam : physicalChartParameterNorm (sourceFastSetup F z).y ≤ O.shell.dStar.val := by
    rw [hs]
    exact z.property.trans (mul_le_of_le_one_left F.s₀.property.le
      (F.bStar_small.trans (dressedSourceFastScale_spec F.source).2.2.2.2))
  exact ⟨vacuumPlanarSectionFactor_ne_zero_of_chartBounds (sourceFastSetup F z) O hsP hparam
      I (4*E) hI (by positivity) hmap hderiv hcapD hcapJ,
    physicalVacuumPlanarSectionRow_tendsto_of_chartBounds F z O hsP hparam
      I (4*E) hI (by positivity) hmap hderiv hcapD hcapJ⟩

end TiltedIsing.Impl.RG.Packet3

