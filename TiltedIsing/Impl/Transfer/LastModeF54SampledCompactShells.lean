-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactChartBounds
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.RG.CriticalFlowBallAdmissibility
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import Mathlib.Tactic

/-! # Common running-shell estimates on the compact sampled charts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false in
/-- The planar line and Gram constants are chosen before the weight, chart,
and canonical normalization history. The shell family is the one used in
the sampled recursion (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCompactShellBounds_of_scaleFloor
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (F : K → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) :
    ∃ I ε κ c₁ cΓ : ℝ, 1 ≤ I ∧ 0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (w : K) (a : DressedSourceParameter (F w).s₀.val (F w).bStar)
        (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv (F w).toSmall a →
      D.shell.D = physicalDressedDispersion ((F w).physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter ((F w).physicalSetup a) ∧
       D.shell.p 1 = physicalDispersionMinusCenter ((F w).physicalSetup a)) →
      D.shell.chi = honeycombShellCutoff →
      D.shell.dStar.val = (F w).s₀.val →
      ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
      ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ j, Z (j + 1) = Z j * (1 + z (j + 1))) →
      let g := criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false
      ∀ j, (∀ i ≤ j, |z i| ≤ ε) → SourceRGShellBounds D j κ c₁ cΓ (g j) := by
  obtain ⟨I₀, U, _, _, BL, hI₀, hU, _, _, hBL, geom⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor K hK F s hs hscale hchart
  obtain ⟨c₀, hc₀, lower⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloor
    K hK id F s hs hscale hchart
  obtain ⟨J, B₀, hJ, hB₀, jets⟩ :=
    rgDressedFourierDispersion_gevrey_of_scaleFloor_and_bareJets
      F s hs hscale honeycombShellCutoff honeycombShellCutoff_gevreyTwo
      (fun w => by simp [hchart w, kasteleynFamilyChart]) 3 1 (by norm_num) zero_lt_one
      (fun w a n k => by
        have hmu : ((F w).physicalSetup a).mu = kasteleynSymbol w.val.toLiquidHoneycombWeights := by
          funext q
          change (F w).source.chart.D.μ (physicalPlaneToComplex q) = _
          simpa only [hchart w, kasteleynFamilyChart] using
            kasteleynBareDispersion_plane w.val.toLiquidHoneycombWeights q
        rw [hmu]
        refine (lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k).trans ?_
        simp only [one_pow]
        have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        nlinarith)
  let e := Complex.equivRealProdCLM
  let I := 1 + I₀ + ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖
  have hI₀I : I₀ ≤ I := by
    dsimp [I]
    linarith only [show 0 ≤ ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖
      by positivity]
  have hI : 1 ≤ I := by
    dsimp [I]
    linarith only [hI₀, show 0 ≤ ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖
      by positivity]
  let r := 2 * max I₀ 1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨Cc, Rc, hCc, hRc, hcut⟩ :=
    lastMode_cutoffJets_of_commonProfile _ honeycombShellCutoff_gevreyTwo (2 * U) (by positivity)
  obtain ⟨AE, BE, hAE, hBE, hrem⟩ :=
    lastMode_remainderJets_of_commonSymbol r 1 J B₀ hr hJ hB₀
  let Index := {x : Σ w : K, DressedSourceParameter (F w).s₀.val (F w).bStar ×
      AdaptedInfraredCutoffData //
      let D := x.2.2
      D.A = dressedSourceAdaptedCoordinateEquiv (F x.1).toSmall x.2.1 ∧
      D.shell.D = physicalDressedDispersion ((F x.1).physicalSetup x.2.1) ∧
      (D.shell.p 0 = physicalDispersionPlusCenter ((F x.1).physicalSetup x.2.1) ∧
       D.shell.p 1 = physicalDispersionMinusCenter ((F x.1).physicalSetup x.2.1)) ∧
      D.shell.chi = honeycombShellCutoff ∧ D.shell.dStar.val = (F x.1).s₀.val}
  let charts (i : Index) := i.val.2.2
  have hd (i : Index) : (charts i).shell.dStar.val ≤ 1 :=
    i.property.2.2.2.2.trans_le
      ((F i.val.1).toSmall.s₀_small.trans (dressedDispersionSourceSmallScale_spec (F i.val.1).source).2.2.1)
  have hgeom (i : Index) :=
    geom i.val.1 i.val.2.1 (charts i) i.property.1 i.property.2.1 i.property.2.2.1
  have hR (i : Index) : adaptedRescaledSupportRadius (charts i) ≤ r :=
    mul_le_mul_of_nonneg_left (max_le_max_right 1 (hgeom i).1) (by norm_num)
  have hrest (i : Index) :=
    hrem (charts i).shell (hd i) (charts i).shell.D_gevreyTwo.1 (by
      rw [show (charts i).shell.D = _ from i.property.2.1]
      exact fun n q => jets i.val.1 i.val.2.1 q n)
  have hc (i : Index) := hcut (charts i) i.property.2.2.2.1 (by linarith only [(hgeom i).2.1])
  have hcut₀ (i : Index) (u : ℝ × ℝ) : |(charts i).shell.chi ((charts i).A u)| ≤ Cc := by
    simpa only [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using (hc i).1 0 u
  have he₀ (i : Index) (j : ℕ) (ν : Fin 2) (u : ℝ × ℝ) (hu : u ∈ criticalRescaledAnnulus (charts i)) :
      ‖normalizedRescaledDispersionRemainder (charts i).shell j ν u‖ ≤ AE := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      one_pow, mul_one] using hrest i j ν u ((criticalRescaledAnnulus_norm_le _ hu).trans (hR i)) 0
  let d := c₀ / (2 * (Real.sqrt 2 * U))
  have hdlow (i : Index) (j : ℕ) (ν : Fin 2) (u : ℝ × ℝ) (hu : u ∈ criticalRescaledAnnulus (charts i)) :
      d ≤ ‖adaptedNormalizedRescaledDispersion (charts i) j ν u‖ := by
    apply lastMode_normalizedDispersion_lower_of_globalLower _ U c₀ hU hc₀ (hgeom i).2.1 _ j ν u hu
    intro q
    rw [show (charts i).shell.p 0 = _ from i.property.2.2.1.1,
      show (charts i).shell.p 1 = _ from i.property.2.2.1.2,
      show (charts i).shell.D = _ from i.property.2.1]
    simpa only [rgDressedFourierDispersion_projection] using lower i.val.1 i.val.2.1 (rgFourierProjection q)
  obtain ⟨ε₀, t₀, δ, hε₀, hε₀h, ht₀, hδ, hlow⟩ :=
    lastMode_runningDenominator_lower_of_chartBounds charts Cc AE d hCc hAE
      (by dsimp [d]; positivity) hcut₀ he₀ hdlow
  let KL := (r + 1) * BL + 1
  have hKL : 0 < KL := by dsimp [KL]; positivity
  obtain ⟨A, B, hA, hB, hjets⟩ := lastMode_runningShell_jets_of_chartBounds
    ε₀ t₀ δ 1 r Cc Rc AE BE KL hε₀h ht₀ hδ zero_le_one hCc hRc hAE hBE hKL
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hshell⟩ :=
    lastMode_sourceShellBounds_of_commonJets I 1 A B hI zero_lt_one hA hB
  obtain ⟨ε₁, hε₁, _, hhist⟩ := criticalNormalization_regime zero_lt_one ht₀ hε₀
  refine ⟨I, min ε₁ ε₀, κ, c₁, cΓ, hI, lt_min hε₁ hε₀, hκ, hc₁, hcΓ, ?_⟩
  intro w a D hAeq hSymbol hCenter hProfile hScale
  let i : Index := ⟨⟨w, a, D⟩, hAeq, hSymbol, hCenter, hProfile, hScale⟩
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I₀ := (hgeom i).1
  have hJetInv : ‖jetAdaptedMomentumInverse D‖ ≤ I := by
    unfold jetAdaptedMomentumInverse
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    change ‖e.symm.toContinuousLinearMap‖ *
      ‖D.A.symm.toContinuousLinearMap.comp e.toContinuousLinearMap‖ ≤ I
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hInv (norm_nonneg e.toContinuousLinearMap))
      (norm_nonneg e.symm.toContinuousLinearMap)
    dsimp only [I]
    linarith only [h, hI₀]
  refine ⟨hJetInv, ?_⟩
  intro z Z hz₀ hZ₀ hrec g j ratios
  let Zprev := Z (j - 1)
  let μ := criticalRunningShellParameter D j Zprev false
  have hreg : CriticalRunningRegime D j ε₀ t₀ μ := by
    cases j with
    | zero =>
      exact Or.inr ⟨Z 0, by rw [hZ₀, sub_self, abs_zero]; exact hε₀.le, rfl⟩
    | succ k =>
      obtain ⟨hpos, hreg⟩ := hhist z Z hZ₀ hrec k
        (fun l hl => (ratios l (hl.trans (Nat.le_succ _))).trans (min_le_left _ _))
      rcases hreg with hclose | hsmall
      · exact Or.inr ⟨Z k, hclose, rfl⟩
      · apply Or.inl
        change 0 ≤ infraredScale D.shell (k + 1) / Z k ∧
          infraredScale D.shell (k + 1) / Z k ≤ t₀
        refine ⟨div_nonneg (div_pos D.shell.dStar.property (by positivity)).le hpos.le,
          (div_le_iff₀ hpos).mpr ?_⟩
        exact (div_le_div_of_nonneg_right (hd i) (by positivity)).trans hsmall
  have hLjets (ν : Fin 2) : AdaptedRemainderBallJets (linearDispersion D.shell ν) KL 1 r := by
    refine adaptedRemainderBallJets_mono (adaptedRemainderLinearCoordinate_ballJets
      (D.shell.differential ν) hr) ?_ zero_le_one le_rfl
    have hν := ((hgeom i).2.2 ν 0).2.1
    dsimp [KL]
    gcongr
  have hEjets (j : ℕ) (ν : Fin 2) : AdaptedRemainderBallJets
      (normalizedRescaledDispersionRemainder D.shell j ν) AE BE r := by
    intro u hu m n
    exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      (normalizedRescaledDispersionRemainder_contDiff D.shell j ν).contDiffOn u
      (Set.mem_univ u) m n).trans (hrest i j ν u hu (m + n))
  have hj (ν : Fin 2) :=
    hjets D (hd i) (hR i) (hc i).1 (hc i).2 hLjets hEjets (hlow i) j ν (z j) μ
      ((ratios j le_rfl).trans (min_le_right _ _)) hreg
  change SourceRGShellBounds D j κ c₁ cΓ
    (criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false j)
  rw [criticalCausalShells_eq_outer D z Z hz₀ hZ₀ false j]
  apply hshell D (hInv.trans hI₀I) hJetInv (hd i) j
  · intro ν
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    exact contDiff_const.mul ((hj ν).1.comp (contDiff_id.const_smul _))
  · intro ν
    exact jetWickAdaptedRunningMultiplier_support D j ν _ _ _ false
  · intro ν u m n
    have heq : shellRescaledMultiplier (jetWickAdaptedRunningMultiplier D j ν
        (fun q => 1 + (z j : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Zprev : ℂ)
        (1 + (z j : ℂ)) false) (infraredScale D.shell j) =
        criticalRescaledRunningShell D j ν (z j) μ := by
      funext u
      exact jetWickAdaptedRunningMultiplier_rescaled D j ν (z j) Zprev false u
    change ‖shellMultiPartial _ (m, n) u‖ ≤ _
    rw [heq]
    exact (hj ν).2 u m n

set_option backward.isDefEq.respectTransparency false in
/-- Choose both calculi on the compact family and apply them to the
canonical normalization of the sampled history. The same ratios control
the planar, quotient and enlarged-degree budgets (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledCompactF54Budget_of_scaleFloor
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (F : K → DressedDispersionSourceExactZeroFamily) (s H lo κMax : ℝ)
    (hs : 0 < s) (hH : 0 < H) (hlo : 0 < lo) (hκMax : 0 < κMax)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) :
    letI := lastMode_commonF54SamplingKernel
    ∃ (I cPlanar ε : ℝ) (C Cvac : JetFlowConstants),
      1 ≤ I ∧ 0 < cPlanar ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ JetFlowCalculusBounds C ∧
      C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar ∧
      C.κ ≤ κMax ∧ Cvac.κ = C.κ ∧ Cvac.c₁ = C.c₁ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      JetFlowCalculusBounds Cvac ∧
      ∀ (w : K) (a : DressedSourceParameter (F w).s₀.val (F w).bStar)
        (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv (F w).toSmall a →
      D.shell.D = physicalDressedDispersion ((F w).physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter ((F w).physicalSetup a) ∧
       D.shell.p 1 = physicalDispersionMinusCenter ((F w).physicalSetup a)) →
      D.shell.chi = honeycombShellCutoff →
      D.shell.dStar.val = (F w).s₀.val →
      ∀ (history : SourceCriticalHistory),
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
      let g := criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let ζ j := 1 + (R.z (j + 1) : ℂ)
      (∀ j, |R.z (j + 1)| ≤ ε) →
      ‖jetAdaptedMomentumInverse D‖ ≤ I ∧ (∀ j, 0 < R.Z j) ∧
      LastModeSampledF54ShellBudget D g ζ H lo C ∧
      (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) ∧
      ∀ j, ‖ζ j - 1‖ ≤ Cvac.ε₀ ∧
        SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j) := by
  letI := lastMode_commonF54SamplingKernel
  obtain ⟨I, ε₁, κ, c₁, cPlanar, hI, hε₁, hκ, hc₁, hcPlanar, hshell⟩ :=
    lastMode_sampledCompactShellBounds_of_scaleFloor K hK F s hs hscale hchart
  obtain ⟨ε₂, C, Cvac, hε₂, hcalc, hGram, hκC, hκvac, hc₁vac, hρvac, hcalcVac, hbudget⟩ :=
    lastMode_sampledF54ShellBudget_of_planarBounds H lo I κ c₁ cPlanar κMax
      hH hlo hI hκ hc₁ hcPlanar hκMax
  let ε := min (1 / 4) (min ε₁ ε₂)
  have hε : 0 < ε := lt_min (by norm_num) (lt_min hε₁ hε₂)
  have hε₄ : ε ≤ 1 / 4 := min_le_left _ _
  refine ⟨I, cPlanar, ε, C, Cvac, hI, hcPlanar, hε, hε₄, hcalc, hGram, hκC, hκvac,
    hc₁vac, hρvac, hcalcVac, ?_⟩
  intro w a D hAeq hSymbol hCenter hProfile hScale history R g ζ hz
  obtain ⟨hInv, hg⟩ := hshell w a D hAeq hSymbol hCenter hProfile hScale
  have hz' (j : ℕ) : |R.z j| ≤ ε := by
    cases j with
    | zero => rw [R.z_zero, abs_zero]; exact hε.le
    | succ j => exact hz j
  have h₁ : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hg' (j : ℕ) : SourceRGShellBounds D j κ c₁ cPlanar (g j) :=
    hg R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2) j (fun k _ => (hz' k).trans h₁)
  have hζ (j : ℕ) : ‖ζ j - 1‖ ≤ ε₂ := by
    dsimp only [ζ]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact (hz j).trans h₂
  have hZ := (criticalReferenceNormalization_ratio_of_jet_bound R
    (hε₄.trans_lt (by norm_num)) hz).1
  exact ⟨hInv, hZ, hbudget D g ζ hInv (lastMode_outerShell_chartRadius_lt_pi D 0) hζ hg'⟩

end TiltedIsing.Impl.Transfer
