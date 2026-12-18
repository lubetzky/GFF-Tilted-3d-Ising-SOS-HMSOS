-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionRemoval
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualShell
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeSectors
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarPrefix
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionRemoval
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeActivity
import Mathlib.Tactic

/-! # The correction-free logarithm has the same limiting second slope

Use the marked bound for the connected tail and the valence estimate
for the linear contraction before applying the bounded anchored
second-slope readout.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster TwoBlock

private theorem logFirst_sub_eq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (Y Y' : Algebra d) :
    siteLogCoefficient C Y 1 - siteLogCoefficient C Y' 1 = siteLogCoefficient C (Y-Y') 1 := by
  simp [siteLogCoefficient,gaussianCovarianceJointCumulant,gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]

/-- At each fixed scale, the full torus shell logarithms with and
without the finite local corrections approach each other in the
physical rooted activity density. -/
theorem taylorActualLog_sub_correctionFree_eventually_small_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κ lam a : ℝ, 0 < κ ∧ 1 ≤ lam ∧ 0 < a ∧
      ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
        (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
          ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop,
          let N := limitGridSize c0 L
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
          let Y := P.taylorActualPrefixInput c0 t L N k
          let Y' := P.taylorCorrectionFreePrefix c0 t L N k +
            ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
          ∀ g, taylorJetDiameterPhysicalActivity L N k κ lam (siteLogSum C Y - siteLogSum C Y') g ≤
            ENNReal.ofReal (η*(L/N)^2) := by
  classical
  obtain ⟨κA,hκA,hAb⟩ := P.taylorActualInputActivity_of_earlierLocalLimits c0 hc
  obtain ⟨κT,ρT,hκT,hρT,hT⟩ := P.taylorJetDiameterPhysicalActivity_tail_sub_le_of_small c0 hc
  obtain ⟨ρS,εS,hρS,hεS,hSb⟩ := P.summable_taylorJet_log_of_diameterActivity c0 hc
  let cap := min κA κT
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let floor (κ : ℝ) := if h : κ ∈ Set.Ioc 0 cap then
    max (max ρS ρT) (max (16 * max 1 γ)
      (hAb κ ⟨h.1,h.2.trans (min_le_left _ _)⟩).choose) else 1
  obtain ⟨κ,ρ,a₀,hκ,hcap,hρ,hfloor,ha₀,hprefix⟩ :=
    P.taylorActualPrefix_sub_correctionFree_eventually_small_of_earlierLocalLimits c0 hc
      (lt_min hκA hκT) floor
  have hκa : κ ∈ Set.Ioc 0 κA := ⟨hκ,hcap.trans (min_le_left _ _)⟩
  have hκt : κ ∈ Set.Ioc 0 κT := ⟨hκ,hcap.trans (min_le_right _ _)⟩
  have hF : max (max ρS ρT) (max (16*max 1 γ) (hAb κ hκa).choose) ≤ ρ := by
    simpa only [floor,dite_eq_left (show κ ∈ Set.Ioc 0 cap from ⟨hκ,hcap⟩)] using hfloor
  have hρS' : ρS ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hF)
  have hρT' : ρT ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hF)
  have hγρ : 16 * max 1 γ ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hF)
  have hlam : 1 ≤ 7*ρ/8 := by linarith [le_max_left (1 : ℝ) γ]
  have hγ : 7*ρ/8 + max 1 (1*γ) ≤ ρ := by simp only [one_mul]; linarith
  obtain ⟨εA,D,hεA,hD,hA⟩ := (hAb κ hκa).choose_spec.2 ρ
    ((le_max_right _ _).trans ((le_max_right _ _).trans hF))
  obtain ⟨εT,K,hεT,hK,hTail⟩ := hT κ hκt ρ hρT'
  let u := min εS εT
  have hu : 0 < u := lt_min hεS hεT
  let a := min (min a₀ (εA/2)) (min 1 (u/(4*(D+ρ^4))))
  have ha : 0 < a := lt_min (lt_min ha₀ (half_pos hεA)) (lt_min zero_lt_one (by positivity))
  have haε : a < εA := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hεA)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haB : a*(4*(D+ρ^4)) ≤ u :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ,7*ρ/8,a,hκ,hlam,ha,?_⟩
  intro t ht k hl η hη
  have htA : D*a^2+ρ^4*|t| ≤ u/4 := by
    have ha2 : a^2 ≤ a := by simpa only [← pow_two] using mul_le_of_le_one_right ha.le ha1
    nlinarith only [haB,mul_le_mul_of_nonneg_left ha2 hD.le,
      mul_le_mul_of_nonneg_left ht (pow_nonneg (zero_le_one.trans hρ) 4)]
  let v := min (u/4) (η/(4+2*K*u))
  have hv : 0 < v := lt_min (by positivity) (by positivity)
  have hvu : v ≤ u/4 := min_le_left _ _
  have hvη : (4+2*K*u)*v ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [hprefix t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) k hl v hv,
    hA a ⟨ha,haε⟩ t ht k hl v hv, eventually_limitGridSize_admissible hc k] with L hI hA' hgrid
  obtain ⟨hL,_,hN,hm,_,_⟩ := hgrid
  let N := limitGridSize c0 L
  let z := P.pureLocalScalarRatio c0 t k
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  let I := P.taylorActualNormalizedPrefix c0 t L N k
  let I' := P.taylorCorrectionFreePrefix c0 t L N k
  let W := siteRescaleEven (1+z)⁻¹
    (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k))
  let Q := ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
  let Y := P.taylorActualPrefixInput c0 t L N k
  let Y' := I'+Q
  let b := monomialBasis (taylorJetDim N)
  let A := (L/N)^2
  let Z := Y-Y'
  have hy : Y = (I+W)+Q := (P.taylorPrefixInputWith_actual c0 t L N k).symm
  have hYS S (hS : b.repr Y S ≠ 0) : S.Nonempty ∧ Even S.card := by
    refine prefixInput_nonempty_even P c0 t L N k I (fun U hU => ?_) S ?_
    · obtain ⟨he,h2,_⟩ := actualPlanarPrefix_irrelevant P c0 t L N k I (Or.inl rfl) U hU
      exact ⟨Finset.card_pos.mp (by omega),he⟩
    · rw [P.taylorPrefixInputWith_actual c0 t L N k]
      exact hS
  have hYS' S (hS : b.repr Y' S ≠ 0) : S.Nonempty ∧ Even S.card :=
    correctionFreeInput_nonempty_even c0 t L N I' (fun U hU => by
      obtain ⟨he,h2,_⟩ := P.correctionFreePrefix_support c0 t L N k U hU
      exact ⟨Finset.card_pos.mp (by omega),he⟩) S hS
  have hZS S (hS : b.repr Z S ≠ 0) : Even S.card := by
    by_cases h : b.repr Y S = 0
    · exact (hYS' S (by intro h'; exact hS (by simp only [Z,map_sub,Finsupp.sub_apply,h,h',sub_zero]))).2
    · exact (hYS S h).2
  have hz : ‖z‖ ≤ 1/2 := (hl k le_rfl).2.trans (by norm_num)
  have hY g : taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal ((u/2)*A) :=
    (hA' g).2.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith only [htA,hvu]) (sq_nonneg _)))
  have hZ g : taylorJetDiameterPhysicalActivity L N k κ ρ Z g ≤ ENNReal.ofReal ((2*v)*A) := by
    have he : Z = (I-I')+W := by dsimp only [Z,Y']; rw [hy]; abel
    rw [he]
    refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      ((add_le_add (hI g) (hA' g).1).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hY' g : taylorJetDiameterPhysicalActivity L N k κ ρ Y' g ≤ ENNReal.ofReal (u*A) := by
    rw [show Y' = Y + -Z by dsimp [Z]; abel]
    apply (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
    have he : taylorJetDiameterPhysicalActivity L N k κ ρ (-Z) g =
        taylorJetDiameterPhysicalActivity L N k κ ρ Z g := by
      simp only [taylorJetDiameterPhysicalActivity,rootedJetActivity,map_neg,Finsupp.neg_apply,norm_neg]
    rw [he]
    refine (add_le_add (hY g) (hZ g)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right hvu (sq_nonneg (L/N))])
  have hYu g : taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (u*A) :=
    (hY g).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  have hs (U : Algebra (taylorJetDim N))
      (hU : ∀ S, b.repr U S ≠ 0 → S.Nonempty ∧ Even S.card)
      (hUm : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ U g ≤ ENNReal.ofReal (u*A)) (S) :
      Summable fun r => b.coord S (siteLogCoefficient C U r) :=
    (hSb ρ hρS' κ hκ.le _ hz k hL hN hm U
      (by by_contra h; exact Finset.not_nonempty_empty (hU ∅ h).1)
      (fun T h => (hU T h).2) (fun g => (hUm g).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))) S).of_norm
  have hnorm (U : Algebra (taylorJetDim N))
      (hU : ∀ S, Summable fun r => b.coord S (siteLogCoefficient C U r)) S :
      Summable fun r => b.coord S (siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z)
        (siteScaleBy (taylorJetGeneratorScale N k) U) (r+2)) := by
    simp only [P.siteLogCoefficient_normalizedTaylorJet c0,b,coord_siteScaleBy]
    exact ((summable_nat_add_iff 2).mpr (hU S)).mul_left _
  let T := basisTsum b (fun r => siteLogCoefficient C Y (r+2)) -
    basisTsum b (fun r => siteLogCoefficient C Y' (r+2))
  have hTail' := hTail z hz k hL hN hm Y Y' (fun S h => (hYS S h).2)
    (fun S h => (hYS' S h).2) hu (min_le_right _ _) (by positivity : 0 < 2*v)
    hYu hY' hZ (hnorm Y (hs Y hYS hYu)) (hnorm Y' (hs Y' hYS' hY'))
  have hFirst g : taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8)
      (siteLogCoefficient C Z 1 - Z) g ≤ ENNReal.ofReal ((2*v)*A) := by
    have h := taylorJetDiameterPhysicalActivity_contraction_le P c0 hc hL N k hz
      hκ.le (le_refl (1 : ℝ)) hlam hγ Z hZS g
    exact (by simpa only [one_pow,inv_one,ENNReal.ofReal_one,one_mul] using h : _ ≤
      taylorJetDiameterPhysicalActivity L N k κ ρ Z g).trans (hZ g)
  have hZm g : taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) Z g ≤ ENNReal.ofReal ((2*v)*A) :=
    (taylorJetDiameterPhysicalActivity_mono_valence L N k κ (by positivity)
      (by linarith) Z g).trans (hZ g)
  have hLog : siteLogSum C Y - siteLogSum C Y' = Z + (siteLogCoefficient C Z 1-Z) + T := by
    rw [siteLogSum_eq_first_add_tail C Y (hs Y hYS hYu),
      siteLogSum_eq_first_add_tail C Y' (hs Y' hYS' hY')]
    have h := logFirst_sub_eq C Y Y'
    change _ - _ = Z + (_ - Z) + T
    rw [← h]
    dsimp only [T]
    abel
  have hb g : taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8)
      (siteLogSum C Y - siteLogSum C Y') g ≤ ENNReal.ofReal (((4+2*K*u)*v)*A) := by
    rw [hLog]
    refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      ((add_le_add ((taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
        (add_le_add (hZm g) (hFirst g))) (hTail' g)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  dsimp only
  intro g
  exact (hb g).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hvη (sq_nonneg _)))

/-- At a fixed scale, dropping the vanishing finite local corrections
does not change the limiting second component of the quadratic jet.
The shell histories and prescribed quartics are shared. -/
theorem taylorActualAnchoredSecondSlope_sub_correctionFree_tendsto_zero_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ w : ℤˣ,
        let slope L Y :=
          let N := limitGridSize c0 L
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
          finiteSecondSlope c0 L w (taylorGridAverage c0 L N
            (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
              (siteLogSum C Y))))
        Tendsto (fun L =>
          let N := limitGridSize c0 L
          ((P.taylorActualAnchoredShellReadout c0 t L N k).grad w).2 -
            slope L (P.taylorCorrectionFreePrefix c0 t L N k +
              ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)) atTop (𝓝 0) := by
  obtain ⟨κ,lam,a,hκ,hlam,ha,hresponse⟩ :=
    P.taylorActualLog_sub_correctionFree_eventually_small_of_earlierLocalLimits c0 hc
  obtain ⟨B,hB,hSlope⟩ := norm_averagedOrderedLocal_secondSlope_le_of_spatialActivity hκ
  refine ⟨a,ha,?_⟩
  intro t ht k hl w slope
  rw [Metric.tendsto_nhds]
  intro η hη
  let v := η/(2*B)
  have hv : 0 < v := by dsimp [v]; positivity
  have hvη : B*v < η := by
    have he : B*v = η/2 := by dsimp [v]; field_simp
    rw [he]
    exact half_lt_self hη
  filter_upwards [hresponse t ht k hl v hv, eventually_limitGridSize_admissible hc k] with L hb hgrid
  obtain ⟨hL,_,hN,_,hn,hcorn⟩ := hgrid
  let N := limitGridSize c0 L
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
  let Y := P.taylorActualPrefixInput c0 t L N k
  let Y' := P.taylorCorrectionFreePrefix c0 t L N k +
    ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
  let b := monomialBasis (taylorJetDim N)
  have h00 := (hcorn (0,0) (by simp)).choose
  have h10 := (hcorn (-1,0) (by simp)).choose
  have h01 := (hcorn (0,-1) (by simp)).choose
  have h11 := (hcorn (-1,-1) (by simp)).choose
  have hnorm := hSlope c0 hL hN hn h00 h10 h01 h11 k w hlam hv.le
    (siteLogSum C Y - siteLogSum C Y') hb
  let p := (averagedSlope c0 L N w).comp
    (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true)
  have hp1 : p 1 = 0 := by
    have he : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
        (1 : Algebra (taylorJetDim N)) = 1 := by
      have hword : taylorTrimOrderedBasisWord (N := N) taylorTrimLegLexRank ∅ = [] :=
        List.length_eq_zero_iff.mp (by simp [taylorTrimOrderedBasisWord])
      have he := taylorTrimOrderedBasisWord_prod (N := N) taylorTrimLegLexRank ∅
      rw [← monomialBasis_empty,taylorTrimLinearOrdered,Module.Basis.constr_basis]
      simpa only [hword,taylorTrimWord,ite_true,List.map_nil,List.prod_nil,monomialBasis_empty] using he.symm
    exact (congrArg (averagedSlope c0 L N w) he).trans (averagedSlope_one c0 L N w)
  have hactual : ((P.taylorActualAnchoredShellReadout c0 t L N k).grad w).2 = p (siteLogSum C Y) := by
    unfold taylorActualAnchoredShellReadout
    dsimp only
    rw [← finiteSecondSlope_apply]
    change p (siteLogSum C Y - algebraMap ℂ (Algebra (taylorJetDim N))
      (b.coord ∅ (siteLogSum C Y))) = _
    rw [map_sub, Algebra.algebraMap_eq_smul_one,map_smul,hp1,smul_zero,sub_zero]
  rw [dist_zero_right]
  change ‖((P.taylorActualAnchoredShellReadout c0 t L N k).grad w).2 -
    p (siteLogSum C Y')‖ < η
  rw [hactual, ← map_sub]
  exact hnorm.trans_lt hvη

end TiltedIsing.Impl.Reference.GMT20Parameters
