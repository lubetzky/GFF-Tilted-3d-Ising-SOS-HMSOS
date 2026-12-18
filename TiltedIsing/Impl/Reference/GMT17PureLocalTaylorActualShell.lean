-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCoherentPrefix
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCommonGridShell
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPrefixBudget
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedPrefix
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedJets
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalSlopeStep
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeSectors
import Mathlib.Tactic

/-! # Inverse-square shell comparison at the actual input

The stronger input norm in the common-grid shell estimate can be supplied
at every actual prefix on one interval. The planar step here uses the
same actual incoming coefficients as the torus step.
-/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- Read the anchored local branch of the actual signed shell logarithm. -/
@[expose] noncomputable def taylorActualAnchoredShellReadout (P : GMT20Parameters)
    (c0 t L : ℝ) (N k : ℕ) : LocalValues :=
  let z := P.pureLocalScalarRatio c0 t k
  let Y := P.taylorActualPrefixInput c0 t L N k
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  let Z := siteLogSum C Y
  let U := Z - algebraMap ℂ (Algebra (taylorJetDim N))
    ((monomialBasis (taylorJetDim N)).coord ∅ Z)
  finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
    (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true U)))

/-- For the actual signed input at scale `k`, the ordered torus and planar
restarts differ by an inverse-square finite-size term. The input budget is
uniform in `k`. The eventual volume threshold uses local convergence
through scale `k`. The same shell logarithm also gives the exact local
branch of the next actual potential with its small scalar slope. -/
theorem taylorActualPrefix_shell_le_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ b B a : ℝ, 0 < b ∧ 0 < B ∧ 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
      ∀ k : ℕ,
        (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
          ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        ∀ᶠ L : ℝ in atTop,
          let N := limitGridSize c0 L
          let z := P.pureLocalScalarRatio c0 t k
          let Y := P.taylorActualPrefixInput c0 t L N k
          projectPureLocalModes (lowShellModes c0 L (k+1)) (P.pureLocalPotential c0 t (k+1) L) =
            projectPureLocalModes (lowShellModes c0 L (k+1))
              (taylorJetReadout c0 L N (P.taylorActualRawPrefix c0 t L N (k+1)) +
                localValuesPolynomial c0 L (P.taylorActualAnchoredShellReadout c0 t L N k)) ∧
          ‖((P.taylorActualAnchoredShellReadout c0 t L N k).grad 1).2‖ ≤ P.sqrtDisc / 96 ∧
          ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
            taylorJetDiameterPhysicalActivity L N (k+1) b 2
              (P.taylorOrderedSignedRestart c0 L N k z ζ Y -
                P.taylorOrderedPlanarRestart c0 L N k z ζ Y) g ≤
                ENNReal.ofReal ((B * ((2 : ℝ)^(k+1) / L)^2) * (L/N)^2) := by
  let H := Real.pi / c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κs,hκs,hshell⟩ := P.taylorCommonGridShell_le_of_strongActivity c0 hc hH
  obtain ⟨κp,hκp,hprefix⟩ := P.taylorActualRawPrefix_represents_of_earlierLocalLimits c0 hc
  obtain ⟨κz,ρz,hκz,_,hslope⟩ := P.norm_orderedTaylorStep_secondSlope_le_of_activity c0 hc
  let κ := min (min κs κp) κz / 2
  have hκ : 0 < κ := half_pos (lt_min (lt_min hκs hκp) hκz)
  have hκmax : κ ≤ min (min κs κp) κz := by
    dsimp [κ]
    linarith [lt_min (lt_min hκs hκp) hκz]
  have hκle : κ ≤ min κs κp := hκmax.trans (min_le_left _ _)
  obtain ⟨b,R,εs,B,hb,_,hR,hεs,hB,hshell⟩ :=
    hshell κ ⟨hκ,hκle.trans (min_le_left _ _)⟩ 2 (by norm_num)
  obtain ⟨ρp,hρp,hprefix⟩ :=
    hprefix κ ⟨hκ,hκle.trans (min_le_right _ _)⟩
  obtain ⟨ρv,εv,_,hεv,hsum⟩ := P.summable_taylorJet_log_of_diameterActivity c0 hc
  let ρ := max (max R (max ρp ρv)) ρz
  have hρR : R ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ : 1 ≤ ρ := hR.trans hρR
  obtain ⟨εp,D,hεp,hD,hprefix⟩ :=
    hprefix ρ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨εz,Bz,Dz,hεz,hBz,hDz,hslope⟩ :=
    hslope κ ⟨hκ,hκmax.trans (min_le_right _ _)⟩ ρ (le_max_right _ _)
  let cap := min εs (min εv εz)
  have hcap : 0 < cap := lt_min hεs (lt_min hεv hεz)
  let A := D + ρ^4 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let Cz := Bz*(D+1)+Dz*A^2
  have hCz : 0 < Cz := by dsimp [Cz]; positivity
  let s := Real.sqrt (P.sqrtDisc / (96*Cz))
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos P.sqrtDisc_pos (by positivity))
  let a := min (min (εp/2) (min 1 (cap/A))) s
  have ha : 0 < a := lt_min (lt_min (half_pos hεp) (lt_min zero_lt_one (div_pos hcap hA))) hs
  have haε : a ≤ min (εp/2) (min 1 (cap/A)) := min_le_left _ _
  have hap : a < εp := (haε.trans (min_le_left _ _)).trans_lt (half_lt_self hεp)
  have ha1 : a ≤ 1 := haε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hac : a * A ≤ cap :=
    (le_div_iff₀ hA).mp (haε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCza : Cz*a^2 ≤ P.sqrtDisc / 96 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le
      (show a ≤ s from min_le_right _ _) 2) hCz.le
    dsimp only [s] at h
    rw [Real.sq_sqrt (div_nonneg P.sqrtDisc_pos.le (by positivity))] at h
    exact h.trans_eq (by field_simp)
  refine ⟨b,B,a,hb,hB,ha,?_⟩
  intro t ht k hlim
  let δ := D*a^2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hratio := (hlim k le_rfl).2
  have hz : ‖P.pureLocalScalarRatio c0 t k‖ ≤ 1/2 := hratio.trans (by norm_num)
  have hcorr := anchoredCorrection_small_of_taylorActivity c0 hc k _
    (hlim k le_rfl).1 hκ.le hρ hδ (ε := a^2/4) (by positivity)
  filter_upwards [hprefix a ⟨ha,hap⟩ t ht k (fun j hj => hlim j hj.le),
    hcorr, eventually_limitGridSize_admissible hc k] with L hp hcorr hm
  obtain ⟨hL,hsize,hN,hm,hgrid,hcorners⟩ := hm
  let N := limitGridSize c0 L
  let I := P.taylorActualRawPrefix c0 t L N k
  let r := localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t k L))
    (finiteLocalValues c0 L (taylorJetReadout c0 L N I))
  let d := localValuesDifference r (limitLocalValues c0 (P.pureLocalPotential c0 t k))
  let z := P.pureLocalScalarRatio c0 t k
  let V := siteRescaleEven (1+z)⁻¹ I
  let W := siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N d)
  let f := ((t : ℂ) * ((L : ℂ)/N)^2)
  let m := monomialBasis (taylorJetDim N)
  let Y := V + W + f • taylorJetQuartic N
  obtain ⟨hscalar,hsplit,hI,htI,hchI,hInorm⟩ := hp.2 k le_rfl
  have hraw := orderedTaylorPrefixAtVolume_activity (κ := κ) (ρ := ρ) (δ := δ) (k := k) I hInorm
  have hV : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤
      ENNReal.ofReal (δ*(L/N)^2) :=
    hInorm (1+z) (by simpa only [add_sub_cancel_left] using hratio)
  have hW g : taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤ ENNReal.ofReal (a^2*(L/N)^2) := by
    refine (localCorrection_rescale_le_four κ ρ _ (norm_one_add_inv_le_two hz) d g).trans ?_
    refine (mul_le_mul' le_rfl (hcorr hN I r hsplit hraw (fun S h => (hI S h).2.2) g)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  have hnonempty S (hS : m.repr Y S ≠ 0) : S.Nonempty ∧ Even S.card := by
    have hv (h : m.repr V S ≠ 0) : S.Nonempty ∧ Even S.card := by
      obtain ⟨he,h2,-⟩ := hI S (by
        intro h0
        apply h
        change (monomialBasis (taylorJetDim N)).repr I S = 0 at h0
        simp only [V,m,repr_siteRescaleEven,h0,mul_zero])
      exact ⟨Finset.card_pos.mp (by omega),he⟩
    have hw (h : m.repr W S ≠ 0) : S.Nonempty ∧ Even S.card := by
      have hn : m.repr (taylorJetLocalPolynomial L N d) S ≠ 0 := by
        intro h0
        apply h
        simp only [W,m,repr_siteRescaleEven,h0,mul_zero]
      rcases taylorJetLocalPolynomial_card_of_repr_ne_zero L N d S hn with h2 | h4
      · exact ⟨Finset.card_pos.mp (by omega), by rw [h2]; decide⟩
      · exact ⟨Finset.card_pos.mp (by omega), by rw [h4]; decide⟩
    have hq (h : m.repr (taylorJetQuartic N) S ≠ 0) : S.Nonempty ∧ Even S.card := by
      have h4 := taylorJetQuartic_card_of_repr_ne_zero N S h
      exact ⟨Finset.card_pos.mp (by omega), by rw [h4]; decide⟩
    by_contra hn
    apply hS
    simp only [Y,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,
      not_not.mp (mt hv hn), not_not.mp (mt hw hn), not_not.mp (mt hq hn),smul_zero,add_zero]
  have hmass g : taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤
      ENNReal.ofReal ((a*A)*(L/N)^2) := by
    have hQ := taylorJetDiameterPhysicalActivity_quartic_le L N k t hκ.le (zero_le_one.trans hρ) g
    unfold Y
    refine (taylorJetDiameterPhysicalActivity_add_le L N k κ ρ _ _ g).trans
      ((add_le_add ((taylorJetDiameterPhysicalActivity_add_le L N k κ ρ _ _ g).trans
        (add_le_add (hV g) (hW g))) hQ).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))).trans ?_
    have ha2 : a^2 ≤ a := by simpa only [← pow_two] using mul_le_of_le_one_right ha.le ha1
    dsimp only [δ,A]
    nlinarith only [mul_le_mul_of_nonneg_left ha2 hD.le,ha2]
  have hsumY := hsum ρ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    κ hκ.le z hz k hL hN hm Y
    (by by_contra hn; exact Finset.not_nonempty_empty (hnonempty ∅ hn).1)
    (fun S h => (hnonempty S h).2)
    (fun g => (hmass g).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hac.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (sq_nonneg _))))
  have hmesh : (L / (2 : ℝ)^k) / N ≤ H := by
    have h := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [H,mul_comm] using hm)
    exact (div_le_div_of_nonneg_right (div_le_self hL.le (one_le_pow₀ (by norm_num)))
      (Nat.cast_nonneg _)).trans h
  have hinput : P.taylorActualPrefixInput c0 t L N k = Y := by
    simp only [taylorActualPrefixInput,taylorActualCompleteInput,Y,V,W,f,I,r,d,z,map_add]
    exact add_comm _ _
  dsimp only
  constructor
  · let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let Z := siteLogSum C Y
    let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) (m.coord ∅ Z)
    let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
    have hR : R U = R Z := by
      unfold U R
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, taylorTrimLinearOrdered_one,
        smul_zero, sub_zero]
    have hrep := P.splitPureLocalStepInput_eq_taylor_of_projected_decomposition
      c0 t k hL hN hgrid I r hsplit
    have hrep' : restrictSiteModes (lowShellModes c0 L k) (P.splitPureLocalStepInput c0 t k L) =
        restrictSiteModes (lowShellModes c0 L k) (ExteriorAlgebra.map
          (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
            (taylorJetProbe c0 L N true)) Y) := by
      rw [← hinput]
      exact hrep
    obtain ⟨hWt,hWch⟩ := taylorJetLocalPolynomial_symmetries (N := N) L d
    have ht (x : Fin N × Fin N) : taylorJetTranslate x Y = Y := by
      have hcomm (X : Algebra (taylorJetDim N)) :
          taylorJetTranslate x (siteRescaleEven (1+z)⁻¹ X) =
            siteRescaleEven (1+z)⁻¹ (taylorJetTranslate x X) := by
        unfold taylorJetTranslate
        rw [siteRescaleEven_map]
      simp only [Y,V,W,map_add,map_smul,hcomm,show taylorJetTranslate x I = I from htI x,
        hWt,taylorJetTranslate_taylorJetQuartic]
    have hch (u : ℤˣ → ℂˣ) : siteScaleBy (taylorJetChiralWeight u) Y = Y := by
      have hcomm (X : Algebra (taylorJetDim N)) :
          siteScaleBy (taylorJetChiralWeight u) (siteRescaleEven (1+z)⁻¹ X) =
            siteRescaleEven (1+z)⁻¹ (siteScaleBy (taylorJetChiralWeight u) X) := by
        unfold siteScaleBy
        rw [siteRescaleEven_map]
      simp only [Y,V,W,map_add,map_smul,hcomm,show siteScaleBy (taylorJetChiralWeight u) I = I from hchI u,
        hWch,siteScaleBy_taylorJetChiralWeight_taylorJetQuartic]
    have hs := (P.pureLocalPotential_succ_eq_averagedOrderedJets_of_summable c0 hc t k hL hN hgrid
      (hcorners (0,0) (by simp)).choose (hcorners (-1,0) (by simp)).choose
      (hcorners (0,-1) (by simp)).choose (hcorners (-1,-1) (by simp)).choose
      hscalar Y hrep' ht hch hsumY).2
    change _ = projectPureLocalModes _
      (taylorJetReadout c0 L N (taylorJetGridAverage N (R U)) +
        localValuesPolynomial c0 L (finiteLocalValues c0 L (taylorGridAverage c0 L N
          (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true U))))) at hs
    rw [hR] at hs
    have hraw' : P.taylorActualRawPrefix c0 t L N (k+1) = taylorJetGridAverage N (R Z) := by
      dsimp only [Z]
      rw [← hinput]
      rfl
    rw [← hraw'] at hs
    unfold taylorActualAnchoredShellReadout
    rw [hinput]
    exact hs
  · constructor
    · let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z)
      let Z := siteLogSum C Y
      let p := (averagedSlope c0 L N 1).comp
        (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true)
      have hp1 : p 1 = 0 := by
        have he : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
            (1 : Algebra (taylorJetDim N)) = 1 := by
          have hword : taylorTrimOrderedBasisWord (N := N) taylorTrimLegLexRank ∅ = [] :=
            List.length_eq_zero_iff.mp (by simp [taylorTrimOrderedBasisWord])
          have he := taylorTrimOrderedBasisWord_prod (N := N) taylorTrimLegLexRank ∅
          rw [← monomialBasis_empty, taylorTrimLinearOrdered, Module.Basis.constr_basis]
          simpa only [hword,taylorTrimWord,ite_true,List.map_nil,List.prod_nil,monomialBasis_empty] using he.symm
        exact (congrArg (averagedSlope c0 L N 1) he).trans (averagedSlope_one c0 L N 1)
      have hEven S (hS : m.repr (V+W) S ≠ 0) : Even S.card := by
        by_contra hodd
        have hq : m.repr (taylorJetQuartic N) S = 0 := by
          by_contra hq
          exact hodd (by rw [taylorJetQuartic_card_of_repr_ne_zero N S hq]; decide)
        apply hodd
        apply (hnonempty S _).2
        simpa only [Y,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,hq,smul_zero,add_zero] using hS
      have hVW g : taylorJetDiameterPhysicalActivity L N k κ ρ (V+W) g ≤
          ENNReal.ofReal ((δ+a^2)*(L/N)^2) := by
        refine (taylorJetDiameterPhysicalActivity_add_le L N k κ ρ V W g).trans
          ((add_le_add (hV g) (hW g)).trans_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      have hbound := hslope k hL hN hm hgrid
        (hcorners (0,0) (by simp)).choose (hcorners (-1,0) (by simp)).choose
        (hcorners (0,-1) (by simp)).choose (hcorners (-1,-1) (by simp)).choose
        hz f (V+W) hEven (fun S => (hsumY S).of_norm)
        (d := δ+a^2) (a := a*A) (by positivity) (by positivity)
        (hac.trans ((min_le_right _ _).trans (min_le_right _ _))) hVW hmass 1
      change ‖p Z‖ ≤ _ at hbound
      unfold taylorActualAnchoredShellReadout
      rw [hinput]
      dsimp only
      rw [← finiteSecondSlope_apply]
      change ‖p (Z - algebraMap ℂ (Algebra (taylorJetDim N)) (m.coord ∅ Z))‖ ≤ _
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hp1, smul_zero, sub_zero]
      exact hbound.trans ((show Bz*(δ+a^2)+Dz*(a*A)^2 = Cz*a^2 by dsimp [Cz,δ]; ring).le.trans hCza)
    · intro ζ hζ g
      rw [hinput]
      exact hshell hL hN k hz hζ hsize hmesh Y hnonempty (fun i =>
        (taylorJetDiameterPhysicalActivity_mono_valence L N k κ (zero_le_one.trans hR) hρR Y i).trans
          ((hmass i).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hac.trans (min_le_left _ _)) (sq_nonneg _))))) hsumY g

end TiltedIsing.Impl.Reference.GMT20Parameters
