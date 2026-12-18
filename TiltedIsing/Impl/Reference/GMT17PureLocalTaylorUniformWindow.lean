-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarBudget
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualShell
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionSize
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedRestart
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import Mathlib.Tactic

/-! # Finite-size comparison on a common volume window

A bound on the finite-to-limit jet defect in engineering units controls
the actual correction at each restart. The sampled irrelevant term
uses one inverse rescaled period. On the same window the signed torus
and planar activity inductions can therefore be compared with constants
independent of the number of restarts. This is an internal reduction,
following GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster TwoBlock

private theorem rawActivity_of_allNormalizations {κ ρ δ L : ℝ} {N k : ℕ}
    (I : Algebra (taylorJetDim N))
    (h : ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
      taylorJetDiameterPhysicalActivity L N k κ ρ (siteRescaleEven ζ⁻¹ I) g ≤
        ENNReal.ofReal (δ*(L/N)^2)) :
    ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ I g ≤
      ENNReal.ofReal (δ*(L/N)^2) := by
  have hone : siteRescaleEven (1 : ℂ) I = I := by
    apply (monomialBasis (taylorJetDim N)).ext_elem
    intro S
    rw [repr_siteRescaleEven, one_pow, one_mul]
  simpa only [inv_one,hone] using h 1 (by norm_num)

private theorem taylorActualRawPrefix_window_of_correctionBudget
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ R ≥ ρmin,
      ∃ ε q B : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < B ∧
      ∀ {δ w : ℝ}, 0 ≤ δ → 0 ≤ w → ∀ (t L : ℝ) (N J : ℕ),
        δ + |t| * R^4 + w ≤ ε → q*δ + B*(δ + |t| * R^4 + w)^2 ≤ δ →
        0 < N → L ≤ N*(Real.pi/c0) → (2 : ℝ)^J ≤ L →
        max 1 (2*Real.pi/c0)*(2 : ℝ)^J ≤ L →
        (∀ n ∈ irModes c0 L, 4*|n.1| < N ∧ 4*|n.2| < N) →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        let cell := (L/N)^2
        let I := P.taylorActualRawPrefix c0 t L N
        let z := P.pureLocalScalarRatio c0 t
        let W j := siteRescaleEven (1+z j)⁻¹
          (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N j))
        (∀ j < J,
          (∀ S, (monomialBasis (taylorJetDim N)).repr (I j) S ≠ 0 →
            shortMemoryLocalizationGain S.card ≤
              ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
          (∀ g, taylorJetDiameterPhysicalActivity L N j κ R (I j) g ≤
            ENNReal.ofReal (δ*cell)) →
          ∀ g, taylorJetDiameterPhysicalActivity L N j κ R (W j) g ≤ ENNReal.ofReal (w*cell)) →
        ∀ j ≤ J,
      (∀ k < j, scalarPart (P.pureLocalStepArgument c0 t k L) ≠ 0) ∧
      scalarPart (P.pureLocalPotential c0 t j L) = 0 ∧
      (let V := P.pureLocalPotential c0 t j
       let r := localValuesDifference (finiteLocalValues c0 L (V L))
         (finiteLocalValues c0 L (taylorJetReadout c0 L N (I j)))
       projectPureLocalModes (lowShellModes c0 L j) (V L) =
         projectPureLocalModes (lowShellModes c0 L j)
           (taylorJetReadout c0 L N (I j) + localValuesPolynomial c0 L r)) ∧
      (∀ k, j = k+1 →
        localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t j L))
          (P.taylorActualAnchoredShellReadout c0 t L N k) =
            finiteLocalValues c0 L (taylorJetReadout c0 L N (I j))) ∧
      (∀ S, (monomialBasis (taylorJetDim N)).repr (I j) S ≠ 0 →
        Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) ∧
      (∀ a, taylorJetTranslate a (I j) = I j) ∧
      (∀ u, siteScaleBy (taylorJetChiralWeight u) (I j) = I j) ∧
      ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
        taylorJetDiameterPhysicalActivity L N j κ R (siteRescaleEven ζ⁻¹ (I j)) g ≤
          ENNReal.ofReal (δ*cell) := by
  obtain ⟨κmax,hκmax,hA⟩ := P.pureLocalPotential_succ_orderedTaylorSplit_with_anchoredReadout_of_restartBounds c0 hc
  refine ⟨κmax,hκmax,fun κ hκ => ?_⟩
  obtain ⟨ρmin,hρmin,hA⟩ := hA κ hκ
  refine ⟨ρmin,hρmin,fun R hR => ?_⟩
  obtain ⟨ε,q,B,hε,hq,hq1,hB,hA⟩ := hA R hR
  refine ⟨ε,q,B,hε,hq,hq1,hB,?_⟩
  intro δ w hδ hw t L N J hsmall hinv hN hm hJ hsize hgrid hz cell I z W hW j hj'
  have hL : 0 < L := (by positivity : 0 < (2 : ℝ)^J).trans_le hJ
  have hMc : 2*Real.pi/c0 ≤ max 1 (2*Real.pi/c0) := le_max_right _ _
  have hwindow (j : ℕ) (hj : j ≤ J) : max 1 (2*Real.pi/c0)*(2 : ℝ)^j ≤ L :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj)
      (zero_le_one.trans (le_max_left (1 : ℝ) (2*Real.pi/c0)))).trans hsize
  induction j with
  | zero =>
    have hpot : P.pureLocalPotential c0 t 0 L = 0 := rfl
    simp only [I,taylorActualRawPrefix,hpot,map_zero,finiteLocalValues_zero',localValuesDifference,sub_self]
    refine ⟨by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_⟩
    · simp [localValuesPolynomial,localQuadratic]
    · intro ζ hζ g
      simp [taylorJetDiameterPhysicalActivity,rootedJetActivity]
  | succ k ih =>
    have hk := Nat.le_of_succ_le hj'
    have hk' := Nat.lt_of_succ_le hj'
    obtain ⟨hv,hs,hsp,_,hI,htI,hchI,hn⟩ := ih hk
    let r := localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t k L))
      (finiteLocalValues c0 L (taylorJetReadout c0 L N (I k)))
    have hζ : ‖1+z k-1‖ ≤ 1/96 := by simpa only [add_sub_cancel_left] using hz k hk
    have hraw := rawActivity_of_allNormalizations (κ := κ) (ρ := R) (δ := δ) (L := L) (N := N)
      (k := k) (I k) hn
    have hWk := hW k hk' (fun S h => (hI S h).2.2) hraw
    have hscale : (2 : ℝ)^k ≤ L := (pow_le_pow_right₀ (by norm_num) hk).trans hJ
    obtain ⟨hv',hs',_,r',hrloc,hsp',hI',htI',hchI',hn'⟩ :=
      hA k hscale hN hm hgrid t (I k) r hs hsp ((hz k hk).trans (by norm_num))
        htI hchI hI δ w hδ hw
        hsmall
        (hn (1+z k) hζ) hWk
    have hrestart : I (k+1) =
        taylorJetGridAverage N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
          (siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k)))
            (siteRescaleEven (1+P.pureLocalScalarRatio c0 t k)⁻¹ (I k) +
              siteRescaleEven (1+P.pureLocalScalarRatio c0 t k)⁻¹
                (taylorJetLocalPolynomial L N
                  (localValuesDifference r (limitLocalValues c0 (P.pureLocalPotential c0 t k)))) +
              ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N))) := by
      simp only [I,r,taylorActualRawPrefix,taylorRawRestartHistory,taylorActualCompleteInput,map_add,
        add_comm (((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)]
    rw [← hrestart] at hsp' hI' htI' hchI' hn'
    have hcorner := (mul_le_mul_of_nonneg_right hMc (by positivity : 0 ≤ (2 : ℝ)^(k+1))).trans
      (hwindow (k+1) hj')
    have hr := finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hL (k+1) hcorner _ _ r' hsp'
    have hmodes := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL (k+1) hcorner
    have ha : r' = P.taylorActualAnchoredShellReadout c0 t L N k := by
      have hloc := hrloc (hmodes (0,0) (by simp)).choose (hmodes (-1,0) (by simp)).choose
        (hmodes (0,-1) (by simp)).choose (hmodes (-1,-1) (by simp)).choose
      simpa only [taylorActualAnchoredShellReadout,taylorActualPrefixInput,taylorActualCompleteInput,
        I,r,map_add,add_comm (((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)] using hloc
    have hr' : localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t (k+1) L))
        (finiteLocalValues c0 L (taylorJetReadout c0 L N (I (k+1)))) = r' := by
      rw [← hr]
      cases r'
      simp [localValuesDifference,sub_sub_cancel]
    refine ⟨fun j hj'' => ?_, hs', ?_, ?_, hI', htI', hchI', fun ζ hζ g => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj'') with h | rfl
      · exact hv j h
      · exact hv'
    · dsimp only
      rw [hr']
      exact hsp'
    · intro j hj
      obtain rfl : k = j := Nat.succ.inj hj
      rw [← ha]
      exact hr
    · exact (hn' ζ hζ g).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)))

/-- The finite-to-limit local tolerance controls the raw readout and both
complete inputs in any compatible activity norm. The incoming budget
can be made as small as needed before choosing the coupling interval
and the minimum rescaled period. The raw readout gains one inverse
rescaled period at every scale of the same window. -/
theorem taylorActualPlanarInputActivity_and_rawActivity_le_of_uniformLocalValueDefects
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ cap : ℝ, 0 < cap ∧ ∃ floor : ℝ → ℝ,
      ∀ κ ∈ Set.Ioc 0 cap, ∀ R, 1 ≤ R → floor κ ≤ R → ∀ ε > 0,
      ∃ a M₀ η Kraw : ℝ, 0 < a ∧ 1 ≤ M₀ ∧ 0 < η ∧ 0 < Kraw ∧
      ∀ (t L : ℝ) (N J : ℕ), |t| ≤ a → 0 < N → L ≤ N*(Real.pi/c0) →
        M₀*(2 : ℝ)^J ≤ L →
        (∀ n ∈ irModes c0 L, 4*|n.1| < N ∧ 4*|n.2| < N) →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        (∀ j < J,
          let V := P.pureLocalPotential c0 t j
          let d := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
          (∀ w, (2 : ℝ)^j * ‖d.nu w‖ ≤ η) ∧
          (∀ w, ‖d.grad w‖ ≤ η) ∧ ‖d.quartic‖ ≤ η) →
        (∀ j < J, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0) ∧
        (∀ k < J,
          let F := localValuesDifference
            (finiteLocalValues c0 L (P.pureLocalPotential c0 t (k+1) L))
            (P.taylorActualAnchoredShellReadout c0 t L N k)
          let E := Kraw*((2 : ℝ)^(k+1)/L)
          (∀ w, (2 : ℝ)^(k+1) * ‖F.nu w‖ ≤ E) ∧
          (∀ w, ‖F.grad w‖ ≤ E) ∧ ‖F.quartic‖ ≤ E) ∧
        (∀ k < J, ∀ g,
          taylorJetDiameterPhysicalActivity L N k κ R
            (P.taylorPrefixInputWith c0 t L N k (P.taylorActualNormalizedPrefix c0 t L N k)) g ≤
              ENNReal.ofReal (ε*(L/N)^2) ∧
          taylorJetDiameterPhysicalActivity L N k κ R
            (P.taylorPrefixInputWith c0 t L N k (P.taylorNormalizedPlanarPrefix c0 t L N k)) g ≤
              ENNReal.ofReal (ε*(L/N)^2)) ∧
        ∀ k ≤ J, ∀ g, taylorJetDiameterPhysicalActivity L N k κ R
          (P.taylorActualRawPrefix c0 t L N k) g ≤ ENNReal.ofReal (ε*(L/N)^2) := by
  classical
  obtain ⟨κA,hκA,hactual⟩ := taylorActualRawPrefix_window_of_correctionBudget P c0 hc
  obtain ⟨κP,hκP,hplanar⟩ := P.taylorNormalizedPlanarPrefix_activity_of_localBudget c0 hc
  let cap := min κA κP
  let floor (κ : ℝ) := if h : κ ∈ Set.Ioc 0 cap then
    max (hactual κ ⟨h.1,h.2.trans (min_le_left _ _)⟩).choose
      (hplanar κ ⟨h.1,h.2.trans (min_le_right _ _)⟩).choose else 1
  refine ⟨cap,lt_min hκA hκP,floor,?_⟩
  intro κ hκ R hR hfloor ε hε
  have haκ : κ ∈ Set.Ioc 0 κA := ⟨hκ.1,hκ.2.trans (min_le_left _ _)⟩
  have hpκ : κ ∈ Set.Ioc 0 κP := ⟨hκ.1,hκ.2.trans (min_le_right _ _)⟩
  have hfloor' : max (hactual κ haκ).choose (hplanar κ hpκ).choose ≤ R := by
    simpa only [floor,dite_eq_left hκ] using hfloor
  obtain ⟨εA,qA,BA,hεA,hqA,hqA1,hBA,hA⟩ := (hactual κ haκ).choose_spec.2 R
    ((le_max_left _ _).trans hfloor')
  obtain ⟨εP,qP,BP,hεP,hqP,hqP1,hBP,hP⟩ := (hplanar κ hpκ).choose_spec.2 R
    ((le_max_right _ _).trans hfloor')
  let u := min (min ε (min εA εP)) (min ((1-qA)/(3*BA)) ((1-qP)/(3*BP)))
  have hu : 0 < u := lt_min (lt_min hε (lt_min hεA hεP))
    (lt_min (div_pos (sub_pos.mpr hqA1) (by positivity))
      (div_pos (sub_pos.mpr hqP1) (by positivity)))
  let e := u/3
  let δ := 2*e
  have he : 0 < e := by dsimp [e]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsum : δ+e = u := by dsimp [δ,e]; ring
  let a := e/(2*R^4)
  let K := 3*R^2+R^4
  let η := e/(16*K)
  let G : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  let M₀ := max (max 1 (2*Real.pi/c0)) (max (2*Real.pi) (16*K*(24*G*2*(2*Real.pi))))
  have ha : 0 < a := by dsimp [a]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hM₀ : 1 ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hMπ : 2*Real.pi ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hMerr : 16*K*(24*G*2*(2*Real.pi)) ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hbudget (q B : ℝ) (h : u ≤ (1-q)/(3*B)) (hB : 0 < B) :
      B*u^2 ≤ (1-q)*e := by
    have hh := (le_div_iff₀ (by positivity : 0 < 3*B)).mp h
    dsimp only [e]
    nlinarith only [mul_le_mul_of_nonneg_right hh hu.le]
  have hbA := hbudget qA BA ((min_le_right _ _).trans (min_le_left _ _)) hBA
  have hbP := hbudget qP BP ((min_le_right _ _).trans (min_le_right _ _)) hBP
  have hPInv : qP*δ + (1-qP)*e + BP*(δ+e)^2 ≤ δ := by
    rw [hsum]
    dsimp only [δ]
    nlinarith only [hbP]
  let Kraw := 24*G*δ*(2*Real.pi)
  have hKraw : 0 < Kraw := by
    have hG : 0 < G := by
      exact Nat.cast_pos.mpr Fintype.card_pos
    dsimp only [Kraw]
    positivity
  refine ⟨a,M₀,η,Kraw,ha,hM₀,hη,hKraw,?_⟩
  intro t L N J ht hN hm hsize hgrid hz herr
  let cell := (L/N)^2
  have hJ : (2 : ℝ)^J ≤ L := (le_mul_of_one_le_left (by positivity) hM₀).trans hsize
  have hL : 0 < L := (by positivity : 0 < (2 : ℝ)^J).trans_le hJ
  have hquartic : |t| * R^4 ≤ e/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*R^4)).mp ht
    linarith only [hh, show |t| * (2*R^4) = 2*(|t| * R^4) by ring]
  have htSmall : δ + |t| * R^4 + e/2 ≤ u := by linarith only [hquartic,hsum]
  have hAInv : qA*δ + BA*(δ + |t| * R^4 + e/2)^2 ≤ δ := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ δ + |t| * R^4 + e/2) htSmall 2) hBA.le
    dsimp only [δ] at h ⊢
    nlinarith only [h,hbA,mul_nonneg (sub_pos.mpr hqA1).le he.le]
  let I := P.taylorActualRawPrefix c0 t L N
  let z := P.pureLocalScalarRatio c0 t
  let W j := siteRescaleEven (1+z j)⁻¹
    (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N j))
  let Q := ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
  have hj (j : ℕ) (hj : j ≤ J) : M₀*(2 : ℝ)^j ≤ L :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj)
      (zero_le_one.trans hM₀)).trans hsize
  have hW (j : ℕ) (hj' : j < J)
      (hIs : ∀ S, (monomialBasis (taylorJetDim N)).repr (I j) S ≠ 0 →
        shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
      (hIn : ∀ g, taylorJetDiameterPhysicalActivity L N j κ R (I j) g ≤
        ENNReal.ofReal (δ*cell)) :
      ∀ g, taylorJetDiameterPhysicalActivity L N j κ R (W j) g ≤
        ENNReal.ofReal ((e/2)*cell) := by
    have hsize' : 2*Real.pi*(2 : ℝ)^j ≤ L :=
      (mul_le_mul_of_nonneg_right hMπ (by positivity)).trans (hj j hj'.le)
    have hratio : (2 : ℝ)^j / L ≤ 1/M₀ := by
      apply (div_le_div_iff₀ hL (zero_lt_one.trans_le hM₀)).mpr
      simpa only [one_mul,mul_one,mul_comm] using hj j hj'.le
    have hres : 24*G*δ*(2*Real.pi*(2 : ℝ)^j/L) ≤ η := by
      have h := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 24*G*δ*(2*Real.pi))
      have hM : (24*G*2*(2*Real.pi))/M₀ ≤ (16*K)⁻¹ := by
        rw [← one_div]
        apply (div_le_div_iff₀ (zero_lt_one.trans_le hM₀) (by positivity : 0 < 16*K)).mpr
        simpa only [one_mul,mul_one,mul_comm] using hMerr
      calc
        _ = (24*G*δ*(2*Real.pi))*((2 : ℝ)^j/L) := by ring
        _ ≤ (24*G*δ*(2*Real.pi))*(1/M₀) := h
        _ = e*((24*G*2*(2*Real.pi))/M₀) := by dsimp [δ]; ring
        _ ≤ η := by simpa only [η,div_eq_mul_inv] using mul_le_mul_of_nonneg_left hM he.le
    obtain ⟨hv,hg,hq⟩ := herr j hj'
    have hb := P.taylorActualLocalCorrection_activity_le_of_localValueDefect c0 t hL hN j hsize'
      hκ.1.le hR hδ.le hη.le ((hz j hj'.le).trans (by norm_num)) hv hg hq hIs hIn
    intro g
    apply (hb g).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have heq : 16*K*η = e := by dsimp [η]; field_simp
    change 4*(K*(η + 24*G*δ*(2*Real.pi*2^j/L))) ≤ e/2
    have hh := mul_le_mul_of_nonneg_left hres (by positivity : 0 ≤ K)
    nlinarith only [hh,heq]
  have hdata := hA (δ := δ) (w := e/2) hδ.le (by positivity) t L N J
    (htSmall.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    hAInv hN hm hJ (by
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hsize)
    hgrid hz hW
  have hZ (k : ℕ) (hk : k < J) g :
      taylorJetDiameterPhysicalActivity L N k κ R (W k + Q) g ≤ ENNReal.ofReal (e*cell) := by
    obtain ⟨_,_,_,_,hI,_,_,hn⟩ := hdata k hk.le
    have hw := hW k hk (fun S h => (hI S h).2.2)
      (rawActivity_of_allNormalizations (κ := κ) (ρ := R) (δ := δ) (L := L)
        (N := N) (k := k) (I k) hn) g
    have hq := (taylorJetDiameterPhysicalActivity_quartic_le L N k t hκ.1.le
      (zero_le_one.trans hR) g).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hquartic (sq_nonneg _)))
    refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      ((add_le_add hw hq).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hplan := hP hδ.le he.le
    (hsum.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    hPInv t L N J hN hJ hm hz hZ
  refine ⟨(hdata J le_rfl).1,?_,?_,?_⟩
  · intro j hj'
    let k := j+1
    have hk : k ≤ J := Nat.succ_le_of_lt hj'
    obtain ⟨_,_,_,hsplit,hI,_,_,hn⟩ := hdata k hk
    dsimp only
    rw [hsplit j rfl]
    have hraw := rawActivity_of_allNormalizations (κ := κ) (ρ := R) (δ := δ) (L := L)
      (N := N) (k := k) (I k) hn
    have hsize' := (mul_le_mul_of_nonneg_right hMπ (by positivity : 0 ≤ (2 : ℝ)^k)).trans (hj k hk)
    have h := finiteLocalValues_taylorIrrelevant_scaled_le_of_activity c0 hL hN k hsize'
      hκ.1.le hR hδ.le (I k) hraw (fun S hS => (hI S hS).2.2)
    have heq : 24*G*δ*(2*Real.pi*(2 : ℝ)^k/L) = Kraw*((2 : ℝ)^k/L) := by
      dsimp only [Kraw]
      ring
    rw [← heq]
    exact h
  · intro k hk g
    have hbε : δ+e ≤ ε := hsum.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hup := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbε (sq_nonneg (L/N)))
    refine ⟨?_,(hplan.2 k hk g).trans hup⟩
    obtain ⟨_,_,_,_,_,_,_,hn⟩ := hdata k hk.le
    have hi := hn (1+z k) (by simpa only [add_sub_cancel_left] using hz k hk.le) g
    have hy : P.taylorPrefixInputWith c0 t L N k (P.taylorActualNormalizedPrefix c0 t L N k) =
        P.taylorActualNormalizedPrefix c0 t L N k + (W k+Q) := by
      simp only [taylorPrefixInputWith,W,Q,z,add_assoc]
    rw [hy]
    refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      ((add_le_add hi (hZ k hk g)).trans ((le_of_eq ?_).trans hup))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro k hk g
    obtain ⟨_,_,_,_,_,_,_,hn⟩ := hdata k hk
    exact (rawActivity_of_allNormalizations (I k) hn g).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right he.le).trans
          (hsum.le.trans ((min_le_left _ _).trans (min_le_left _ _)))) (sq_nonneg (L/N))))

/-- The raw local readout and complete input budgets on the same volume window. -/
theorem taylorActualPlanarInputActivity_and_rawReadout_le_of_uniformLocalValueDefects
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ cap : ℝ, 0 < cap ∧ ∃ floor : ℝ → ℝ,
      ∀ κ ∈ Set.Ioc 0 cap, ∀ R, 1 ≤ R → floor κ ≤ R → ∀ ε > 0,
      ∃ a M₀ η Kraw : ℝ, 0 < a ∧ 1 ≤ M₀ ∧ 0 < η ∧ 0 < Kraw ∧
      ∀ (t L : ℝ) (N J : ℕ), |t| ≤ a → 0 < N → L ≤ N*(Real.pi/c0) →
        M₀*(2 : ℝ)^J ≤ L →
        (∀ n ∈ irModes c0 L, 4*|n.1| < N ∧ 4*|n.2| < N) →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        (∀ j < J,
          let V := P.pureLocalPotential c0 t j
          let d := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
          (∀ w, (2 : ℝ)^j * ‖d.nu w‖ ≤ η) ∧
          (∀ w, ‖d.grad w‖ ≤ η) ∧ ‖d.quartic‖ ≤ η) →
        (∀ j < J, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0) ∧
        (∀ k < J,
          let F := localValuesDifference
            (finiteLocalValues c0 L (P.pureLocalPotential c0 t (k+1) L))
            (P.taylorActualAnchoredShellReadout c0 t L N k)
          let E := Kraw*((2 : ℝ)^(k+1)/L)
          (∀ w, (2 : ℝ)^(k+1) * ‖F.nu w‖ ≤ E) ∧
          (∀ w, ‖F.grad w‖ ≤ E) ∧ ‖F.quartic‖ ≤ E) ∧
        ∀ k < J, ∀ g,
          taylorJetDiameterPhysicalActivity L N k κ R
            (P.taylorPrefixInputWith c0 t L N k (P.taylorActualNormalizedPrefix c0 t L N k)) g ≤
              ENNReal.ofReal (ε*(L/N)^2) ∧
          taylorJetDiameterPhysicalActivity L N k κ R
            (P.taylorPrefixInputWith c0 t L N k (P.taylorNormalizedPlanarPrefix c0 t L N k)) g ≤
              ENNReal.ofReal (ε*(L/N)^2) := by
  obtain ⟨cap,hcap,floor,hbudget⟩ :=
    P.taylorActualPlanarInputActivity_and_rawActivity_le_of_uniformLocalValueDefects c0 hc
  refine ⟨cap,hcap,floor,?_⟩
  intro κ hκ R hR hfloor ε hε
  obtain ⟨a,M₀,η,Kraw,ha,hM₀,hη,hKraw,hbudget⟩ := hbudget κ hκ R hR hfloor ε hε
  refine ⟨a,M₀,η,Kraw,ha,hM₀,hη,hKraw,?_⟩
  intro t L N J ht hN hm hsize hgrid hz herr
  obtain ⟨hv,hread,hinput,_⟩ := hbudget t L N J ht hN hm hsize hgrid hz herr
  exact ⟨hv,hread,hinput⟩

/-- One tolerance for the finite-to-limit local values controls both
complete inputs in any compatible activity norm. The incoming budget
can be made as small as needed before choosing the coupling interval
and the minimum rescaled period. -/
theorem taylorActualPlanarInputActivity_of_uniformLocalValueDefects
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ cap : ℝ, 0 < cap ∧ ∃ floor : ℝ → ℝ,
      ∀ κ ∈ Set.Ioc 0 cap, ∀ R, 1 ≤ R → floor κ ≤ R → ∀ ε > 0,
      ∃ a M₀ η : ℝ, 0 < a ∧ 1 ≤ M₀ ∧ 0 < η ∧
      ∀ (t L : ℝ) (N J : ℕ), |t| ≤ a → 0 < N → L ≤ N*(Real.pi/c0) →
        M₀*(2 : ℝ)^J ≤ L →
        (∀ n ∈ irModes c0 L, 4*|n.1| < N ∧ 4*|n.2| < N) →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        (∀ j < J,
          let V := P.pureLocalPotential c0 t j
          let d := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
          (∀ w, (2 : ℝ)^j * ‖d.nu w‖ ≤ η) ∧
          (∀ w, ‖d.grad w‖ ≤ η) ∧ ‖d.quartic‖ ≤ η) →
        (∀ j < J, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0) ∧
        ∀ k < J, ∀ g,
          taylorJetDiameterPhysicalActivity L N k κ R
            (P.taylorPrefixInputWith c0 t L N k (P.taylorActualNormalizedPrefix c0 t L N k)) g ≤
              ENNReal.ofReal (ε*(L/N)^2) ∧
          taylorJetDiameterPhysicalActivity L N k κ R
            (P.taylorPrefixInputWith c0 t L N k (P.taylorNormalizedPlanarPrefix c0 t L N k)) g ≤
              ENNReal.ofReal (ε*(L/N)^2) := by
  obtain ⟨cap,hcap,floor,h⟩ :=
    P.taylorActualPlanarInputActivity_and_rawReadout_le_of_uniformLocalValueDefects c0 hc
  refine ⟨cap,hcap,floor,?_⟩
  intro κ hκ R hR hfloor ε hε
  obtain ⟨a,M₀,η,_,ha,hM₀,hη,_,h⟩ := h κ hκ R hR hfloor ε hε
  refine ⟨a,M₀,η,ha,hM₀,hη,?_⟩
  intro t L N J ht hN hm hsize hgrid hz hlocal
  obtain ⟨hv,_,hin⟩ := h t L N J ht hN hm hsize hgrid hz hlocal
  exact ⟨hv,hin⟩

/-- A single tolerance for the finite-to-limit local jet defects
suffices to obtain the volume-wise signed comparison and vacuum
nonvanishing at every incoming scale. The value is measured in
engineering units, while both slopes and the quartic are unscaled. -/
theorem taylorActualPlanarDefect_finiteSize_le_of_uniformLocalValueDefects
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ b ρ D a M₀ η : ℝ, 0 < b ∧ 1 ≤ ρ ∧ 0 ≤ D ∧ 0 < a ∧ 0 < M₀ ∧ 0 < η ∧
      ∀ (t L : ℝ) (N J : ℕ), |t| ≤ a → 0 < N → L ≤ N*(Real.pi/c0) →
        M₀*(2 : ℝ)^J ≤ L →
        (∀ n ∈ irModes c0 L, 4*|n.1| < N ∧ 4*|n.2| < N) →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        (∀ j < J,
          let V := P.pureLocalPotential c0 t j
          let d := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
          (∀ w, (2 : ℝ)^j * ‖d.nu w‖ ≤ η) ∧
          (∀ w, ‖d.grad w‖ ≤ η) ∧ ‖d.quartic‖ ≤ η) →
        (∀ j < J, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0) ∧
        ∀ j ≤ J, ∀ {M : ℝ}, 0 < M → M*(2 : ℝ)^J ≤ L → ∀ g,
          taylorJetDiameterPhysicalActivity L N j b ρ
            (P.taylorActualNormalizedPrefix c0 t L N j - P.taylorNormalizedPlanarPrefix c0 t L N j) g ≤
            ENNReal.ofReal ((D/M^2)*(L/N)^2) := by
  obtain ⟨cap,hcap,floor,hinputs⟩ := P.taylorActualPlanarInputActivity_of_uniformLocalValueDefects c0 hc
  obtain ⟨κ,b,R,ε,D,hκ,hκcap,hb,hR,hfloor,hε,hD,ρ,hρ,_,hcompare⟩ :=
    P.taylorActualPlanarDefect_finiteSize_le_of_activity c0 hc hcap floor
  obtain ⟨a,M₀,η,ha,hM₀,hη,hinputs⟩ := hinputs κ ⟨hκ,hκcap⟩ R hR hfloor ε hε
  refine ⟨b,ρ,D,a,M₀,η,hb,hρ,hD,ha,zero_lt_one.trans_le hM₀,hη,?_⟩
  intro t L N J ht hN hm hsize hgrid hz hlocal
  obtain ⟨hv,hin⟩ := hinputs t L N J ht hN hm hsize hgrid hz hlocal
  have hJ : (2 : ℝ)^J ≤ L := (le_mul_of_one_le_left (by positivity) hM₀).trans hsize
  exact ⟨hv,hcompare t L N J hN hJ hm hz hin⟩

/-- The deterministic refining grid satisfies the mesh and mode
requirements on the same dyadic window after increasing its fixed
minimum period. -/
theorem taylorActualPlanarDefect_limitGrid_finiteSize_le_of_uniformLocalValueDefects
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ b ρ D a M₀ η : ℝ, 0 < b ∧ 1 ≤ ρ ∧ 0 ≤ D ∧ 0 < a ∧ 0 < M₀ ∧ 0 < η ∧
      ∀ (t L : ℝ) (J : ℕ), |t| ≤ a → ∀ {M : ℝ}, M₀ ≤ M → M*(2 : ℝ)^J ≤ L →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        (∀ j < J,
          let V := P.pureLocalPotential c0 t j
          let d := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
          (∀ w, (2 : ℝ)^j * ‖d.nu w‖ ≤ η) ∧
          (∀ w, ‖d.grad w‖ ≤ η) ∧ ‖d.quartic‖ ≤ η) →
        (∀ j < J, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0) ∧
        ∀ j ≤ J, let N := limitGridSize c0 L
          ∀ g, taylorJetDiameterPhysicalActivity L N j b ρ
            (P.taylorActualNormalizedPrefix c0 t L N j - P.taylorNormalizedPlanarPrefix c0 t L N j) g ≤
            ENNReal.ofReal ((D/M^2)*(L/N)^2) := by
  obtain ⟨b,ρ,D,a,M₀,η,hb,hρ,hD,ha,hM₀,hη,hcmp⟩ :=
    P.taylorActualPlanarDefect_finiteSize_le_of_uniformLocalValueDefects c0 hc
  let M₁ := max M₀ (max 1 (c0/Real.pi))
  have hM₁ : 0 < M₁ := hM₀.trans_le (le_max_left _ _)
  refine ⟨b,ρ,D,a,M₁,η,hb,hρ,hD,ha,hM₁,hη,?_⟩
  intro t L J ht M hM hL hz herr
  let N := limitGridSize c0 L
  have hM0 : 0 < M := hM₁.trans_le hM
  have hML : M ≤ L :=
    (le_mul_of_one_le_right hM0.le (one_le_pow₀ (by norm_num))).trans hL
  have hN : 0 < N := limitGridSize_pos c0 L
  have hL1 : 1 ≤ L := ((le_max_left (1 : ℝ) (c0/Real.pi)).trans
    ((le_max_right M₀ _).trans hM)).trans hML
  have hcL : c0/Real.pi ≤ L := ((le_max_right (1 : ℝ) (c0/Real.pi)).trans
    ((le_max_right M₀ _).trans hM)).trans hML
  have hmesh : L ≤ N*(Real.pi/c0) := by
    rw [mul_comm (N : ℝ)]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mp
    calc
      L / N ≤ 1/L := limitGridSize_mesh_le c0 hL1
      _ ≤ 1/(c0/Real.pi) := one_div_le_one_div_of_le (div_pos hc Real.pi_pos) hcL
      _ = Real.pi/c0 := by field_simp
  have hs : M₀*(2 : ℝ)^J ≤ L :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hM) (by positivity)).trans hL
  obtain ⟨hv,hd⟩ := hcmp t L N J ht hN hmesh hs (limitGridSize_modes c0 L) hz herr
  exact ⟨hv,fun j hj g => hd j hj hM0 hL g⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
