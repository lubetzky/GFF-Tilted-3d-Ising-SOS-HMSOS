-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderMassFinite
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderReadoutLimit
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderRestartMass
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPrefixBudget
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorHistoryCoupling
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSectorTransport
import Mathlib.Tactic

/-! # Uniform geometric endpoint-order bounds for the four local tests -/

public section

open scoped ENNReal
open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The centered mode readout of a fixed signed shell order before the
ordered Taylor projection. -/
@[expose] noncomputable def taylorCorrectionFreeShellOrder
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) (i : LocalValuesComponent) (n : ℕ) : ℂ :=
  let z := P.pureLocalScalarRatio c0 t
  let f := (t : ℂ)*((L : ℂ)/N)^2
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (z k))
  let W m := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k m) +
    if m = 0 then f • taylorJetQuartic N else 0
  i.get (finiteLocalValues c0 L (taylorGridAverage c0 L N
    (taylorJetReadout c0 L N (siteLogTotalOrder C W (n+1)))))

/-- Geometric endpoint-order domination bounds both the anchored tests
and their difference from the untrimmed centered tests. The latter
earns an additional inverse rescaled period from the irrelevant trim.
The coupling dilation keeps the actual scalar ratios fixed. -/
theorem taylorCorrectionFreeOrder_decay_and_samplerError_of_admissibleGrid
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) (R : ℝ) (hR₁ : 1 ≤ R) :
    ∃ a M K : ℝ, 0 < a ∧ 1 ≤ M ∧ 0 ≤ K ∧
      ∀ (t L : ℝ) (k : ℕ), |t| < a → M*(2 : ℝ)^(k+1) ≤ L →
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ {N : ℕ}, 0 < N → L ≤ N * (Real.pi/c0) →
      (∀ m ∈ irModes c0 L, 4*|m.1| < N ∧ 4*|m.2| < N) → ∀ i n,
        ‖P.taylorCorrectionFreeAnchoredOrder c0 t L N k i n‖ ≤ K*(R⁻¹)^n ∧
        ‖P.taylorCorrectionFreeShellOrder c0 t L N k i n -
          P.taylorCorrectionFreeAnchoredOrder c0 t L N k i n‖ ≤
          K*(R⁻¹)^n*((2 : ℝ)^k/L) := by
  let H := Real.pi/c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κ₄,hκ₄,htrim⟩ := taylorJetDiameterPhysicalActivity_trimOrdered_le c0 hc H hH
  obtain ⟨κ₁,hκ₁,hpre⟩ := P.orderedTaylorHistoryOrder_prefix_mass_of_smallRatios c0 hc
  obtain ⟨κ₂,ρ₂,hκ₂,hρ₂,htail⟩ := P.taylorJetDiameterPhysicalActivity_totalOrderTail_le_of_supportMass c0 hc
  obtain ⟨κ₃,hκ₃,hvq⟩ := finiteLocalValues_averagedOrderedLocal_valueQuartic_le_of_activity c0 hc
  let κ := min κ₁ (min κ₂ (min κ₃ κ₄))
  have hκ : 0 < κ := lt_min hκ₁ (lt_min hκ₂ (lt_min hκ₃ hκ₄))
  obtain ⟨A₄,hA₄,htrim⟩ := htrim κ
    ⟨hκ, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨ρ₁,hρ₁,hpre⟩ := hpre κ ⟨hκ,min_le_left _ _⟩
  obtain ⟨A,hA,hvq⟩ := hvq κ ⟨hκ,(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨A₁,hA₁,hfirst⟩ := norm_averagedOrderedLocal_firstSlope_le_of_spatialActivity hκ
  obtain ⟨A₂,hA₂,hsecond⟩ := norm_averagedOrderedLocal_secondSlope_le_of_spatialActivity hκ
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρ := max (max ρ₁ ρ₂) (8*max 1 γ)
  have hρ₁' : ρ₁ ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ₂' : ρ₂ ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρb : 8*max 1 γ ≤ ρ := le_max_right _ _
  have h7 : 1 ≤ 7*ρ/8 := by linarith [le_max_left (1:ℝ) γ]
  have hR : 7*ρ/8 + max 1 (1*γ) ≤ ρ := by rw [one_mul]; linarith
  have hρ : 0 < ρ := zero_lt_one.trans_le (hρ₁.trans hρ₁')
  obtain ⟨a₀,D,ha₀,hD,hpre⟩ := hpre ρ hρ₁'
  obtain ⟨ε,B,hε,hB,htail⟩ := htail κ ⟨hκ,(min_le_right _ _).trans (min_le_left _ _)⟩ ρ hρ₂'
  have hRp : 0 < R := zero_lt_one.trans_le hR₁
  let a := min a₀ (min 1 (ε/(D+ρ^4))) / R
  have ha : 0 < a := div_pos (lt_min ha₀ (lt_min zero_lt_one (div_pos hε (by positivity)))) hRp
  let Emax := ε + (D + B*ε^2)
  let Dmax := 24 * (Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) : ℝ) * (A₄*Emax) *
    (4*Real.pi)
  let K := max (max A (max A₁ A₂)*Emax) Dmax
  let M := max (max (max 1 (c0/Real.pi)) (2*Real.pi/c0)) (2*Real.pi)
  have hM : 1 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hK : 0 ≤ K := (show 0 ≤ max A (max A₁ A₂)*Emax by dsimp [Emax]; positivity).trans
    (le_max_left _ _)
  refine ⟨a,M,K,ha,hM,hK,?_⟩
  intro t L k ht hvolume hz N hN hm hgrid
  let t' := R*t
  have ht' : |t'| < min a₀ (min 1 (ε/(D+ρ^4))) := by
    dsimp [t']
    rw [abs_mul, abs_of_nonneg hRp.le, mul_comm]
    exact (lt_div_iff₀ hRp).mp ht
  let δ := D*t'^2
  let u := δ + |t'| * ρ^4
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht₁ : |t'| ≤ 1 := ht'.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htε : |t'| * (D+ρ^4) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (ht'.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : u ≤ ε := by
    have ht₂ : t'^2 ≤ |t'| := by
      nlinarith only [sq_abs t', mul_le_mul_of_nonneg_left ht₁ (abs_nonneg t')]
    dsimp only [u,δ]
    nlinarith only [mul_le_mul_of_nonneg_left ht₂ hD.le,htε]
  let E := u + (δ + B*u^2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let D' := 24 * (Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) : ℝ) * (A₄*E) *
    (4*Real.pi)
  have hEmax : E ≤ Emax := by
    have hδD : δ ≤ D := by
      dsimp only [δ]
      have ht₂ : t'^2 ≤ 1 := by
        nlinarith only [sq_abs t', mul_le_mul_of_nonneg_left ht₁ (abs_nonneg t'), ht₁]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₂ hD.le
    exact add_le_add hsmall (add_le_add hδD
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hsmall 2) hB.le))
  have hAK : max A (max A₁ A₂)*E ≤ K :=
    (mul_le_mul_of_nonneg_left hEmax (by positivity)).trans (le_max_left _ _)
  have hDK : D' ≤ K := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp only [D',Dmax]
    gcongr
  have hsizeOf {m : ℝ} (hm : m ≤ M) : m*(2 : ℝ)^(k+1) ≤ L :=
    (mul_le_mul_of_nonneg_right hm (by positivity)).trans hvolume
  obtain ⟨hL,hLsize,_,_,_,hmodes⟩ :=
    limitGridSize_admissible_of_dyadicSize hc (k+1) (hsizeOf (le_max_left _ _))
  have hLk : (2 : ℝ)^k ≤ L :=
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)).trans hLsize
  have hcorner := hsizeOf ((le_max_right _ _).trans (le_max_left _ _) : 2*Real.pi/c0 ≤ M)
  have hsize := hsizeOf (le_max_right _ _ : 2*Real.pi ≤ M)
  let z := P.pureLocalScalarRatio c0 t
  let f := (t : ℂ)*((L : ℂ)/N)^2
  let f' := (t' : ℂ)*((L : ℂ)/N)^2
  let V n := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f' k n)
  let W n := V n + if n = 0 then f' • taylorJetQuartic N else 0
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (z k))
  have hV := hpre t' (ht'.trans_le (min_le_left _ _)) k hLk hN hm z hz
  obtain ⟨M,_,hMe,hM,hMb⟩ := P.orderedTaylorHistoryOrder_input_supportMass c0 L N k z t' δ hδ hκ.le hρ hV
  let rsmall := 7*ρ/8
  let cell := (L/N)^2
  have hζ : ‖z k‖ ≤ 1/2 := (hz k le_rfl).trans (by norm_num)
  have hsρ : rsmall ≤ ρ := by dsimp only [rsmall]; linarith only [hρ]
  have hW n g : taylorJetDiameterPhysicalActivity L N k κ rsmall (W n) g ≤ ENNReal.ofReal (u*cell) := by
    refine (taylorJetDiameterPhysicalActivity_mono_valence L N k κ (by positivity) hsρ (W n) g).trans ?_
    refine le_trans ?_ (hMb g)
    unfold taylorJetDiameterPhysicalActivity rootedJetActivity
    refine Finset.sum_le_sum fun S _ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' (mul_le_mul' ((ENNReal.le_tsum n).trans_eq (hM S)) le_rfl) le_rfl
  have hU n g : taylorJetDiameterPhysicalActivity L N k κ rsmall (siteLogCoefficient C (V n) 1 - V n) g ≤
      ENNReal.ofReal (δ*cell) := by
    have h := P.orderedTaylorHistoryOrder_contraction_mass_le c0 hc hL N k z f' hζ hκ.le
      (σ := 1) le_rfl h7 hR g
    dsimp only at h
    rw [one_pow,inv_one,ENNReal.ofReal_one,one_mul] at h
    exact (ENNReal.le_tsum (f := fun m => taylorJetDiameterPhysicalActivity L N k κ rsmall
      (siteLogCoefficient C (V m) 1 - V m) g) n).trans (h.trans (hV g))
  have hT n g : taylorJetDiameterPhysicalActivity L N k κ rsmall (siteLogTotalOrderTail C W (n+1)) g ≤
      ENNReal.ofReal (B*u^2*cell) := by
    have h := htail (z k) hζ k hL hN hm W M hMe (fun S => (hM S).le) u hu hsmall hMb g
    exact (ENNReal.le_tsum (f := fun m => taylorJetDiameterPhysicalActivity L N k κ rsmall
      (siteLogTotalOrderTail C W m) g) (n+1)).trans h
  have hd n g : taylorJetDiameterPhysicalActivity L N k κ rsmall (siteLogTotalOrder C W (n+1)) g ≤
      ENNReal.ofReal (E*cell) := by
    rw [siteLogTotalOrder_succ_eq_one_add_tail]
    have hlin : siteLogCoefficient C (W n) 1 = W n + (siteLogCoefficient C (V n) 1 - V n) := by
      -- The one-endpoint covariance correction to the quartic vanishes.
      by_cases hn : n = 0
      · have hQ := P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN k (z k)
        change siteLogCoefficient C (taylorJetQuartic N) 1 = _ at hQ
        have hh : siteLogCoefficient C (W n) 1 =
            siteLogCoefficient C (V n) 1 + f' • siteLogCoefficient C (taylorJetQuartic N) 1 := by
          simp [W,hn,siteLogCoefficient,gaussianCovarianceJointCumulant,gaussianJointCumulant_singleton,
            externalCovarianceFunctional_doubled]
        rw [hh,hQ]
        simp only [W,hn,ite_true]
        abel
      · simp [W,hn]
    rw [hlin]
    refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans ?_
    refine (add_le_add ((taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      (add_le_add (hW n g) (hU n g))) (hT n g)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [E]
    ring
  obtain ⟨h00,_⟩ := hmodes (0,0) (by simp)
  obtain ⟨h10,_⟩ := hmodes (-1,0) (by simp)
  obtain ⟨h01,_⟩ := hmodes (0,-1) (by simp)
  obtain ⟨h11,_⟩ := hmodes (-1,-1) (by simp)
  have hgrid' n (hn : n ∈ irModes c0 L) : 2*|n.1| < N ∧ 2*|n.2| < N := by
    obtain ⟨h₁,h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1],by linarith [abs_nonneg n.2]⟩
  intro i n
  let Z := siteLogTotalOrder C W (n+1)
  have hb : ‖orderedLocalComponentLinear c0 L N k i Z‖ ≤ max A (max A₁ A₂)*E := by
    let V' := taylorGridAverage c0 L N (taylorJetReadout c0 L N
      (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true Z))
    change ‖finiteComponentLinear c0 L i V'‖ ≤ max A (max A₁ A₂)*E
    cases i with
    | value w =>
      rw [finiteComponentLinear_apply]
      have ht := (hvq hN k hcorner hsize hLk hm hgrid' h7 hE Z (hd n)).1 w
      refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (ht.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE
    | firstSlope w =>
      exact (hfirst c0 hL hN hgrid h00 h10 h01 h11 k w h7 hE Z (hd n)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE)
    | secondSlope w =>
      exact (hsecond c0 hL hN hgrid h00 h10 h01 h11 k w h7 hE Z (hd n)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hE)
    | quartic =>
      rw [finiteComponentLinear_apply]
      exact (hvq hN k hcorner hsize hLk hm hgrid' h7 hE Z (hd n)).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  let T := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank
  let I := taylorJetGridAverage N (T false Z)
  let F := finiteLocalValues c0 L (taylorJetReadout c0 L N I)
  have hmesh : (L/(2 : ℝ)^(k+1))/N ≤ H := by
    refine (div_le_div_of_nonneg_right (div_le_self hL.le (one_le_pow₀ (by norm_num)))
      (Nat.cast_nonneg N)).trans ?_
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [H,mul_comm] using hm)
  have hI g : taylorJetDiameterPhysicalActivity L N (k+1) κ ρ I g ≤
      ENNReal.ofReal ((A₄*E)*(L/N)^2) := by
    have hone : siteRescaleEven (1 : ℂ) (T false Z) = T false Z := by
      apply (monomialBasis (taylorJetDim N)).ext_elem
      intro S
      rw [repr_siteRescaleEven,one_pow,one_mul]
    exact taylorJetDiameterPhysicalActivity_gridAverage_le L hN (k+1) κ ρ (T false Z) _ (fun p => by
      have hp := htrim k hLk taylorTrimLegLexRank hN hmesh (ρ := ρ) hρ.le 1 (by norm_num)
        Z (E*(L/N)^2) (by positivity) (hd n) p
      simpa only [inv_one, ← show T false Z = taylorTrimLinearOrdered c0 L k
        taylorTrimLegLexRank false Z from rfl,hone,← mul_assoc] using hp) g
  have hIE S (hS : (monomialBasis (taylorJetDim N)).repr I S ≠ 0) :
      shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
    refine (taylorJetGridAverage_irrelevant_of_support (T false Z) ?_ S hS).2.2
    refine taylorTrimLinearOrdered_irrelevant_of_even c0 L k taylorTrimLegLexRank Z ?_
    intro U hU
    apply siteLogTotalOrder_even_of_even C W _ (n+1) U
      (by simpa only [Module.Basis.coord_apply] using hU)
    intro q V hq
    apply hMe V
    intro hzero
    apply hq
    rw [Module.Basis.coord_apply]
    apply norm_eq_zero.mp
    have hm' := (ENNReal.le_tsum (f := fun m =>
      ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (W m) V‖) q).trans_eq (hM V)
    rw [hzero,norm_zero,ENNReal.ofReal_zero,le_zero_iff] at hm'
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hm') (norm_nonneg _)
  have hres := finiteLocalValues_taylorIrrelevant_scaled_le_of_activity c0 hL hN (k+1)
    hsize hκ.le (by linarith only [h7]) (show 0 ≤ A₄*E by positivity) I hI hIE
  have hF : ‖i.get F‖ ≤ D'*((2 : ℝ)^k/L) := by
    have hB : 24 * (Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) : ℝ) * (A₄*E) *
        (2*Real.pi*(2 : ℝ)^(k+1)/L) = D'*((2 : ℝ)^k/L) := by
      simp only [D',pow_succ]
      ring
    rw [← hB]
    cases i with
    | value w =>
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (hres.1 w)
    | firstSlope w =>
      exact (le_max_left _ _ : ‖(F.grad w).1‖ ≤ _).trans ((Prod.norm_def (F.grad w)).symm ▸ hres.2.1 w)
    | secondSlope w =>
      exact (le_max_right _ _ : ‖(F.grad w).2‖ ≤ _).trans ((Prod.norm_def (F.grad w)).symm ▸ hres.2.1 w)
    | quartic => exact hres.2.2
  let P₀ := (taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap
  have hsplit : localValuesDifference (finiteLocalValues c0 L (P₀ Z))
      (finiteLocalValues c0 L (P₀ (T true Z))) = F := by
    let p := projectPureLocalModes (lowShellModes c0 L (k+1))
    have hp := congrArg (taylorGridAverage c0 L N)
      (retainedTaylorJetReadout_taylorTrimLinearOrdered c0 hc hL hN hgrid' k taylorTrimLegLexRank Z)
    have hproj : p (P₀ (T true Z)) + p (P₀ (T false Z)) = p (P₀ Z) := by
      simpa only [retainedTaylorJetReadout,AlgHom.comp_apply,← projectPureLocalModes_taylorGridAverage,
        P₀,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_add,p,T] using hp
    have hproj' : p (P₀ Z - P₀ (T true Z)) = p (P₀ (T false Z)) := by
      rw [map_sub, ← hproj, add_sub_cancel_left]
    have hr := congrArg (finiteLocalValues c0 L) hproj'
    have hmodes' := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL (k+1) hcorner
    rw [show p = projectPureLocalModes (lowShellModes c0 L (k+1)) from rfl,
      finiteLocalValues_projectPureLocalModes c0 _ _ hmodes',
      finiteLocalValues_projectPureLocalModes c0 _ _ hmodes',finiteLocalValues_sub] at hr
    have havg : F = finiteLocalValues c0 L (P₀ (T false Z)) :=
      congrArg (finiteLocalValues c0 L) (taylorJetReadout_gridAverage c0 L hN (T false Z))
    exact hr.trans havg.symm
  have htest : (finiteComponentLinear c0 L i).comp P₀ Z -
      orderedLocalComponentLinear c0 L N k i Z = i.get F := by
    change finiteComponentLinear c0 L i (P₀ Z) - finiteComponentLinear c0 L i (P₀ (T true Z)) = _
    rw [← map_sub,finiteComponentLinear_apply,finiteLocalValues_sub,hsplit]
  have hf : f' = (R : ℂ)*f := by dsimp [f',f,t']; push_cast; ring
  have hW' q : W q = (R : ℂ)^(q+1) •
      (siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
        if q = 0 then f • taylorJetQuartic N else 0) := by
    simp only [W,V,hf,P.orderedTaylorHistoryOrder_smul_coupling,map_smul,smul_add]
    by_cases hq : q = 0 <;> simp [hq,mul_smul]
  have hZ : orderedLocalComponentLinear c0 L N k i Z =
      (R : ℂ)^(n+1) • P.taylorCorrectionFreeAnchoredOrder c0 t L N k i n := by
    change orderedLocalComponentLinear c0 L N k i (siteLogTotalOrder C W (n+1)) = _
    rw [funext hW',siteLogTotalOrder_smul_degree,map_smul]
    rfl
  have h2 : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hRp.le]
  have hraw : (finiteComponentLinear c0 L i).comp P₀ Z =
      (R : ℂ)^(n+1) • P.taylorCorrectionFreeShellOrder c0 t L N k i n := by
    change (finiteComponentLinear c0 L i).comp P₀ (siteLogTotalOrder C W (n+1)) = _
    rw [funext hW',siteLogTotalOrder_smul_degree,map_smul]
    simp only [taylorCorrectionFreeShellOrder,P₀,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      finiteComponentLinear_apply,C,f,z]
  rw [hraw,hZ,← smul_sub] at htest
  rw [← htest,norm_smul,norm_pow,h2] at hF
  rw [hZ,norm_smul,norm_pow,h2] at hb
  have hpow : (0 : ℝ) < R^(n+1) := by positivity
  have hdec : (R^(n+1))⁻¹ ≤ (R⁻¹)^n := by
    rw [pow_succ,mul_inv,← inv_pow]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hR₁)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ (max A (max A₁ A₂)*E) / R^(n+1) :=
        (le_div_iff₀ hpow).mpr (by simpa only [mul_comm] using hb)
      _ ≤ K*(R⁻¹)^n := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hAK hdec (by positivity) hK
  · have hr : ‖P.taylorCorrectionFreeShellOrder c0 t L N k i n -
          P.taylorCorrectionFreeAnchoredOrder c0 t L N k i n‖ ≤
        D'*((2 : ℝ)^k/L)/R^(n+1) :=
      (le_div_iff₀ hpow).mpr (by simpa only [mul_comm] using hF)
    refine hr.trans ?_
    rw [div_eq_mul_inv,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hDK hdec (by positivity) hK) (by positivity)

/-- Geometric endpoint-order domination bounds both the anchored tests
and their difference from the untrimmed centered tests. The latter
earns an additional inverse rescaled period from the irrelevant trim.
The doubled coupling keeps the actual scalar ratios fixed. -/
theorem taylorCorrectionFreeOrder_geometric_and_samplerError_of_admissibleGrid
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a M K : ℝ, 0 < a ∧ 1 ≤ M ∧ 0 ≤ K ∧
      ∀ (t L : ℝ) (k : ℕ), |t| < a → M*(2 : ℝ)^(k+1) ≤ L →
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ {N : ℕ}, 0 < N → L ≤ N * (Real.pi/c0) →
      (∀ m ∈ irModes c0 L, 4*|m.1| < N ∧ 4*|m.2| < N) → ∀ i n,
        ‖P.taylorCorrectionFreeAnchoredOrder c0 t L N k i n‖ ≤ K*(1/2 : ℝ)^n ∧
        ‖P.taylorCorrectionFreeShellOrder c0 t L N k i n -
          P.taylorCorrectionFreeAnchoredOrder c0 t L N k i n‖ ≤
          K*(1/2 : ℝ)^n*((2 : ℝ)^k/L) := by
  simpa only [show (2 : ℝ)⁻¹ = 1/2 by norm_num] using
    P.taylorCorrectionFreeOrder_decay_and_samplerError_of_admissibleGrid c0 hc 2 (by norm_num)

/-- The sampler estimate on the canonical refining grids. -/
theorem taylorCorrectionFreeOrder_geometric_and_samplerError_of_dyadicSize
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a M K : ℝ, 0 < a ∧ 1 ≤ M ∧ 0 ≤ K ∧
      ∀ (t L : ℝ) (k : ℕ), |t| < a → M*(2 : ℝ)^(k+1) ≤ L →
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) → ∀ i n,
        ‖P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i n‖ ≤ K*(1/2 : ℝ)^n ∧
        ‖P.taylorCorrectionFreeShellOrder c0 t L (limitGridSize c0 L) k i n -
          P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i n‖ ≤
          K*(1/2 : ℝ)^n*((2 : ℝ)^k/L) := by
  obtain ⟨a,M,K,ha,hM,hK,h⟩ :=
    P.taylorCorrectionFreeOrder_geometric_and_samplerError_of_admissibleGrid c0 hc
  let G := max (max 1 (c0/Real.pi)) (2*Real.pi/c0)
  refine ⟨a,max M G,K,ha,hM.trans (le_max_left _ _),hK,?_⟩
  intro t L k ht hL hz
  have hwindow {m : ℝ} (hm : m ≤ max M G) : m*(2 : ℝ)^(k+1) ≤ L :=
    (mul_le_mul_of_nonneg_right hm (by positivity)).trans hL
  obtain ⟨_,_,hN,hm,hgrid,_⟩ :=
    limitGridSize_admissible_of_dyadicSize hc (k+1) (hwindow (le_max_right _ _))
  exact h t L k ht (hwindow (le_max_left _ _)) hz hN hm hgrid

/-- Eventual geometric domination at each fixed shell, obtained from the
uniform estimate on the dyadic volume window. -/
theorem taylorCorrectionFreeOrder_geometric_and_samplerError_of_smallRatios
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a → ∀ k : ℕ,
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop, ∀ i n,
        ‖P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i n‖ ≤ K*(1/2 : ℝ)^n ∧
        ‖P.taylorCorrectionFreeShellOrder c0 t L (limitGridSize c0 L) k i n -
          P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i n‖ ≤
          K*(1/2 : ℝ)^n*((2 : ℝ)^k/L) := by
  obtain ⟨a,M,K,ha,_,hK,h⟩ :=
    P.taylorCorrectionFreeOrder_geometric_and_samplerError_of_dyadicSize c0 hc
  refine ⟨a,ha,fun t ht k hz => ⟨K,hK,?_⟩⟩
  filter_upwards [eventually_ge_atTop (M*(2 : ℝ)^(k+1))] with L hL
  exact h t L k ht hL hz

/-- Every anchored component has a geometric dominator in total endpoint
order. The doubled coupling is used only for the order estimate, keeping
the actual scalar ratios fixed. -/
theorem taylorCorrectionFreeAnchoredOrder_geometric_of_smallRatios
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a → ∀ k : ℕ,
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop, ∀ i n,
        ‖P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i n‖ ≤ K*(1/2 : ℝ)^n := by
  obtain ⟨a,ha,h⟩ := P.taylorCorrectionFreeOrder_geometric_and_samplerError_of_smallRatios c0 hc
  refine ⟨a,ha,fun t ht k hz => ?_⟩
  obtain ⟨K,hK,hest⟩ := h t ht k hz
  exact ⟨K,hK,hest.mono fun _ h i n => (h i n).1⟩

/-- The mass and the geometric dominator leave only the fixed-order
spatial limits in the positive-scale construction. The resulting
construction includes the eventual vacuum clause at every shell. -/
theorem pureLocalConstruction_of_positiveScale_fixedOrderLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hlimit : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ, 0 < k →
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ i n, ∃ v, Tendsto
        (fun L => P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i (n+1))
        atTop (nhds v)) :
    P.PureLocalConstruction c0 := by
  obtain ⟨a₁,ha₁,hmass⟩ := P.taylorCorrectionFreeMixedOrderMassFinite_of_smallRatios c0 hc
  obtain ⟨a₂,ha₂,hgeom⟩ := P.taylorCorrectionFreeAnchoredOrder_geometric_of_smallRatios c0 hc
  let a := min a₀ (min a₁ a₂)
  refine P.pureLocalConstruction_of_positiveScale_orderLimits c0 hc
    (show 0 < a from lt_min ha₀ (lt_min ha₁ ha₂)) ?_
  intro t ht k hk hprior
  have hz j (hj : j ≤ k) := (hprior j hj).2
  have ht₁ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht₂ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,_,hG⟩ := hgeom t ht₂ k hz
  refine ⟨?_,fun i => ⟨⟨K,1/2,by norm_num,by norm_num,?_⟩,?_⟩⟩
  · filter_upwards [eventually_limitGridSize_admissible hc k] with L hL
    exact hmass t ht₁ k hL.2.1 hL.2.2.1 hL.2.2.2.1 hz
  · exact hG.mono fun _ h n => h i n
  · exact hlimit t (ht.trans_le (min_le_left _ _)) k hk hprior i

end TiltedIsing.Impl.Reference.GMT20Parameters
