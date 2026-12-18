-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionFreeLimits
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTotalOrder
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse
import all TiltedIsing.Impl.Reference.GMT17PureLocalSelfContractionScale
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeReadout
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorFirstSlopeResponse
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInitial
import Mathlib.Tactic

/-! # Total-order limit criterion for the correction-free jets

Summing the limits of the total-order tests gives the local jets by
the dominated-series argument of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The individual complex tests making up the local readout. -/
inductive LocalValuesComponent
  | value (w : ℤˣ)
  | firstSlope (w : ℤˣ)
  | secondSlope (w : ℤˣ)
  | quartic

/-- Select the indicated component of the local values. -/
@[expose] def LocalValuesComponent.get (i : LocalValuesComponent) (r : LocalValues) : ℂ :=
  match i with
  | .value w => r.nu w
  | .firstSlope w => (r.grad w).1
  | .secondSlope w => (r.grad w).2
  | .quartic => r.quartic

private noncomputable def finiteQuarticLinear (c0 L : ℝ) : Alg (irDim c0 L) →ₗ[ℂ] ℂ := by
  classical
  exact if h : ((0,0) : ℤ × ℤ) ∈ irModes c0 L then
    let a := irEquiv c0 L (⟨(0,0),h⟩,1)
    let b := irEquiv c0 L (⟨(0,0),h⟩,-1)
    (L : ℂ)^6 • (basis _).coord {phiIdx a false,phiIdx a true,phiIdx b false,phiIdx b true}
  else 0

private noncomputable def finiteComponentLinear (c0 L : ℝ) (i : LocalValuesComponent) :
    Alg (irDim c0 L) →ₗ[ℂ] ℂ :=
  match i with
  | .value w => (4 : ℂ)⁻¹ • (twoPointKernelLinear c0 L (0,0) w + twoPointKernelLinear c0 L (-1,0) w +
      twoPointKernelLinear c0 L (0,-1) w + twoPointKernelLinear c0 L (-1,-1) w)
  | .firstSlope w => finiteFirstSlope c0 L w
  | .secondSlope w => finiteSecondSlope c0 L w
  | .quartic => finiteQuarticLinear c0 L

private theorem finiteComponentLinear_apply (c0 L : ℝ) (i : LocalValuesComponent)
    (V : Alg (irDim c0 L)) :
    finiteComponentLinear c0 L i V = i.get (finiteLocalValues c0 L V) := by
  cases i with
  | value w =>
    change (4 : ℂ)⁻¹ * (twoPointKernel c0 L V (0,0) w + twoPointKernel c0 L V (-1,0) w +
      twoPointKernel c0 L V (0,-1) w + twoPointKernel c0 L V (-1,-1) w) = _
    rw [mul_comm]
    rfl
  | firstSlope w => exact finiteFirstSlope_apply c0 L w V
  | secondSlope w => exact finiteSecondSlope_apply c0 L w V
  | quartic =>
    simp only [finiteComponentLinear,LocalValuesComponent.get,finiteLocalValues]
    unfold finiteQuarticLinear quarticKernel
    split_ifs <;> rfl

/-- The component test after ordered localization and translation averaging. -/
noncomputable def orderedLocalComponentLinear (c0 L : ℝ) (N k : ℕ) (i : LocalValuesComponent) :
    Algebra (taylorJetDim N) →ₗ[ℂ] ℂ :=
  (finiteComponentLinear c0 L i).comp ((taylorGridAverage c0 L N).comp
    ((taylorJetReadout c0 L N).toLinearMap.comp (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true)))

/-- The anchored correction-free coefficient with exactly n + 1
prescribed quartic endpoints. -/
@[expose] noncomputable def taylorCorrectionFreeAnchoredOrder
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) (i : LocalValuesComponent) (n : ℕ) : ℂ :=
  let z := P.pureLocalScalarRatio c0 t
  let f := (t : ℂ)*((L : ℂ)/N)^2
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (z k))
  let W m := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k m) +
    if m = 0 then f • taylorJetQuartic N else 0
  orderedLocalComponentLinear c0 L N k i (siteLogTotalOrder C W (n+1))

/-- Absolute mixed-order summability on the positive scales through k. -/
@[expose] def TaylorCorrectionFreeMixedOrderMassFinite
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) : Prop :=
  let z := P.pureLocalScalarRatio c0 t
  let f := (t : ℂ)*((L : ℂ)/N)^2
  ∀ j ≤ k, 0 < j → ∀ S, Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
    ‖(monomialBasis (taylorJetDim N)).coord S
      (siteMixedLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L j (z j))) (fun i =>
          siteRescaleEven (1+z j)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f j (u i)) +
            if u i = 0 then f • taylorJetQuartic N else 0))‖

private theorem mixedOrderMass_firstShell_of_summable {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (Q : Algebra d) (p : Algebra d →ₗ[ℂ] ℂ)
    (h : Summable fun n => ‖p (siteLogCoefficient C Q n)‖) :
    Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
      ‖p (siteMixedLogCoefficient C (fun i => if u i = 0 then Q else 0))‖ := by
  classical
  have he (r : ℕ) (u : Fin (r+1) → ℕ) :
      siteMixedLogCoefficient C (fun i => if u i = 0 then Q else 0) =
        if u = fun _ => 0 then siteLogCoefficient C Q (r+1) else 0 := by
    by_cases hu : u = fun _ => 0
    · subst u
      simp only [ite_true]
      rfl
    · have hm : ∃ i, u i ≠ 0 := by
        by_contra! hf
        exact hu (funext hf)
      obtain ⟨i,hi⟩ := hm
      rw [ite_eq_right hu,← siteMixedLogMap_apply]
      exact (siteMixedLogMap C r).map_coord_zero i (ite_eq_right hi)
  simp only [he,apply_ite p,map_zero,apply_ite norm,norm_zero,tsum_ite_eq]
  exact (summable_nat_add_iff 1).mpr h

/-- The anchored test equals the signed total-degree series when the
mixed-order mass is finite. -/
theorem taylorCorrectionFreeAnchoredReadout_eq_tsum_of_orderMass
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
      ∀ {N : ℕ}, 0 < N → L ≤ N*(Real.pi/c0) →
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      P.TaylorCorrectionFreeMixedOrderMassFinite c0 t L N k →
      ∀ i,
        i.get (P.taylorCorrectionFreeAnchoredShellReadout c0 t L N k) =
          ∑' n, P.taylorCorrectionFreeAnchoredOrder c0 t L N k i n := by
  obtain ⟨a₁, ha₁, hseries⟩ := P.taylorCorrectionFreeLog_eq_basisTsum_totalOrder_of_orderMass c0 hc
  obtain ⟨κmax,hκmax,hguard⟩ := P.taylorCorrectionFreePrefix_activity_and_summable_of_smallRatios c0 hc
  have hκ : κmax/2 ∈ Set.Ioc 0 κmax := ⟨half_pos hκmax,(half_lt_self hκmax).le⟩
  obtain ⟨ρ,_,hguard⟩ := hguard (κmax/2) hκ
  obtain ⟨a₂,_,ha₂,_,hguard⟩ := hguard ρ le_rfl
  refine ⟨min a₁ a₂,lt_min ha₁ ha₂,?_⟩
  intro t ht k L hL N hN hm hz hmass i
  let z := P.pureLocalScalarRatio c0 t
  let C j := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L j (z j))
  let f := (t : ℂ)*((L : ℂ)/N)^2
  let Q := f • taylorJetQuartic N
  let b := monomialBasis (taylorJetDim N)
  have hzero S : Summable fun n => ‖b.coord S (siteLogCoefficient (C 0) Q n)‖ := by
    have hL1 : (2 : ℝ)^0 ≤ L :=
      (pow_le_pow_right₀ (by norm_num) (Nat.zero_le k)).trans hL
    have h := (hguard t (ht.trans (min_le_right _ _)) 0 hL1 hN hm
      (fun j hj => hz j (hj.trans (Nat.zero_le k)))).2 S
    simpa only [taylorCorrectionFreePrefix,zero_add,Q,f,C,b,z] using h
  have hmass' j (hj : j ≤ k) S : Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
    ‖b.coord S (siteMixedLogCoefficient (C j) (fun i =>
      siteRescaleEven (1+z j)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f j (u i)) +
        if u i = 0 then Q else 0))‖ := by
    cases j with
    | zero =>
      simpa only [orderedTaylorHistoryOrder,map_zero,zero_add] using
        mixedOrderMass_firstShell_of_summable (C 0) Q (b.coord S) (hzero S)
    | succ j => exact hmass (j+1) hj (Nat.succ_pos j) S
  obtain ⟨hs,he⟩ := hseries t (ht.trans (min_le_left _ _)) k hL hN hm hz hmass'
  let p := orderedLocalComponentLinear c0 L N k i
  have h := (basisTsum_readout_eq_tsum _ p hs).2
  rw [← he] at h
  refine Eq.trans ?_ h
  simp only [p,orderedLocalComponentLinear,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    finiteComponentLinear_apply,taylorCorrectionFreeAnchoredShellReadout]

/-- The one-endpoint coefficient is exactly the prescribed quartic at
every scale and has zero quadratic jets. -/
theorem taylorCorrectionFreeAnchoredOrder_zero
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (hcorner : (2*Real.pi/c0)*(2 : ℝ)^(k+1) ≤ L)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (i : LocalValuesComponent) :
    P.taylorCorrectionFreeAnchoredOrder c0 t L N k i 0 = i.get ⟨0,0,(t : ℂ)⟩ := by
  let z := P.pureLocalScalarRatio c0 t
  let f := (t : ℂ)*((L : ℂ)/N)^2
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (z k))
  let Q := f • taylorJetQuartic N
  let T := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank
  let A := taylorGridAverage c0 L N
  let B := taylorJetReadout c0 L N
  let R := projectPureLocalModes (lowShellModes c0 L (k+1))
  have h2grid n (hn : n ∈ irModes c0 L) : 2 * |n.1| < N ∧ 2 * |n.2| < N := by
    obtain ⟨h₁,h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1],by linarith [abs_nonneg n.2]⟩
  have hlog : siteLogCoefficient C Q 1 = Q := by
    change siteLogCoefficient C (f • taylorJetQuartic N) 1 = Q
    rw [siteLogCoefficient_one_smul,P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN k (z k)]
  have htr : R (A (B (T true Q))) = R (A (B Q)) := by
    have he := retainedTaylorJetReadout_taylorTrimLinearOrdered c0 hc hL hN h2grid k
      taylorTrimLegLexRank Q
    have hz : T false Q = 0 := by
      simp only [T,Q,map_smul,taylorTrimLinearOrdered_taylorJetQuartic_eq_zero,smul_zero]
    change R (B (T true Q + T false Q)) = R (B Q) at he
    rw [hz,add_zero] at he
    simp only [R,A,projectPureLocalModes_taylorGridAverage]
    exact congrArg (taylorGridAverage c0 L N) he
  have hQ : A (B Q) = (t : ℂ) • localQuartic c0 L := by
    have hi : taylorJetGridAverage N Q = Q :=
      taylorJetGridAverage_eq_of_invariant hN _ (fun a => by
        simp only [Q,map_smul,taylorJetTranslate_taylorJetQuartic])
    rw [show A (B Q) = B (taylorJetGridAverage N Q) from
      (taylorJetReadout_gridAverage c0 L hN Q).symm,hi]
    rw [show B Q = f • B (taylorJetQuartic N) from map_smul B f (taylorJetQuartic N),
      localQuartic_eq_taylorJetQuartic c0 L hL.ne' N hN hgrid,smul_smul]
  have hmin := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL (k+1) hcorner
  have hread := congrArg (fun V => finiteLocalValues c0 L V) htr
  rw [show R = projectPureLocalModes (lowShellModes c0 L (k+1)) from rfl,
    finiteLocalValues_projectPureLocalModes c0 _ _ hmin,
    finiteLocalValues_projectPureLocalModes c0 _ _ hmin,hQ] at hread
  have hr : finiteLocalValues c0 L ((t : ℂ) • localQuartic c0 L) = ⟨0,0,(t : ℂ)⟩ := by
    have h := finiteLocalValues_local c0 hL 0 0 t (hmin (0,0) (by simp)).choose
      (hmin (-1,0) (by simp)).choose (hmin (0,-1) (by simp)).choose (hmin (-1,-1) (by simp)).choose
    simpa [localQuadratic] using h
  unfold taylorCorrectionFreeAnchoredOrder
  dsimp only
  rw [siteLogTotalOrder_one,P.orderedTaylorHistoryOrder_zero_endpoint c0 hc hL hN,
    map_zero,zero_add,ite_eq_left rfl]
  change orderedLocalComponentLinear c0 L N k i (siteLogCoefficient C Q 1) = _
  rw [hlog]
  change finiteComponentLinear c0 L i (A (B (T true Q))) = _
  rw [finiteComponentLinear_apply,hread,hr]

/-- Fixed-order convergence and a geometric bound on each test give
the complete correction-free local readout limits. -/
theorem taylorCorrectionFreeAnchoredReadouts_converge_of_orderLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      (∀ᶠ L : ℝ in atTop, P.TaylorCorrectionFreeMixedOrderMassFinite c0 t L (limitGridSize c0 L) k) →
      (∀ i,
        let T n L := P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i n
        (∃ K ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ n, ‖T n L‖ ≤ K*ρ^n) ∧
        ∀ n, ∃ v, Tendsto (T (n+1)) atTop (𝓝 v)) →
      ∃ r : LocalValues,
        let G L := P.taylorCorrectionFreeAnchoredShellReadout c0 t L (limitGridSize c0 L) k
        (∀ w, Tendsto (fun L => (G L).nu w) atTop (𝓝 (r.nu w))) ∧
        (∀ w, Tendsto (fun L => (G L).grad w) atTop (𝓝 (r.grad w))) ∧
        Tendsto (fun L => (G L).quartic) atTop (𝓝 r.quartic) := by
  obtain ⟨a,ha,hrep⟩ := P.taylorCorrectionFreeAnchoredReadout_eq_tsum_of_orderMass c0 hc
  refine ⟨a,ha,?_⟩
  intro t ht k hz hmass horders
  let G L := P.taylorCorrectionFreeAnchoredShellReadout c0 t L (limitGridSize c0 L) k
  have hcomp (i : LocalValuesComponent) : ∃ v, Tendsto (fun L => i.get (G L)) atTop (𝓝 v) := by
    obtain ⟨⟨K,ρ,hρ,hρ1,hbound⟩,hlim⟩ := horders i
    refine tendsto_of_tsum_termwise hρ hρ1 ?_ hbound (fun n => ?_)
    · filter_upwards [hmass,eventually_limitGridSize_admissible hc k] with L hmassL hg
      exact hrep t ht k hg.2.1 hg.2.2.1 hg.2.2.2.1 hz hmassL i
    · cases n with
      | zero =>
        refine ⟨i.get ⟨0,0,(t : ℂ)⟩,tendsto_const_nhds.congr' ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          eventually_ge_atTop ((2*Real.pi/c0)*(2 : ℝ)^(k+1))] with L hL hcorner
        exact (P.taylorCorrectionFreeAnchoredOrder_zero c0 t hc hL (limitGridSize_pos c0 L)
          k hcorner (limitGridSize_modes c0 L) i).symm
      | succ n => exact hlim n
  choose v hv using hcomp
  refine ⟨⟨fun w => v (.value w),fun w => (v (.firstSlope w),v (.secondSlope w)),v .quartic⟩,
    fun w => hv (.value w),fun w => ?_,hv .quartic⟩
  exact (hv (.firstSlope w)).prodMk_nhds (hv (.secondSlope w))

/-- Internal assembly from the positive-scale mixed-order
mass, geometric majorant and fixed-order limits of the four tests. -/
theorem pureLocalConstruction_of_positiveScale_orderLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (horder : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ, 0 < k →
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      (∀ᶠ L : ℝ in atTop, P.TaylorCorrectionFreeMixedOrderMassFinite c0 t L (limitGridSize c0 L) k) ∧
      ∀ i,
        let T n L := P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i n
        (∃ K ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ n, ‖T n L‖ ≤ K*ρ^n) ∧
        ∀ n, ∃ v, Tendsto (T (n+1)) atTop (𝓝 v)) :
    P.PureLocalConstruction c0 := by
  obtain ⟨a,ha,hlimit⟩ := P.taylorCorrectionFreeAnchoredReadouts_converge_of_orderLimits c0 hc
  refine P.pureLocalConstruction_of_positiveScale_correctionFreeLimits c0 hc (lt_min ha₀ ha) ?_
  intro t ht k hk hprior
  obtain ⟨hmass,horders⟩ := horder t (ht.trans_le (min_le_left _ _)) k hk hprior
  exact hlimit t (ht.le.trans (min_le_right _ _)) k (fun j hj => (hprior j hj).2) hmass horders

end TiltedIsing.Impl.Reference.GMT20Parameters
