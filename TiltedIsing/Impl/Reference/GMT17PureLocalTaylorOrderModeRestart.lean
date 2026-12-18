-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderModeTransport
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorChiralSymmetry
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPhysicalTail
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedJets
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedCarry
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInitial
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionFreeLimits
import all TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorAverage
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import Mathlib.Tactic

/-! # Exact mode subtraction at fixed order

At each endpoint degree the chiral-invariant ordered trim can be
replaced on the retained modes by subtraction of the vacuum and the
canonical local polynomial. This is the finite-mode recursion used
before the thermodynamic limit.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem orderedTaylorShellOrder_chiral
    (P : GMT20Parameters) (c0 : ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (z : ℕ → ℂ) (f : ℂ) (u : ℤˣ → ℂˣ) (k n : ℕ) :
    let W q := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
      if q = 0 then f • taylorJetQuartic N else 0
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    siteScaleBy (taylorJetChiralWeight u) (siteLogTotalOrder C W (n+1)) =
      siteLogTotalOrder C W (n+1) := by
  let scale := siteScaleBy (taylorJetChiralWeight (N := N) u)
  have hlog (k : ℕ) (W : ℕ → Algebra (taylorJetDim N)) (hW : ∀ q, scale (W q) = W q) (m : ℕ) :
      let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k (z k))
      scale (siteLogTotalOrder C W m) = siteLogTotalOrder C W m := by
    intro C
    have hcov : (Matrix.of fun i j => taylorJetChiralWeight u (siteBlackIndex i) * C i j *
        taylorJetChiralWeight u (siteWhiteIndex j)) = C := by
      ext i j
      obtain ⟨a, rfl⟩ := (taylorJetEquiv N).surjective i
      obtain ⟨b, rfl⟩ := (taylorJetEquiv N).surjective j
      simp only [Matrix.of_apply,taylorJetChiralWeight_black,taylorJetChiralWeight_white,
        Equiv.symm_apply_apply,C,P.taylorJetCov_eq_position c0 hL hN]
      split_ifs with hab
      · rw [hab,mul_right_comm,mul_inv_cancel₀ (Units.ne_zero (u b.1.2)),one_mul]
      · simp
    rw [siteLogTotalOrder,map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hh := siteMixedLogCoefficient_siteScaleBy C (taylorJetChiralWeight u)
      (fun i => W (a.2 i))
    rw [hcov] at hh
    simpa only [← show scale = siteScaleBy (taylorJetChiralWeight (N := N) u) from rfl,hW] using hh.symm
  induction k generalizing n with
  | zero =>
    intro W _
    exact hlog 0 W (fun q => by
      by_cases h : q = 0 <;> simp [scale,W,orderedTaylorHistoryOrder,h,
        siteScaleBy_taylorJetChiralWeight_taylorJetQuartic]) (n+1)
  | succ k ih =>
    intro W _
    have hH q : scale (P.orderedTaylorHistoryOrder c0 L N z f (k+1) q) =
        P.orderedTaylorHistoryOrder c0 L N z f (k+1) q := by
      apply taylorJetGridAverage_chiral_of_invariant
      exact taylorTrimLinearOrdered_remainder_chiral_of_invariant taylorTrimLegLexRank
        u c0 L k _ (ih q)
    have hcomm (X : Algebra (taylorJetDim N)) :
        scale (siteRescaleEven (1+z (k+1))⁻¹ X) = siteRescaleEven (1+z (k+1))⁻¹ (scale X) := by
      unfold scale siteScaleBy
      rw [siteRescaleEven_map]
    refine hlog (k+1) W (fun q => ?_) (n+1)
    have hq : scale (taylorJetQuartic N) = taylorJetQuartic N :=
      siteScaleBy_taylorJetChiralWeight_taylorJetQuartic u
    by_cases h : q = 0 <;> simp [W,h,hcomm,hH,hq]

/-- At fixed order the retained Fourier image of the next signed prefix
is exactly the Fourier shell order with its vacuum and anchored local
polynomial subtracted. -/
theorem orderedTaylorHistoryOrder_succ_retained_mode_eq
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (z : ℕ → ℂ) (f : ℂ) (k n : ℕ)
    (hcorner : (2*Real.pi/c0)*(2 : ℝ)^(k+1) ≤ L)
    (hgrid : ∀ a ∈ irModes c0 L, 4*|a.1| < N ∧ 4*|a.2| < N) :
    let W q := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
      if q = 0 then f • taylorJetQuartic N else 0
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    let Z := siteLogTotalOrder C W (n+1)
    let A := (taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap
    let a := (monomialBasis (taylorJetDim N)).coord ∅ Z
    let r := finiteLocalValues c0 L (A (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true Z))
    let p := projectPureLocalModes (lowShellModes c0 L (k+1))
    p (taylorJetReadout c0 L N (P.orderedTaylorHistoryOrder c0 L N z f (k+1) n)) =
      p (A Z - algebraMap ℂ (Alg (irDim c0 L)) a - localValuesPolynomial c0 L r) := by
  intro W C Z A a r p
  let T := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank
  let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) a
  have hU (u : ℤˣ → ℂˣ) : siteScaleBy (taylorJetChiralWeight u) U = U := by
    simp only [U,map_sub,AlgHom.commutes,show siteScaleBy (taylorJetChiralWeight u) Z = Z from
      orderedTaylorShellOrder_chiral P c0 hL.ne' hN z f u k n]
  have hsc : (monomialBasis (taylorJetDim N)).coord ∅ U = 0 := by
    rw [← algebraMapInv_eq_coord_empty]
    change ExteriorAlgebra.algebraMapInv (Z - algebraMap ℂ (Algebra (taylorJetDim N)) a) = 0
    rw [map_sub, ExteriorAlgebra.algebraMap_leftInverse _ a, algebraMapInv_eq_coord_empty]
    exact sub_self _
  have hm := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL (k+1) hcorner
  have hr : finiteLocalValues c0 L (A (T true U)) = r :=
    finiteLocalValues_averagedOrderedLocal_sub_scalar c0 L hN k Z a
  have hlocal : A (T true U) = localValuesPolynomial c0 L r := by
    rw [← hr]
    exact taylorJetReadout_averagedOrderedLocal_eq_localValuesPolynomial c0 hL hN k taylorTrimLegLexRank
      hgrid (hm (0,0) (by simp)).choose (hm (-1,0) (by simp)).choose (hm (0,-1) (by simp)).choose
      (hm (-1,-1) (by simp)).choose U hU hsc
  have hgrid' q (hq : q ∈ irModes c0 L) : 2*|q.1| < N ∧ 2*|q.2| < N := by
    obtain ⟨h₁,h₂⟩ := hgrid q hq
    exact ⟨by linarith [abs_nonneg q.1],by linarith [abs_nonneg q.2]⟩
  have he := congrArg (taylorGridAverage c0 L N)
    (retainedTaylorJetReadout_taylorTrimLinearOrdered c0 hc hL hN hgrid' k taylorTrimLegLexRank U)
  have hsplit : p (A (T true U)) + p (A (T false U)) = p (A U) := by
    simpa only [retainedTaylorJetReadout,AlgHom.comp_apply,← projectPureLocalModes_taylorGridAverage,
      A,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_add,p,T] using he
  have htrim : T false U = T false Z := by
    simp only [T,U,map_sub,Algebra.algebraMap_eq_smul_one,map_smul,
      taylorTrimLinearOrdered_one,smul_zero,sub_zero]
  have hunit : A 1 = 1 := by
    have hg := taylorJetGridAverage_eq_of_invariant hN (1 : Algebra (taylorJetDim N)) (fun _ => map_one _)
    have h := taylorJetReadout_gridAverage c0 L hN (1 : Algebra (taylorJetDim N))
    rw [hg,map_one] at h
    simpa only [A,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_one] using h.symm
  have hA : A U = A Z - algebraMap ℂ (Alg (irDim c0 L)) a := by
    simp only [U,map_sub,Algebra.algebraMap_eq_smul_one,map_smul,hunit]
  have hout : taylorJetReadout c0 L N (P.orderedTaylorHistoryOrder c0 L N z f (k+1) n) =
      A (T false Z) :=
    taylorJetReadout_gridAverage c0 L hN (T false Z)
  rw [hlocal,htrim,hA] at hsplit
  rw [hout,map_sub]
  exact eq_sub_of_add_eq ((add_comm _ _).trans hsplit)

private theorem scalarPart_taylorGridAverage (c0 L : ℝ) {N : ℕ} (hN : 0 < N)
    (X : Alg (irDim c0 L)) : scalarPart (taylorGridAverage c0 L N X) = scalarPart X := by
  have htranslate (j : Fin N × Fin N) :
      scalarPart (taylorModeTranslate c0 L N j X) = scalarPart X := by
    unfold taylorModeTranslate
    simp only [scalarPart_apply]
    exact augmentation_exteriorMap _ _
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [taylorGridAverage,LinearMap.smul_apply,LinearMap.sum_apply,AlgHom.toLinearMap_apply,
    map_smul,map_sum,htranslate,Finset.sum_const,Fintype.card_prod,Fintype.card_fin,
    Finset.card_univ,nsmul_eq_mul,smul_eq_mul,← pow_two,Nat.cast_pow,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hNc),one_mul]

/-- The next retained remainder can use a shell order computed entirely
in the mode algebra. The two subtracted coefficients are the vacuum
coefficient and the canonical local jets of the ordered shell. -/
theorem orderedTaylorHistoryOrder_succ_retained_mode_eq_of_modeInput
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (z : ℕ → ℂ) (f : ℂ) (k n : ℕ)
    (hcorner : (2*Real.pi/c0)*(2 : ℝ)^(k+1) ≤ L)
    (hgrid : ∀ a ∈ irModes c0 L, 4*|a.1| < N ∧ 4*|a.2| < N)
    (V : ℕ → Algebra (irDim c0 L)) :
    let S := lowShellModes c0 L k
    let g := P.shellCovariance c0 L k (z k)
    let W q := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
      if q = 0 then f • taylorJetQuartic N else 0
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) g
    let F := ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true))
    (∀ q, restrictSiteModes S (F (W q)) = restrictSiteModes S (V q)) →
    let Z := siteLogTotalOrder C W (n+1)
    let A := (taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap
    let r := finiteLocalValues c0 L (A (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true Z))
    let Mode := taylorGridAverage c0 L N
      (embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) V (n+1)))
    let p := projectPureLocalModes (lowShellModes c0 L (k+1))
    p (taylorJetReadout c0 L N (P.orderedTaylorHistoryOrder c0 L N z f (k+1) n)) =
      p (Mode - algebraMap ℂ (Alg (irDim c0 L)) (scalarPart Mode) - localValuesPolynomial c0 L r) := by
  intro S g W C F hV Z A r Mode p
  let a := (monomialBasis (taylorJetDim N)).coord ∅ Z
  have hcov : ∀ j ∉ S, g j = 0 := P.shellCovariance_eq_zero_off_lowShellModes c0 hc L k (z k)
  have he := projectPureLocalModes_taylorSiteLogTotalOrder_eq_of_modeInput c0 L N S g hcov W V (n+1) hV
  have havg := congrArg (taylorGridAverage c0 L N) he
  have hp : projectPureLocalModes S (A Z) = projectPureLocalModes S Mode := by
    simpa only [← projectPureLocalModes_taylorGridAverage,A,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,Z,Mode] using havg
  have hsub : lowShellModes c0 L (k+1) ⊆ S := lowShellModes_succ_subset c0 hc L k
  have hp' : p (A Z) = p Mode := by
    have hp'' := congrArg p hp
    simpa only [p,projectPureLocalModes_projectPureLocalModes_of_subset hsub] using hp''
  have haZ : scalarPart (A Z) = a := by
    simp only [A,LinearMap.comp_apply,AlgHom.toLinearMap_apply,scalarPart_taylorGridAverage c0 L hN,taylorJetReadout,
      AlgHom.comp_apply,scalarPart_phiEmbed]
    rw [algebraMapInv_map,algebraMapInv_eq_coord_empty]
  have ha : a = scalarPart Mode := by
    have h := congrArg scalarPart hp'
    rw [show p = projectPureLocalModes (lowShellModes c0 L (k+1)) from rfl,
      scalarPart_projectPureLocalModes,scalarPart_projectPureLocalModes,haZ] at h
    exact h
  change p (taylorJetReadout c0 L N (P.orderedTaylorHistoryOrder c0 L N z f (k+1) n)) = _
  rw [P.orderedTaylorHistoryOrder_succ_retained_mode_eq c0 hc hL hN z f k n hcorner hgrid]
  change p (A Z - algebraMap ℂ (Alg (irDim c0 L)) a - localValuesPolynomial c0 L r) = _
  simp only [map_sub,hp',ha]

/-- Finite-mode recursion with prescribed local subtraction coefficients.
At each order it uses the diagonal covariance, field normalization, the
local quartic insertion and the retained-mode projection. -/
@[expose] noncomputable def taylorModeHistoryOrder
    (P : GMT20Parameters) (c0 t L : ℝ) (N : ℕ) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) :
    ℕ → ℕ → Alg (irDim c0 L)
  | 0 => fun _ => 0
  | k+1 => fun n =>
    let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
      (rescaleEven (1+z k)⁻¹ (P.taylorModeHistoryOrder c0 t L N z r k q) +
        if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
    let g := P.shellCovariance c0 L k (z k)
    let Mode := taylorGridAverage c0 L N
      (embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) W (n+1)))
    projectPureLocalModes (lowShellModes c0 L (k+1))
      (Mode - algebraMap ℂ (Alg (irDim c0 L)) (scalarPart Mode) - localValuesPolynomial c0 L (r k n))

private theorem restrictSiteModes_taylorModeInput_eq_of_retained
    (c0 t : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ a ∈ irModes c0 L, 4*|a.1| < N ∧ 4*|a.2| < N)
    (S : Finset (Fin (irDim c0 L))) (ζ : ℂ)
    (H : ℕ → Algebra (taylorJetDim N)) (R : ℕ → Alg (irDim c0 L))
    (hR : ∀ q, R q = projectPureLocalModes S (taylorJetReadout c0 L N (H q))) :
    let f := (t : ℂ)*((L : ℂ)/N)^2
    let W q := siteRescaleEven ζ (H q) + if q = 0 then f • taylorJetQuartic N else 0
    let V q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
      (rescaleEven ζ (R q) + if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
    let F := ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true))
    ∀ q, restrictSiteModes S (F (W q)) = restrictSiteModes S (V q) := by
  intro f W V F q
  have hQ : taylorJetReadout c0 L N (f • taylorJetQuartic N) = (t : ℂ) • localQuartic c0 L := by
    rw [map_smul,localQuartic_eq_taylorJetQuartic c0 L hL.ne' N hN hgrid,smul_smul]
  apply embedSplitModes_injective (irDim c0 L)
  change embedSplitModes (irDim c0 L) (restrictSiteModes S
    (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)) (W q))) = _
  rw [← projectPureLocalModes_extSiteMap]
  change projectPureLocalModes S (taylorJetReadout c0 L N (W q)) =
    projectPureLocalModes S (rescaleEven ζ (R q) + if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
  have hId : projectPureLocalModes S (R q) = R q := by
    rw [hR q]
    exact projectPureLocalModes_projectPureLocalModes_of_subset (by exact Set.Subset.rfl) _
  have hi : projectPureLocalModes S (taylorJetReadout c0 L N (H q)) = projectPureLocalModes S (R q) :=
    (hR q).symm.trans hId.symm
  simp only [W,map_add,taylorJetReadout_siteRescaleEven,projectPureLocalModes_rescaleEven,hi]
  by_cases hq : q = 0 <;> simp only [hq,ite_true,ite_false,hQ,map_zero]

/-- Substituting the anchored coefficients of the actual ordered history
in the finite-mode recursion gives every retained signed order. -/
theorem taylorModeHistoryOrder_eq_retained_of_anchoredCoefficients
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (J : ℕ)
    (hsize : (2*Real.pi/c0)*(2 : ℝ)^J ≤ L)
    (hgrid : ∀ a ∈ irModes c0 L, 4*|a.1| < N ∧ 4*|a.2| < N) :
    let f := (t : ℂ)*((L : ℂ)/N)^2
    let W k q := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
      if q = 0 then f • taylorJetQuartic N else 0
    let C k := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    let A := (taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap
    (∀ k < J, ∀ n, r k n = finiteLocalValues c0 L
      (A (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true (siteLogTotalOrder (C k) (W k) (n+1))))) →
    ∀ k ≤ J, ∀ n, P.taylorModeHistoryOrder c0 t L N z r k n =
      projectPureLocalModes (lowShellModes c0 L k)
        (taylorJetReadout c0 L N (P.orderedTaylorHistoryOrder c0 L N z f k n)) := by
  intro f W C A hr k hk
  induction k with
  | zero => simp [taylorModeHistoryOrder,orderedTaylorHistoryOrder]
  | succ k ih =>
    intro n
    let S := lowShellModes c0 L k
    let T := lowShellModes c0 L (k+1)
    let ζ := (1+z k)⁻¹
    let g := P.shellCovariance c0 L k (z k)
    let R q := P.taylorModeHistoryOrder c0 t L N z r k q
    let V q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
      (rescaleEven ζ (R q) + if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
    have hrep := restrictSiteModes_taylorModeInput_eq_of_retained c0 t hL hN hgrid S ζ
      (P.orderedTaylorHistoryOrder c0 L N z f k) R (ih (Nat.le_of_succ_le hk))
    have hcorner : (2*Real.pi/c0)*(2 : ℝ)^(k+1) ≤ L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk)
        (div_pos (by positivity) hc).le).trans hsize
    have he := P.orderedTaylorHistoryOrder_succ_retained_mode_eq_of_modeInput c0 hc hL hN z f k n
      hcorner hgrid V hrep
    let Mode := taylorGridAverage c0 L N
      (embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) V (n+1)))
    change projectPureLocalModes T (Mode - algebraMap ℂ (Alg (irDim c0 L)) (scalarPart Mode) -
      localValuesPolynomial c0 L (r k n)) =
      projectPureLocalModes T (taylorJetReadout c0 L N (P.orderedTaylorHistoryOrder c0 L N z f (k+1) n))
    rw [hr k (Nat.lt_of_succ_le hk) n]
    exact he.symm

/-- The coefficient tested before the Taylor split is the finite-mode
shell readout with the actual anchored coefficients prescribed at the
earlier restarts. The sampler enters the incoming mode kernels only
through those local subtraction coefficients. -/
theorem taylorCorrectionFreeShellOrder_eq_modeHistoryOrder
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L)
    (hgrid : ∀ a ∈ irModes c0 L, 4*|a.1| < N ∧ 4*|a.2| < N)
    (i : LocalValuesComponent) (n : ℕ) :
    let z := P.pureLocalScalarRatio c0 t
    let f := (t : ℂ)*((L : ℂ)/N)^2
    let W j q := siteRescaleEven (1+z j)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f j q) +
      if q = 0 then f • taylorJetQuartic N else 0
    let C j := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L j (z j))
    let r j m := finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
      (taylorTrimLinearOrdered c0 L j taylorTrimLegLexRank true (siteLogTotalOrder (C j) (W j) (m+1)))))
    let V q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
      (rescaleEven (1+z k)⁻¹ (P.taylorModeHistoryOrder c0 t L N z r k q) +
        if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
    P.taylorCorrectionFreeShellOrder c0 t L N k i n = i.get (finiteLocalValues c0 L
      (taylorGridAverage c0 L N (embedSplitModes (irDim c0 L)
        (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) V (n+1))))) := by
  intro z f W C r V
  have hR := P.taylorModeHistoryOrder_eq_retained_of_anchoredCoefficients c0 t hc hL hN
    z r k hsize hgrid (fun _ _ _ => rfl) k le_rfl
  exact P.taylorCorrectionFreeShellOrder_eq_of_modeInput c0 t L hc hL N k hsize i n V
    (restrictSiteModes_taylorModeInput_eq_of_retained c0 t hL hN hgrid (lowShellModes c0 L k)
      (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k)
      (P.taylorModeHistoryOrder c0 t L N z r k) hR)

end TiltedIsing.Impl.Reference.GMT20Parameters
