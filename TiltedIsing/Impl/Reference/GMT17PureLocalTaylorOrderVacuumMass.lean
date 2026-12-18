-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAbsoluteOrders
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPhysicalTail
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPhysicalTail
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import all TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetLog
import Mathlib.Tactic

/-! # Absolute mixed orders including the vacuum coordinate -/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The all-coordinate positive order majorant pins the first input vertex.
Since the input is scalar-free, this covers the vacuum output as well. -/
theorem tsum_coord_siteMixedLogCoefficient_le_of_supportMass {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → CorrectGramSpace)
    (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (Y : ℕ → Algebra d) (M : Algebra d) (hM0 : (monomialBasis d).repr M ∅ = 0)
    (hMe : ∀ S, (monomialBasis d).repr M S ≠ 0 → Even S.card)
    (hM : ∀ S, (∑' n, ENNReal.ofReal ‖(monomialBasis d).repr (Y n) S‖) ≤
      ENNReal.ofReal ‖(monomialBasis d).repr M S‖)
    {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2*d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr M S.1‖ * (1 + max 1 γ)^S.1.card) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (r : ℕ) (V : Finset (Fin (2*d))) :
    (∑' n : Fin (r+1) → ℕ, ENNReal.ofReal ‖(monomialBasis d).coord V
      (siteMixedLogCoefficient C (fun i => Y (n i)))‖) ≤
        (2*d : ℕ) * (δ * (4 * (G*δ / ENNReal.ofReal a))^r) := by
  classical
  let w := (monomialBasis d).repr M
  let b (S : Finset (Fin (2*d))) := ENNReal.ofReal (‖w S‖ * (1 + max 1 γ)^S.card)
  let K := fun g g' => 2 * genKernel C g g'
  let T (τ : Fin (r+1) → Finset (Fin (2*d))) :=
    ∑ t : {t : Finset (ForestPair (Fin (r+1))) // t ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge K (τ (firstTreeLabelledParent t j)) (τ j.succ)
  let F := ((r+1).factorial : ℝ≥0∞)⁻¹
  let W (τ : Fin (r+1) → Finset (Fin (2*d))) :=
    ENNReal.ofReal ‖(monomialBasis d).coord V (gaussianCovarianceJointCumulant C
      (fun i => diagSub d (monomialBasis d (τ i))))‖
  have hc (τ : Fin (r+1) → Finset (Fin (2*d))) :
      ENNReal.ofReal ‖(monomialBasis d).coord V (siteMixedLogCoefficient C
        (fun i => monomialBasis d (τ i)))‖ = F * W τ := by
    simp only [siteMixedLogCoefficient, map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hstep (τ : Fin (r+1) → Finset (Fin (2*d))) :
      (∏ i, ENNReal.ofReal ‖w (τ i)‖) * W τ ≤ (∏ i, b (τ i)) * T τ := by
    by_cases hz : ∃ i, w (τ i) = 0
    · obtain ⟨i,hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (show ENNReal.ofReal ‖w (τ i)‖ = 0 by simp [hi]), zero_mul]
      exact bot_le
    push Not at hz
    have ht := sum_coord_cumulant_tuple_le C u v hgram hu hv τ (fun i => hMe _ (hz i))
    have hx : W τ ≤ ENNReal.ofReal ((1 + max 1 γ) ^ (∑ i, (τ i).card)) * T τ :=
      (Finset.single_le_sum (f := fun S : Finset (Fin (2*d)) =>
        ENNReal.ofReal ‖(monomialBasis d).coord S (gaussianCovarianceJointCumulant C
          (fun i => diagSub d (monomialBasis d (τ i))))‖)
        (fun _ _ => bot_le) (Finset.mem_univ V)).trans ht
    refine (mul_le_mul' le_rfl hx).trans_eq ?_
    have hpow : (∏ i, ENNReal.ofReal ((1 + max 1 γ) ^ (τ i).card)) =
        ENNReal.ofReal ((1 + max 1 γ) ^ (∑ i, (τ i).card)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_pow_eq_pow_sum]
    simp only [b, ENNReal.ofReal_mul (norm_nonneg _), Finset.prod_mul_distrib, hpow, mul_assoc]
  have hroot : (∑ τ : Fin (r+1) → Finset (Fin (2*d)), (∏ i, b (τ i)) * T τ) ≤
      (2*d : ℕ) * ((r.factorial : ℝ≥0∞) * (δ * (4 * (G*δ / ENNReal.ofReal a))^r)) := by
    calc
      _ ≤ ∑ g : Fin (2*d), ∑ τ : Fin (r+1) → Finset (Fin (2*d)),
          (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * T τ := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ 0 = ∅
        · rw [Finset.prod_eq_zero (Finset.mem_univ 0) (show b (τ 0) = 0 by simp [b,w,h,hM0]), zero_mul]
          exact bot_le
        · obtain ⟨g,hg⟩ := Finset.nonempty_iff_ne_empty.mpr h
          exact (le_of_eq (by rw [ite_eq_left hg])).trans
            (Finset.single_le_sum (f := fun g' => (if g' ∈ τ 0 then ∏ i, b (τ i) else 0) * T τ)
              (fun _ _ => bot_le) (Finset.mem_univ g))
      _ ≤ ∑ _g : Fin (2*d), (r.factorial : ℝ≥0∞) * (δ * (4 * (G*δ / ENNReal.ofReal a))^r) :=
        Finset.sum_le_sum fun g _ => rootSum_le K b ha hrow hδ g
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (tsum_norm_siteMixedLogCoefficient_le_supportMass C (fun _ => Y) ((monomialBasis d).coord V)).trans ?_
  simp only [hc]
  calc
    _ ≤ F * ∑ τ : Fin (r+1) → Finset (Fin (2*d)), (∏ i, b (τ i)) * T τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl ((mul_le_mul' (Finset.prod_le_prod fun i _ => hM (τ i)) le_rfl).trans (hstep τ))
    _ ≤ F * ((2*d : ℕ) * ((r.factorial : ℝ≥0∞) * (δ * (4 * (G*δ / ENNReal.ofReal a))^r))) :=
      mul_le_mul' le_rfl hroot
    _ ≤ _ := by
      rw [mul_left_comm F, ← mul_assoc F]
      apply mul_le_mul' le_rfl
      have hf : (r.factorial : ℝ≥0∞) ≤ ((r+1).factorial : ℝ≥0∞) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ r)
      refine mul_le_of_le_one_left' ((mul_le_mul' le_rfl hf).trans_eq ?_)
      exact ENNReal.inv_mul_cancel (by simp [F,Nat.factorial_ne_zero]) (by simp)

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The order-resolved logarithm is absolutely summable over arities
and input orders at every coordinate, including the scalar. -/
theorem summable_taylorJet_mixedLog_of_supportMass (P : GMT20Parameters) (c0 : ℝ)
    (hc : 0 < c0) :
    ∃ ρmin ε : ℝ, 1 ≤ ρmin ∧ 0 < ε ∧ ∀ ρ ≥ ρmin, ∀ κ ≥ 0,
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ k : ℕ, ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi/c0) → ∀ (Y : ℕ → Algebra (taylorJetDim N)) (M : Algebra (taylorJetDim N)),
      (monomialBasis (taylorJetDim N)).repr M ∅ = 0 →
      (∀ S, (monomialBasis (taylorJetDim N)).repr M S ≠ 0 → Even S.card) →
      (∀ S, (∑' n, ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (Y n) S‖) ≤
        ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr M S‖) →
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ M g ≤ ENNReal.ofReal (ε*(L/N)^2)) →
      let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z)
      ∀ S, Summable fun r : ℕ => ∑' n : Fin (r+1) → ℕ,
        ‖(monomialBasis (taylorJetDim N)).coord S (siteMixedLogCoefficient C (fun i => Y (n i)))‖ := by
  obtain ⟨κ₀,D,hκ₀,hD,hrow⟩ := P.normalizedTaylorJetCov_steiner_row_le c0 hc
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ε := 1 / (8*D)
  refine ⟨(1 + max 1 γ)*Real.exp 1,ε,valence_min_one_le γ,by dsimp [ε]; positivity,?_⟩
  intro ρ hρ κ hκ z hz k L hL N hN hm Y M hM0 hMe hM hbudget C S
  let B := monomialBasis (taylorJetDim N)
  let f := taylorJetGeneratorScale N k
  let E := P.normalizedTaylorJetCov c0 L N k z
  let V := siteScaleBy f M
  let G := D * ((2 : ℝ)^k)^2 * (N / L)^2
  let δ := ε * ((L / N) / 2^k)^2
  let pos := taylorJetPosition L N k
  have hline (g : Fin (2*taylorJetDim N)) : (∑' g', 2 * genKernel E g g') ≤ ENNReal.ofReal G := by
    refine (ENNReal.tsum_le_tsum fun g' => ?_).trans (hrow z hz k hL hN hm g)
    conv_lhs => rw [← mul_one (2 * genKernel E g g')]
    gcongr
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerEdgeWeight
    change (1 : ℝ) ≤ (1 + dist (pos g) (pos g'))^2 *
      Real.exp (2*κ₀*Real.sqrt (dist (pos g) (pos g')))
    have h₁ : (1 : ℝ) ≤ (1 + dist (pos g) (pos g'))^2 := by
      nlinarith [dist_nonneg (x := pos g) (y := pos g')]
    have h₂ : (1 : ℝ) ≤ Real.exp (2 * κ₀ * Real.sqrt (dist (pos g) (pos g'))) :=
      Real.one_le_exp (by positivity)
    simpa only [one_mul] using mul_le_mul h₁ h₂ zero_le_one (by positivity)
  have hV0 : B.repr V ∅ = 0 := by
    rw [← Module.Basis.coord_apply, coord_siteScaleBy]
    simp [hM0,B]
  have hVe S (hS : B.repr V S ≠ 0) : Even S.card := by
    apply hMe S
    intro he
    apply hS
    rw [← Module.Basis.coord_apply, coord_siteScaleBy, Module.Basis.coord_apply, he, mul_zero]
  have hVM S : (∑' n, ENNReal.ofReal ‖B.repr (siteScaleBy f (Y n)) S‖) ≤
      ENNReal.ofReal ‖B.repr V S‖ := by
    simp only [← Module.Basis.coord_apply,B,V,coord_siteScaleBy,norm_mul,
      ENNReal.ofReal_mul (norm_nonneg _),ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (hM S)
  let q := 4 * (ENNReal.ofReal G * ENNReal.ofReal δ / ENNReal.ofReal 1)
  have hq : q < 1 := by
    have he : G*δ = 1/8 := by
      dsimp [G,δ,ε]
      field_simp [hD.ne', hL.ne', Nat.cast_ne_zero.mpr hN.ne']
    dsimp only [q]
    rw [← ENNReal.ofReal_mul (by dsimp [G]; positivity), he]
    rw [ENNReal.ofReal_one,div_one, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_one]
    norm_num
  have hroot := expWeight_mass_le_of_diameter L N k hκ hρ M ε hbudget
  let e (r : ℕ) (n : Fin (r+1) → ℕ) : ℝ := ‖B.coord S
    (siteMixedLogCoefficient E (fun i => siteScaleBy f (Y (n i))))‖
  let mass (r : ℕ) := ∑' n, ENNReal.ofReal (e r n)
  have he r : mass r ≤ (2*taylorJetDim N : ℕ) * (ENNReal.ofReal δ * q^r) := by
    exact tsum_coord_siteMixedLogCoefficient_le_of_supportMass E
      (P.normalizedTaylorJetGram c0 L N k z false) (P.normalizedTaylorJetGram c0 L N k z true)
      (P.normalizedTaylorJetCov_eq_inner c0 hL.ne' N k z)
      (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz false)
      (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz true)
      (fun n => siteScaleBy f (Y n)) V hV0 hVe hVM zero_lt_one hline
      (by simpa only [ENNReal.ofReal_one] using hroot) r S
  have hfin : (∑' r, mass r) ≠ ⊤ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum he).trans_lt ?_
    simp only [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (tsum_geometric_lt_top.mpr hq))
  have heq r : (mass r).toReal = ∑' n, e r n := by
    dsimp only [mass]
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun n => ENNReal.toReal_ofReal (norm_nonneg _)
  have hs := ENNReal.summable_toReal hfin
  simp only [heq] at hs
  have hC : (Matrix.of fun i j => f (siteBlackIndex i) * E i j * f (siteWhiteIndex j)) = C := by
    ext i j
    simp only [Matrix.of_apply, f, E, C, normalizedTaylorJetCov, taylorJetGeneratorScale,
      genSite_siteBlackIndex, genSite_siteWhiteIndex, Complex.ofReal_inv]
    field_simp [(taylorJetFieldScale_pos k ((taylorJetEquiv N).symm i).2).ne',
      (taylorJetFieldScale_pos k ((taylorJetEquiv N).symm j).2).ne']
  have hp : ‖∏ i ∈ S, f i‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Complex.ofReal_ne_zero.mpr (taylorJetFieldScale_pos k _).ne'
  have he' r (n : Fin (r+1) → ℕ) :
      e r n = ‖∏ i ∈ S, f i‖ * ‖B.coord S (siteMixedLogCoefficient C (fun i => Y (n i)))‖ := by
    simp only [e,B,siteMixedLogCoefficient_siteScaleBy,hC,coord_siteScaleBy,norm_mul]
  simp_rw [he',tsum_mul_left] at hs
  exact (summable_mul_left_iff hp).mp hs

end TiltedIsing.Impl.Reference.GMT20Parameters
