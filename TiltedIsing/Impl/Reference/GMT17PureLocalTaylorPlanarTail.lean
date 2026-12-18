-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarValence
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCommonGridShell
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualDefectRows
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectBudget
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPinnedDefectRooting
import TiltedIsing.Impl.Reference.GMT17PureLocalBBFValence
import Mathlib.Tactic

/-! # Rooted planar logarithm with a common valence weight

Root the positive tree majorant of the signed planar coefficients as in
GMT17 §6.1 (arXiv:1406.7710). The root retains its cell area and every
other cell cancels the inverse cell area in a selected-line row bound.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The pinned activity is homogeneous under scalar multiplication. -/
theorem pinnedWeightedActivity_smul {d : ℕ} (lam : ℝ) (w : Finset (Fin (2*d)) → ℝ≥0∞)
    (c : ℂ) (Y : Algebra d) (g : Fin (2*d)) :
    pinnedWeightedActivity lam w (c • Y) g =
      ENNReal.ofReal ‖c‖ * pinnedWeightedActivity lam w Y g := by
  unfold pinnedWeightedActivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, smul_eq_mul, norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

/-- Each signed planar shell order satisfies a geometric pinned bound with
the same spatial exponent as the input and output valence base (7ρ/8).
The constants are uniform in the shell index and the sample mesh. -/
theorem taylorSupportPlanarOrder_pinned_le (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 2 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ E : ℝ, 0 < E ∧
        ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ (k : ℕ) {z : ℂ}, ‖z‖ ≤ 1/2 →
          (L / (2 : ℝ)^k) / N ≤ H →
          ∀ (Y : Algebra (taylorJetDim N)) {δ : ℝ}, 0 ≤ δ →
          TaylorJetWeightedRootedBound L N k ρ (taylorJetDiameterWeight L N k κ) Y δ →
          ∀ (r : ℕ)
            (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ)
            (g : Fin (2*taylorJetDim N)),
          pinnedWeightedActivity (7*ρ/8) (taylorJetDiameterWeight L N k κ)
            (P.taylorSupportPlanarOrder c0 L N k z r Y anchor) g ≤
              ENNReal.ofReal (δ*((L / (2 : ℝ)^k) / N)^2) * ENNReal.ofReal (E*δ)^r := by
  classical
  obtain ⟨C, b, hC, hb, htuple⟩ := P.taylorPlanarTuple_pinned_le c0 hc
  let γ := (taylorLiftGramBound P c0)^2
  let ρmin := 16 * max 1 γ
  refine ⟨b/2, ρmin, half_pos hb, by dsimp [ρmin]; linarith [le_max_left 1 γ], ?_⟩
  intro κ hκ ρ hρ
  have hβ : 0 < b-κ := by linarith [hκ.2]
  obtain ⟨D,hD,hrow⟩ := taylorDefectLine_gridRow_le hC hβ hH
  obtain ⟨a, ha, hlam, _, hreserve⟩ := dyadicValenceReserve γ ρ hρ
  refine ⟨4*D/a, by positivity, ?_⟩
  intro L hL N hN k z hz hm Y δ hδ hY r anchor g
  let G := Fin (2*taylorJetDim N)
  let ℓ := L / (2 : ℝ)^k
  let A := (ℓ/N)^2
  let X (i : G) := (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite i))).position
  let line (i j : G) := 2 * ENNReal.ofReal (taylorDefectLine C (b-κ) ℓ (X i) (X j))
  let lam := 7*ρ/8
  let w := taylorJetDiameterWeight L N k κ
  let m := monomialBasis (taylorJetDim N)
  let mass (S : Finset G) := ENNReal.ofReal ‖m.repr Y S‖ *
    (ENNReal.ofReal ((lam + max 1 γ)^S.card) * w S)
  let Q (U : Fin (r+1) → Finset G) :=
    ∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
      balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
        (P.taylorTupleLiftIntegrand c0 L N k z U E (anchor U))
  let F (U : Fin (r+1) → Finset G) :=
    if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
      (∏ i, m.repr Y (U i)) • Q U else 0
  let f U := pinnedWeightedActivity lam w (F U) g
  have hform (U : Fin (r+1) → Finset G) :
      firstTreePatternTupleWeight id mass line U =
        (∏ i, mass (U i)) * ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge line (U (firstTreeLabelledParent T j)) (U j.succ) := by
    simp only [firstTreePatternTupleWeight, firstTreePatternUnrootedTerm, id_eq, Finset.mul_sum]
  have hf U : f U ≤ if g ∈ Finset.univ.biUnion U then
      (1 : ℝ≥0∞) * firstTreePatternTupleWeight id mass line U else 0 := by
    dsimp only [f, F]
    by_cases hU : ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X
    · rw [ite_eq_left hU]
      have ht := htuple hL N k hz κ ⟨hκ.1.le, by linarith [hκ.2]⟩ U (anchor U) hlam g
      dsimp only at ht
      rw [pinnedWeightedActivity_smul]
      have he : pinnedWeightedActivity lam w (Q U) g =
          ∑ S : Finset G, if g ∈ S then ENNReal.ofReal (‖m.coord S (Q U)‖ *
            (lam^S.card * Real.exp (κ * Real.sqrt (Metric.diam
              (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))))) else 0 := by
        unfold pinnedWeightedActivity
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : g ∈ S
        · rw [ite_eq_left hS, ite_eq_left hS, show w S = taylorJetDiameterWeight L N k κ S from rfl,
            taylorJetDiameterWeight_eq_liftSite,
            ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hlam) _)),
            mul_assoc]
        · simp [hS]
      rw [he]
      refine (mul_le_mul' le_rfl ht).trans ?_
      by_cases hg : g ∈ Finset.univ.biUnion U
      · simp only [ite_eq_left hg, one_mul, hform]
        rw [norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
        rw [show ENNReal.ofReal ((lam + max 1 γ)^(∑ i, (U i).card) *
            ∏ i, Real.exp (κ * Real.sqrt (Metric.diam
              (↑((U i).image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ))))) =
            ∏ i, ENNReal.ofReal ((lam + max 1 γ)^(U i).card) * w (U i) by
          have hbase : 0 ≤ lam + max 1 γ :=
            add_nonneg (zero_le_one.trans hlam) (zero_le_one.trans (le_max_left 1 γ))
          rw [ENNReal.ofReal_mul (pow_nonneg hbase _), ← Finset.prod_pow_eq_pow_sum,
            ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hbase _),
            ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
          simp only [Finset.prod_mul_distrib, w, taylorJetDiameterWeight_eq_liftSite]
          rfl]
        simp only [mass, Finset.prod_mul_distrib, mul_assoc]
        exact le_rfl
      · simp [hg]
    · rw [ite_eq_right hU]
      simp [pinnedWeightedActivity]
  have hroot : (∑ U : Fin (r+1) → Finset G,
      if g ∈ U 0 then firstTreePatternTupleWeight id mass line U else 0) ≤
      (r.factorial : ℝ≥0∞) * (ENNReal.ofReal (δ*A) *
        (4 * (ENNReal.ofReal (D/A) * ENNReal.ofReal (δ*A) / ENNReal.ofReal a))^r) := by
    have hmass (g' : G) : (∑' S : {S : Finset G // g' ∈ S},
        mass S.1 * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ*A) := by
      refine (ENNReal.tsum_le_tsum
        (g := fun S : {S : Finset G // g' ∈ S} =>
          ENNReal.ofReal (‖m.repr Y S.1‖ * ρ^S.1.card) * w S.1) fun S => ?_).trans ?_
      · rw [ENNReal.ofReal_mul (norm_nonneg _)]
        change (ENNReal.ofReal ‖m.repr Y S.1‖ *
          (ENNReal.ofReal ((lam + max 1 γ)^S.1.card) * w S.1)) *
          rootedTreeExpWeight (ENNReal.ofReal a) S.1 ≤
          (ENNReal.ofReal ‖m.repr Y S.1‖ * ENNReal.ofReal (ρ^S.1.card)) * w S.1
        calc
          _ = (ENNReal.ofReal ‖m.repr Y S.1‖ * w S.1) *
              (ENNReal.ofReal ((lam + max 1 γ)^S.1.card) *
                rootedTreeExpWeight (ENNReal.ofReal a) S.1) := by ac_rfl
          _ ≤ (ENNReal.ofReal ‖m.repr Y S.1‖ * w S.1) * ENNReal.ofReal (ρ^S.1.card) :=
            mul_le_mul' le_rfl (hreserve S.1)
          _ = _ := by ac_rfl
      · have hcell : (L / (N : ℝ)) / 2^k = ℓ / N := by dsimp [ℓ]; rw [div_right_comm]
        simpa only [A, ← hcell] using hY g'
    simpa only [hform, ite_mul, zero_mul] using
      rootSum_le line mass ha (hrow hL hN k hm) hmass g (r := r)
  have hrat : 4 * (ENNReal.ofReal (D/A) * ENNReal.ofReal (δ*A) / ENNReal.ofReal a) =
      ENNReal.ofReal (4*D/a*δ) := by
    have hA : 0 < A := by dsimp [A, ℓ]; positivity
    rw [← ENNReal.ofReal_mul (div_nonneg hD.le hA.le), ← ENNReal.ofReal_div_of_pos ha,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
  change pinnedWeightedActivity lam w (((r+1).factorial : ℂ)⁻¹ • ∑ U, F U) g ≤ _
  rw [pinnedWeightedActivity_smul, norm_inv, Complex.norm_natCast,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), ENNReal.ofReal_natCast, mul_comm,
    ← div_eq_mul_inv]
  refine (ENNReal.div_le_div_right (pinnedWeightedActivity_sum_le _ F (zero_le_one.trans hlam) w g) _).trans ?_
  exact (sum_pinnedTaylorDefects_div_factorial_le_of_envelope line
    (fun i j => by simp only [line, taylorDefectLine_comm C (b-κ) ℓ (X i) (X j)])
    mass (fun _ => 1) g f hf).trans (by
    simp only [one_mul]
    have hfac : (r.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    rw [hrat] at hroot
    refine (ENNReal.div_le_div_right hroot _).trans_eq ?_
    rw [div_eq_mul_inv]
    calc
      _ = (ENNReal.ofReal (δ*A) * ENNReal.ofReal (4*D/a*δ)^r) *
          ((r.factorial : ℝ≥0∞) * (r.factorial : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hfac (ENNReal.natCast_ne_top _), mul_one])

/-- The connected orders with at least two incoming vertices contribute
quadratically to the actual planar restart in the same strong physical
activity norm at the next scale. -/
theorem taylorPlanarRestart_tail_le_of_activity (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 2 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
        ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ (k : ℕ) {z ζ : ℂ}, ‖z‖ ≤ 1/2 →
          ‖ζ-1‖ ≤ 1/96 → (2 : ℝ)^k ≤ L → (L / (2 : ℝ)^k) / N ≤ H →
          ∀ (Y : Algebra (taylorJetDim N)) {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤
            ENNReal.ofReal (δ*(L/N)^2)) →
          let f := taylorJetGeneratorScale N k
          let T := basisTsum (monomialBasis (taylorJetDim N)) (fun r =>
            P.taylorSupportPlanarOrder c0 L N k z (r+1) (siteScaleBy f Y)
              (taylorCommonGridAnchor L N k (r+1)))
          (∀ S, S.Nonempty → Summable fun r => (monomialBasis (taylorJetDim N)).coord S
            (P.taylorSupportPlanarOrder c0 L N k z r (siteScaleBy f Y)
              (taylorCommonGridAnchor L N k r))) ∧
          ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
            (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
              (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
                (siteScaleBy (fun i => (f i)⁻¹) T)))) g ≤
              ENNReal.ofReal (K*δ^2*(L/N)^2) := by
  obtain ⟨κ₁,ρmin,hκ₁,hρmin,horder⟩ := P.taylorSupportPlanarOrder_pinned_le c0 hc hH
  obtain ⟨κ₂,hκ₂,htrim⟩ :=
    taylorJetDiameterPhysicalActivity_trimPlanarDefect_le_of_pinned c0 hc H hH
  refine ⟨min κ₁ κ₂,ρmin,lt_min hκ₁ hκ₂,hρmin,?_⟩
  intro κ hκ ρ hρ
  obtain ⟨E,hE,horder⟩ := horder κ ⟨hκ.1,hκ.2.trans (min_le_left _ _)⟩ ρ hρ
  obtain ⟨B,hB,htrim⟩ := htrim κ ⟨hκ.1,hκ.2.trans (min_le_right _ _)⟩
  refine ⟨1/(2*E), B*(2*E), by positivity, by positivity, ?_⟩
  intro L hL N hN k z ζ hz hζ hsize hm Y δ hδ hδε hY f T
  let ℓ := L / (2 : ℝ)^k
  let A := (ℓ/N)^2
  let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z (r+1) (siteScaleBy f Y)
    (taylorCommonGridAnchor L N k (r+1))
  let s := ENNReal.ofReal (E*δ)
  have hρ₀ : 0 ≤ ρ := (by norm_num : (0 : ℝ) ≤ 2).trans (hρmin.trans hρ)
  have hS : s ≤ ENNReal.ofReal (1/2) := by
    apply ENNReal.ofReal_le_ofReal
    have h := (le_div_iff₀ (by positivity : 0 < 2*E)).mp hδε
    linarith
  have hsum : (∑' r : ℕ, s^r) ≤ 2 := by
    calc
      _ ≤ ∑' r : ℕ, ENNReal.ofReal (1/2)^r :=
        ENNReal.tsum_le_tsum fun r => pow_le_pow_left' hS r
      _ = _ := by
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1/2),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (1 : ℝ) - 1/2)]
        norm_num
  have hmass := (taylorJetWeightedRootedBound_iff_diameterActivity L N k κ ρ Y δ).mpr hY
  let w := taylorJetDiameterWeight L N k κ
  have hweight S : 1 ≤ w S := by
    unfold w taylorJetDiameterWeight
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hκ.1.le (Real.sqrt_nonneg _)))
  let Q₀ := fun r => P.taylorSupportPlanarOrder c0 L N k z r (siteScaleBy f Y)
    (taylorCommonGridAnchor L N k r)
  have hseries i : (∑' r, pinnedWeightedActivity (7*ρ/8) w (Q₀ r) i) ≠ ⊤ := by
    have h : (∑' r, pinnedWeightedActivity (7*ρ/8) w (Q₀ r) i) ≤
        ENNReal.ofReal (δ*A) * 2 := by
      refine (ENNReal.tsum_le_tsum (g := fun r => ENNReal.ofReal (δ*A) * s^r)
        (fun r => horder hL hN k hz hm (siteScaleBy f Y)
          hδ hmass r (taylorCommonGridAnchor L N k r) i)).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl hsum
    exact ne_top_of_le_ne_top (by finiteness) h
  refine ⟨fun S hS => (summable_coord_of_pinnedSeries Q₀ (by linarith only [hρmin.trans hρ])
    w hS (hweight S) hseries).of_norm, fun g => ?_⟩
  have hpin i : pinnedWeightedActivity (7*ρ/8) (taylorJetDiameterWeight L N k κ) T i ≤
      ENNReal.ofReal ((2*E*δ^2)*A) := by
    refine (pinnedWeightedActivity_basisTsum_le Q (by positivity) _ i).trans ?_
    calc
      _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ*A) * s^(r+1) :=
        ENNReal.tsum_le_tsum fun r => horder hL hN k hz hm (siteScaleBy f Y)
          hδ hmass (r+1) (taylorCommonGridAnchor L N k (r+1)) i
      _ = (ENNReal.ofReal (δ*A)*s) * ∑' r : ℕ, s^r := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun r => by rw [pow_succ]; ac_rfl
      _ ≤ (ENNReal.ofReal (δ*A)*s) * 2 := mul_le_mul' le_rfl hsum
      _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hmesh : (L / (2 : ℝ)^(k+1)) / N ≤ H := by
    rw [pow_succ]
    exact (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hL.le (by positivity)
        (le_mul_of_one_le_right (by positivity) (by norm_num))) (Nat.cast_nonneg _)).trans hm
  have hE' : 0 ≤ 2*E*δ^2*ℓ^2 := by positivity
  have hEq : (2*E*δ^2*ℓ^2)/ℓ^2 = 2*E*δ^2 := mul_div_cancel_right₀ _
    (sq_pos_of_pos (by dsimp [ℓ]; positivity)).ne'
  have hp i : pinnedWeightedActivity (7*ρ/8) (taylorJetDiameterWeight L N k κ)
      (siteScaleBy f 0 - T) i ≤ ENNReal.ofReal ((2*E*δ^2*ℓ^2)/ℓ^2 * A) := by
    rw [map_zero, zero_sub, hEq]
    simpa only [pinnedWeightedActivity, map_neg, norm_neg] using hpin i
  have h := htrim k hsize hN hmesh hρ₀ ζ hζ 0 T hE' hp g
  have hpos : B * (2*E*δ^2*ℓ^2) / (L / (2 : ℝ)^k)^2 = B*(2*E)*δ^2 := by
    change B * (2*E*δ^2*ℓ^2) / ℓ^2 = _
    rw [mul_div_assoc, hEq]
    ring
  simpa only [map_zero, zero_sub, map_neg, taylorJetDiameterPhysicalActivity,
    rootedJetActivity, Finsupp.neg_apply, norm_neg, hpos] using h

end TiltedIsing.Impl.Reference.GMT20Parameters
