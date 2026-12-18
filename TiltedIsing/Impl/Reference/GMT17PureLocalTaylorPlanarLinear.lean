-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarTail
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorContractionSupport
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # The linear planar carry and its contracted part

At a singleton input, the empty choice gives the identity term. The
other choices pay for two contracted occurrences in the valence norm.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster MeasureTheory

private theorem balancedChoice_card {n : ℕ} {colour : Fin n → Bool}
    (E : BalancedWickChoice colour) :
    E.val.card = 2 * firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack := by
  classical
  let role := firstTreeChoiceRole colour E.val
  have he : firstTreeRoleCount role .external = (E.valᶜ).card := by
    rw [firstTreeRoleCount, Fintype.card_subtype]
    congr 1
    ext i
    by_cases hi : i ∈ E.val <;> cases hc : colour i <;>
      simp [role, firstTreeChoiceRole, hi, hc]
  have hsum := Fintype.card_congr (firstTreeBalancedRoleEnum role E.property)
  simp only [Fintype.card_fin] at hsum
  have hcompl := Finset.card_compl E.val
  rw [Fintype.card_fin, ← he] at hcompl
  have hle : E.val.card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ E.val
  change _ = 2 * firstTreeRoleCount role .fastBlack
  omega

private theorem planarEmptyChoice_integrand (P : GMT20Parameters) (c0 L : ℝ)
    (N k : ℕ) (z : ℂ) (U : Fin 1 → Finset (Fin (2*taylorJetDim N)))
    (E : BalancedWickChoice (genBlack ∘ tupleGen U)) (anchor : Fin 1 → ℝ × ℝ)
    (T : Finset (ForestPair (Fin 1))) (hT : T ∈ wickSpanningTrees)
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole (genBlack ∘ tupleGen U)
      E.val) .fastBlack) T.toList.length) (a : T → ℝ) :
    let C : Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ := 0
    let F := balancedWickIntegrand C (tupleFamily U) E (genSite ∘ tupleGen U) (genSite ∘ tupleGen U)
    (F T h a = if E.val = ∅ then 1 else 0) ∧
      (E.val = ∅ → P.taylorTupleLiftIntegrand c0 L N k z U E anchor T h a = 1) := by
  classical
  intro C F
  let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
  let q := firstTreeRoleCount role .fastBlack
  have hlen : T.toList.length = 0 := wickSpanningTrees_toList_length T hT
  have hcard := balancedChoice_card E
  change E.val.card = 2*q at hcard
  have hcov {m : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (H : ContractionHistory q m) (hm : m = 0) :
      contractionCovarianceProduct M H = 1 := by subst m; rfl
  constructor
  · by_cases he : E.val = ∅
    · have hq : q = 0 := by rw [he, Finset.card_empty] at hcard; omega
      letI : IsEmpty (Fin (q-T.toList.length)) := by rw [hq, Nat.zero_sub]; infer_instance
      rw [ite_eq_left he]
      unfold F balancedWickIntegrand
      dsimp only
      rw [Matrix.det_isEmpty, hcov _ h hlen, mul_one]
    · have hq : 0 < q := by
        have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        omega
      letI : Nonempty (Fin (q-T.toList.length)) :=
        Fin.pos_iff_nonempty.mp (by rw [hlen, Nat.sub_zero]; exact hq)
      rw [ite_eq_right he]
      unfold F balancedWickIntegrand
      dsimp only
      have hz : wickResidualMatrix T (balancedWickFamily (tupleFamily U) E).blackVertex
          (balancedWickFamily (tupleFamily U) E).whiteVertex
          (C.submatrix ((genSite ∘ tupleGen U) ∘ firstTreeRoleBlackSlot role E.property)
            ((genSite ∘ tupleGen U) ∘ firstTreeRoleWhiteSlot role E.property)) a h = 0 := by
        ext i j
        simp [wickResidualMatrix, C]
      rw [hz, Matrix.det_zero, zero_mul]
  · intro he
    have hq : firstTreeRoleCount (firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val) .fastBlack =
        0 := by change q = 0; rw [he, Finset.card_empty] at hcard; omega
    letI : IsEmpty (Fin (q-T.toList.length)) := by
      change q = 0 at hq
      rw [hq, Nat.zero_sub]
      infer_instance
    simp only [taylorTupleLiftIntegrand, dite_eq_left hT, taylorLiftedWickIntegrand,
      Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, hlen, Nat.sub_zero,
      hq, pow_zero, one_mul, mul_one]

private theorem siteLogCoefficient_one_zeroTaylorCov {N : ℕ} (Y : Algebra (taylorJetDim N)) :
    siteLogCoefficient 0 Y 1 = Y := by
  let d := taylorJetDim N
  let B : Fin d → Fin d → ℂ := fun i j => if i = j then 1 else 0
  have hB : firstStepGaussianLinearGeneratorMap B B = LinearMap.id := by
    simpa only [B, one_smul] using firstStepGaussianLinearGeneratorMap_diag (d := d) 1
  have h := siteLogCoefficient_one_map_eq_of_zero_covariance (0 : Matrix (Fin d) (Fin d) ℂ)
    B B Y (by ext i j; simp)
  rw [hB, ExteriorAlgebra.map_id, AlgHom.id_apply] at h
  exact h

open Classical in
private theorem planarTuple_sub_carry_eq (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ)
    (z : ℂ) (U : Fin 1 → Finset (Fin (2*taylorJetDim N))) (hU : Even (U 0).card)
    (anchor : Fin 1 → ℝ × ℝ) :
    let B := (Finset.univ : Finset (BalancedWickChoice (genBlack ∘ tupleGen U)))
    let Q := fun E => balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
      (P.taylorTupleLiftIntegrand c0 L N k z U E anchor)
    (∑ E ∈ B, Q E) - monomialBasis (taylorJetDim N) (U 0) =
      ∑ E ∈ B.filter (fun E => E.val ≠ ∅), Q E := by
  intro B Q
  let C : Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ := 0
  let G := genSite ∘ tupleGen U
  let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
  let f := fun E : BalancedWickChoice (genBlack ∘ tupleGen U) =>
    balancedWickIntegrand C (tupleFamily U) E G G
  have hv : firstTreeOriginalFastVectors (genBlack ∘ tupleGen U) G G +
      (fun o => (0, e o)) = tupleVec U := by
    funext o
    simp only [Pi.add_apply, firstTreeOriginalFastVectors, tupleVec, Prod.mk_add_mk, add_zero,
      zero_add, G, e, Function.comp_apply, fastVector_eq]
  have hf E T (hT : T ∈ wickSpanningTrees) h : IntegrableOn (f E T h)
      (Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1)) := by
    have hEq (a : T → ℝ) : f E T h a = if E.val = ∅ then 1 else 0 :=
      (P.planarEmptyChoice_integrand c0 L N k z U E anchor T hT h a).1
    rw [funext hEq]
    exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hi := gaussianCovarianceJointCumulant_sub_eq_balancedWickDefect_of_integrable
    C (tupleFamily U) (genBlack ∘ tupleGen U) G G e
    (fun i => by
      simp only [tupleFamily, List.length_ofFn]
      have hi : (i : Fin 1) = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
      simpa only [hi] using hU)
    f (fun E T hT h _ => hf E T hT h)
  rw [hv, tupleFamily_insertion_fun] at hi
  have heq : gaussianCovarianceJointCumulant C
      (fun i => diagSub (taylorJetDim N) (monomialBasis _ (U i))) =
      monomialBasis _ (U 0) := by
    calc
      _ = siteLogCoefficient 0 (monomialBasis _ (U 0)) 1 := by
        simp only [siteLogCoefficient, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
        congr 1
        funext i
        rw [show (i : Fin 1) = 0 from Subsingleton.elim _ _]
      _ = _ := siteLogCoefficient_one_zeroTaylorCov _
  have hz (E : BalancedWickChoice (genBlack ∘ tupleGen U)) :
      balancedWickSum (tupleFamily U) E e (fun T h a => f E T h a - f E T h a) = 0 := by
    simp only [sub_self, balancedWickSum, integral_zero, mul_zero, Finset.sum_const_zero, zero_smul]
  have hi' : monomialBasis (taylorJetDim N) (U 0) -
      (∑ E, balancedWickSum (tupleFamily U) E e (f E)) =
      ∑ E, balancedWickSum (tupleFamily U) E e (fun T h a => f E T h a - f E T h a) := by
    rw [heq] at hi
    exact hi
  simp only [hz, Finset.sum_const_zero, sub_eq_zero] at hi'
  have hJ (E : BalancedWickChoice (genBlack ∘ tupleGen U)) :
      balancedWickSum (tupleFamily U) E e (f E) = if E.val ≠ ∅ then 0 else Q E := by
    by_cases hE : E.val = ∅
    · rw [ite_eq_right (not_not.mpr hE)]
      change balancedWickSum (tupleFamily U) E e (f E) =
        balancedWickSum (tupleFamily U) E e (P.taylorTupleLiftIntegrand c0 L N k z U E anchor)
      unfold balancedWickSum
      dsimp only
      apply congrArg (fun c : ℂ => c • _)
      refine Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun h _ => ?_
      have hi (a : T → ℝ) : f E T h a = P.taylorTupleLiftIntegrand c0 L N k z U E anchor T h a := by
        obtain ⟨hf, hp⟩ := P.planarEmptyChoice_integrand c0 L N k z U E anchor T hT h a
        exact (hf.trans (ite_eq_left hE)).trans (hp hE).symm
      simp_rw [hi]
    · rw [ite_eq_left hE]
      unfold balancedWickSum
      have hs : (∑ T ∈ wickSpanningTrees,
        ∑ h ∈ compatibleContractionHistories T.toList (balancedWickFamily (tupleFamily U) E).blackVertex
          (balancedWickFamily (tupleFamily U) E).whiteVertex,
          ((balancedWickFamily (tupleFamily U) E).wickSign * (contractionHistorySign h : ℂ)) *
            ∫ a in Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1), f E T h a) = 0 := by
        refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun h _ => ?_
        have hi (a : T → ℝ) : f E T h a = 0 :=
          (P.planarEmptyChoice_integrand c0 L N k z U E anchor T hT h a).1.trans (ite_eq_right hE)
        simp_rw [hi]
        simp
      dsimp only
      rw [hs, zero_smul]
  rw [hi', Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  change Q E - balancedWickSum (tupleFamily U) E e (f E) = _
  rw [hJ]
  split_ifs <;> simp

open Classical in
private theorem taylorPlanarOrder_zero_sub_eq_weightedChoices
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) :
    let G := Fin (2*taylorJetDim N)
    let m := monomialBasis (taylorJetDim N)
    let anchor := taylorCommonGridAnchor L N k 0
    let B (U : Fin 1 → Finset G) : Finset (BalancedWickChoice (genBlack ∘ tupleGen U)) :=
      Finset.univ.filter (fun E => E.val ≠ ∅)
    let J (U : Fin 1 → Finset G) (E : BalancedWickChoice (genBlack ∘ tupleGen U)) :=
      balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
        (P.taylorTupleLiftIntegrand c0 L N k z U E (anchor U))
    P.taylorSupportPlanarOrder c0 L N k z 0 Y anchor - Y =
      ∑ U : Fin 1 → Finset G, (m.repr Y (U 0)) • ∑ E ∈ B U, J U E := by
  intro G m anchor B J
  let X (i : G) := (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite i))).position
  have hanchor (U : Fin 1 → Finset G) (i : Fin 1) (hi : (U i).Nonempty) :
      anchor U i ∈ (U i).image X := by
    rw [show anchor = taylorCommonGridAnchor L N k 0 from rfl, taylorCommonGridAnchor, dite_eq_left hi]
    exact Finset.mem_image_of_mem X (Finset.min'_mem _ _)
  have hy : (∑ U : Fin 1 → Finset G, (m.repr Y (U 0)) • m (U 0)) = Y := by
    calc
      _ = ∑ S : Finset G, (m.repr Y S) • m S :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Finset G)) _ _ fun _ => rfl
      _ = _ := m.sum_repr Y
  have hnorm : P.taylorSupportPlanarOrder c0 L N k z 0 Y anchor =
      ∑ U : Fin 1 → Finset G,
        if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
          (m.repr Y (U 0)) • ∑ E, J U E else 0 := by
    change ((1 : ℕ).factorial : ℂ)⁻¹ • (∑ U : Fin 1 → Finset G,
      if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
        (∏ i : Fin 1, m.repr Y (U i)) • ∑ E, J U E else 0) = _
    simp only [Fin.prod_univ_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  rw [hnorm]
  conv_lhs => arg 2; rw [← hy]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases h : m.repr Y (U 0) = 0
  · simp only [h, zero_smul, ite_self, sub_zero]
  · have he (i : Fin 1) : (U i).Nonempty ∧ Even (U i).card := hY (U i) (by
      rw [show i = 0 from Subsingleton.elim _ _]; exact h)
    have hU : ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X :=
      fun i => ⟨(he i).1,(he i).2,hanchor U i (he i).1⟩
    rw [ite_eq_left hU, ← smul_sub]
    exact congrArg ((m.repr Y (U 0)) • ·) (P.planarTuple_sub_carry_eq c0 L N k z U (he 0).2 (anchor U))

/-- The signed first planar order minus the incoming interaction has
a uniform inverse-square valence gain from its two contracted legs. -/
theorem taylorSupportPlanarOrder_zero_sub_le (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∀ {σ ρ : ℝ},
      1 ≤ σ → 1 ≤ 7*ρ/8 → 7*ρ/8 + σ * max 1 ((taylorLiftGramBound P c0)^2) ≤ ρ →
      ∀ {L : ℝ}, 0 < L → ∀ (N k : ℕ) {z : ℂ}, ‖z‖ ≤ 1/2 →
      ∀ (Y : Algebra (taylorJetDim N)),
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) →
      ∀ g, let w := taylorJetDiameterWeight L N k κ
        pinnedWeightedActivity (7*ρ/8) w
          (P.taylorSupportPlanarOrder c0 L N k z 0 Y (taylorCommonGridAnchor L N k 0) - Y) g ≤
          (ENNReal.ofReal (σ^2))⁻¹ * pinnedWeightedActivity ρ w Y g := by
  classical
  obtain ⟨C,b,hC,hb,hsel⟩ := P.taylorPlanarTuple_selected_pinned_le c0 hc
  refine ⟨b/2,half_pos hb,?_⟩
  intro κ hκ σ ρ hσ hlam hbudget L hL N k z hz Y hY g w
  let G := Fin (2*taylorJetDim N)
  let m := monomialBasis (taylorJetDim N)
  let lam := 7*ρ/8
  let ℓ := L / (2 : ℝ)^k
  let X (i : G) := (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite i))).position
  let anchor := taylorCommonGridAnchor L N k 0
  let B (U : Fin 1 → Finset G) : Finset (BalancedWickChoice (genBlack ∘ tupleGen U)) :=
    Finset.univ.filter (fun E => E.val ≠ ∅)
  let J (U : Fin 1 → Finset G) (E : BalancedWickChoice (genBlack ∘ tupleGen U)) :=
    balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
      (P.taylorTupleLiftIntegrand c0 L N k z U E (anchor U))
  let F (U : Fin 1 → Finset G) := (m.repr Y (U 0)) • ∑ E ∈ B U, J U E
  have hplan : P.taylorSupportPlanarOrder c0 L N k z 0 Y anchor - Y =
      ∑ U, F U := P.taylorPlanarOrder_zero_sub_eq_weightedChoices c0 L N k z Y hY
  let R := (ENNReal.ofReal (σ^2))⁻¹
  have ht U : pinnedWeightedActivity lam w (∑ E ∈ B U, J U E) g ≤
      R * (if g ∈ U 0 then ENNReal.ofReal (ρ^(U 0).card) * w (U 0) else 0) := by
    have hcard E (hE : E ∈ B U) : 2 ≤ E.val.card := by
      have hn := (Finset.mem_filter.mp hE).2
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
      have hh := balancedChoice_card E
      omega
    have hs := hsel hL N k hz κ ⟨hκ.1.le, by linarith [hκ.2]⟩ U (anchor U)
      hlam hσ (B U) hcard g
    dsimp only at hs
    have htree : (∑ _ : {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees},
        (1 : ℝ≥0∞)) ≤ 1 := by
      letI : Subsingleton {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees} := ⟨by
        intro V W
        apply Subtype.ext
        have hnil (T : {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees}) : T.val = ∅ := by
          have ht := wickSpanningTrees_toList_length T.val T.property
          exact Finset.card_eq_zero.mp (by simpa only [Finset.length_toList] using ht)
        exact (hnil V).trans (hnil W).symm⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y :
        (Finset.univ : Finset {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees}).card ≤ 1)
    have he : pinnedWeightedActivity lam w (∑ E ∈ B U, J U E) g =
        ∑ S : Finset G, if g ∈ S then ENNReal.ofReal (‖m.coord S (∑ E ∈ B U, J U E)‖ *
          (lam^S.card * Real.exp (κ * Real.sqrt (Metric.diam
            (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))))) else 0 := by
      unfold pinnedWeightedActivity
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : g ∈ S
      · rw [ite_eq_left hS, ite_eq_left hS,
          show w S = taylorJetDiameterWeight L N k κ S from rfl,
          taylorJetDiameterWeight_eq_liftSite,
          ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hlam) _)),
          mul_assoc]
      · simp [hS]
    rw [he]
    refine hs.trans ?_
    have hRoot : Finset.univ.biUnion U = U 0 := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j,hj⟩
        simpa only [show (j : Fin 1) = 0 from Subsingleton.elim _ _] using hj
      · exact fun h => ⟨0,h⟩
    have hsum : (∑ i : Fin (0+1), (U i).card) = (U 0).card :=
      @Fin.sum_univ_one _ _ (fun i => (U i).card)
    have hprod (a : Fin (0+1) → ℝ) : ∏ i, a i = a 0 :=
      @Fin.prod_univ_one _ _ a
    rw [hRoot, hsum, hprod]
    by_cases hg : g ∈ U 0
    · simp only [ite_eq_left hg, Fin.sum_univ_one, Fin.prod_univ_one, Finset.univ_eq_empty,
        Finset.prod_empty]
      refine (mul_le_mul' le_rfl htree).trans ?_
      rw [mul_one, show w (U 0) = taylorJetDiameterWeight L N k κ (U 0) from rfl,
        taylorJetDiameterWeight_eq_liftSite,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (lam + σ * max 1 (P.taylorLiftGramBound c0 ^ 2))^(U 0).card)]
      exact mul_le_mul' le_rfl (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hbudget _)) le_rfl)
    · simp [hg]
  rw [hplan]
  refine (pinnedWeightedActivity_sum_le _ F (zero_le_one.trans hlam) w g).trans ?_
  have hp U : pinnedWeightedActivity lam w (F U) g ≤
      R * (if g ∈ U 0 then ENNReal.ofReal (‖m.repr Y (U 0)‖ * ρ^(U 0).card) * w (U 0) else 0) := by
    unfold F
    rw [pinnedWeightedActivity_smul]
    refine (mul_le_mul' le_rfl (ht U)).trans ?_
    by_cases hg : g ∈ U 0
    · rw [ite_eq_left hg, ite_eq_left hg, ENNReal.ofReal_mul (norm_nonneg _)]
      exact le_of_eq (by ac_rfl)
    · simp [hg]
  refine (Finset.sum_le_sum fun U _ => hp U).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [show (∑ U : Fin 1 → Finset G,
      if g ∈ U 0 then ENNReal.ofReal (‖m.repr Y (U 0)‖ * ρ^(U 0).card) * w (U 0) else 0) =
    ∑ S : Finset G, if g ∈ S then ENNReal.ofReal (‖m.repr Y S‖ * ρ^S.card) * w S else 0 from
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Finset G)) _ _ (fun _ => rfl)]
  unfold pinnedWeightedActivity
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : g ∈ S <;> simp [hS, m, Module.Basis.coord_apply]

end TiltedIsing.Impl.Reference.GMT20Parameters
