-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarHistoryBound
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarOrder
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorBalancedReadout
import TiltedIsing.Impl.RG.FirstTreesChoiceProducts
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Valence reserve for the signed planar tuples

Sum the retained exterior coordinates before summing the balanced
choices. The contracted occurrences then cost a fixed Gram weight
per slot, as in GMT17 §6.1 (arXiv:1406.7710).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem planarTuple_choice_mass {n r d : ℕ} {colour : Fin n → Bool}
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour)
    (gen : Fin n → Fin (2*d)) (D : Finset (Fin (2*d)))
    (hgen : ∀ i, gen i ∈ D) (w : Finset (Fin (2*d)) → ℝ)
    (hw : ∀ S, 0 ≤ w S) (hmono : ∀ S ⊆ D, w S ≤ w D)
    {lam : ℝ} (hlam : 1 ≤ lam) (g : Fin (2*d))
    (F : ∀ T : Finset (ForestPair (Fin (r+1))),
      ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack)
        T.toList.length → (T → ℝ) → ℂ) :
    let f := balancedWickFamily a E
    (∑ S : Finset (Fin (2*d)), if g ∈ S then
      ENNReal.ofReal (‖(monomialBasis d).coord S
        (balancedWickSum a E (fun i => Pi.single (gen i) 1) F)‖ * (lam^S.card * w S))
      else 0) ≤
      if g ∈ D then ENNReal.ofReal (lam^(E.valᶜ).card) *
        ENNReal.ofReal (∑ T ∈ wickSpanningTrees,
          ∑ h ∈ compatibleContractionHistories T.toList f.blackVertex f.whiteVertex,
            w D * ‖∫ t in Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1), F T h t‖)
      else 0 := by
  classical
  intro a'
  let role := firstTreeChoiceRole colour E.val
  let e := gen ∘ firstTreeRoleExternalSlot role E.property
  let V := Finset.univ.image e
  let A := ∑ T ∈ wickSpanningTrees,
    ∑ h ∈ compatibleContractionHistories T.toList a'.blackVertex a'.whiteVertex,
      ‖∫ t in Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1), F T h t‖
  let Y := balancedWickSum a E (fun i => (Pi.single (gen i) 1 : GeneratorSpace d)) F
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hV : V ⊆ D := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hgen _
  have hvc : V.card ≤ (E.valᶜ).card := by
    have h := Finset.card_image_le (s := Finset.univ) (f := e)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have he : firstTreeRoleCount role .external = (E.valᶜ).card := by
      rw [firstTreeRoleCount, Fintype.card_subtype]
      congr 1
      ext i
      by_cases hi : i ∈ E.val <;> cases hc : colour i <;>
        simp [role, firstTreeChoiceRole, hi, hc]
    exact h.trans_eq he
  have hc (S : Finset (Fin (2*d))) :
      ‖(monomialBasis d).coord S Y‖ ≤ (if S = V then 1 else 0) * A := by
    refine (norm_balancedWickSum_readout_le a E _ ((monomialBasis d).coord S) F).trans ?_
    apply mul_le_mul_of_nonneg_right _ hA
    simpa only [V, e, Function.comp_def, Pi.basisFun_apply] using
      firstTreeExternalBasisWord_coord_norm e S
  change (∑ S, if g ∈ S then ENNReal.ofReal (‖(monomialBasis d).coord S Y‖ *
    (lam^S.card * w S)) else 0) ≤ _
  rw [Finset.sum_eq_single V]
  · split_ifs with hg hD
    · have hb : ‖(monomialBasis d).coord V Y‖ ≤ A := by simpa only [if_true, one_mul] using hc V
      simp_rw [← Finset.mul_sum]
      change ENNReal.ofReal (_ * _) ≤ ENNReal.ofReal _ * ENNReal.ofReal (w D * A)
      rw [← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hlam) _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ A * (lam^(E.valᶜ).card * w D) :=
          mul_le_mul hb (mul_le_mul (pow_le_pow_right₀ hlam hvc) (hmono V hV) (hw V)
            (pow_nonneg (zero_le_one.trans hlam) _))
            (mul_nonneg (pow_nonneg (zero_le_one.trans hlam) _) (hw V)) hA
        _ = _ := by ring
    · exact (hD (hV hg)).elim
    · exact bot_le
    · exact le_rfl
  · intro S _ hS
    have hn := hc S
    rw [ite_eq_right hS, zero_mul] at hn
    simp [(norm_le_zero_iff.mp hn)]
  · simp

/-- A restricted signed sum of planar Wick choices satisfies the same
pinned estimate with a gain for every required contracted occurrence. -/
theorem taylorPlanarTuple_selected_pinned_le
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ {L : ℝ}, 0 < L → ∀ (N k : ℕ) {z : ℂ}, ‖z‖ ≤ 1/2 →
      ∀ κ ∈ Set.Ico 0 b, ∀ {r : ℕ}
        (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (anchor : Fin (r+1) → ℝ × ℝ),
      ∀ {lam σ : ℝ}, 1 ≤ lam → 1 ≤ σ → ∀ {m : ℕ}
        (choices : Finset (BalancedWickChoice (genBlack ∘ tupleGen U))),
      (∀ E ∈ choices, m ≤ E.val.card) → ∀ g : Fin (2*taylorJetDim N),
      let X := fun g : Fin (2*taylorJetDim N) =>
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
      let ℓ := L / (2 : ℝ)^k
      let w (S : Finset (Fin (2*taylorJetDim N))) := Real.exp (κ * Real.sqrt
        (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ))))
      let line x y := 2 * ENNReal.ofReal (taylorDefectLine C (b-κ) ℓ (X x) (X y))
      let Q := ∑ E ∈ choices,
        balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
          (P.taylorTupleLiftIntegrand c0 L N k z U E anchor)
      (∑ S : Finset (Fin (2*taylorJetDim N)), if g ∈ S then
        ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).coord S Q‖ * (lam^S.card * w S))
        else 0) ≤
      if g ∈ Finset.univ.biUnion U then
        (ENNReal.ofReal (σ^m))⁻¹ * ENNReal.ofReal ((lam + σ * max 1 ((taylorLiftGramBound P c0)^2))^(∑ i, (U i).card) *
          ∏ i, w (U i)) *
          ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge line (U (firstTreeLabelledParent T j)) (U j.succ)
      else 0 := by
  classical
  obtain ⟨C,b,hC,hb,hplanar⟩ := P.sum_norm_taylorPlanarWick_le_supportProducts c0 hc
  refine ⟨C,b,hC,hb,?_⟩
  intro L hL N k z hz κ hκ r U anchor lam σ hlam hσ kmin choices hchoices g X ℓ w line Q
  let n := ∑ i, (U i).card
  let D := Finset.univ.biUnion U
  let colour := genBlack ∘ tupleGen U
  let G := max 1 ((taylorLiftGramBound P c0)^2)
  let W := ∏ i, w (U i)
  let H := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge line (U (firstTreeLabelledParent T j)) (U j.succ)
  let J (E : BalancedWickChoice colour) :=
    balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
      (P.taylorTupleLiftIntegrand c0 L N k z U E anchor)
  let m (Y : Algebra (taylorJetDim N)) := ∑ S : Finset (Fin (2*taylorJetDim N)),
    if g ∈ S then ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).coord S Y‖ *
      (lam^S.card * w S)) else 0
  have hw (S) : 0 ≤ w S := Real.exp_nonneg _
  have hW : 0 ≤ W := Finset.prod_nonneg fun _ _ => hw _
  have hmono S (hS : S ⊆ D) : w S ≤ w D := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ.1
    apply Real.sqrt_le_sqrt
    exact Metric.diam_mono (Finset.coe_subset.mpr (Finset.image_subset_image hS))
      (D.image _).finite_toSet.isBounded
  have hchoice (E : BalancedWickChoice colour) :
      m (J E) ≤ if g ∈ D then
        ENNReal.ofReal ((lam^(E.valᶜ).card * G^E.val.card) * W) * H else 0 := by
    have h := planarTuple_choice_mass (tupleFamily U) E (tupleGen U) D
      (fun i => Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, tupleGen_mem U i⟩)
      w hw hmono hlam g (P.taylorTupleLiftIntegrand c0 L N k z U E anchor)
    refine h.trans ?_
    split_ifs with hg
    · let role := firstTreeChoiceRole colour E.val
      let q := firstTreeRoleCount role .fastBlack
      let f := balancedWickFamily (tupleFamily U) E
      let sB := firstTreeRoleBlackSlot role E.property
      let sW := firstTreeRoleWhiteSlot role E.property
      let R := scaleOneTaylorLiftSite L k ∘ (taylorJetEquiv N).symm ∘ genSite ∘ tupleGen U
      have hslot (s : Fin q → Fin n) (hs : Function.Injective s) :
          Function.Injective (fun j => ((tupleFamily U).owner (s j), tupleGen U (s j))) :=
        fun _ _ h => hs (tupleOcc_ext U h)
      have hq : q ≤ E.val.card := by
        have hsub (i : {i : Fin n // role i = .fastBlack}) : i.val ∈ E.val := by
          by_contra hn
          have := i.property
          simp [role, firstTreeChoiceRole, hn] at this
        have hh := Fintype.card_le_of_injective (fun i : {i : Fin n // role i = .fastBlack} => (⟨i.val,hsub i⟩ : E.val))
          (fun _ _ h => Subtype.ext (congrArg (fun j : E.val => j.val) h))
        simpa only [q, firstTreeRoleCount, Fintype.card_coe] using hh
      have henv := hplanar (show 0 < ℓ by dsimp [ℓ]; positivity) hz κ hκ X
        (tupleGen U ∘ sB) (tupleGen U ∘ sW) f.blackVertex f.whiteVertex
        (R ∘ sB) (R ∘ sW) U anchor
        (hslot sB (firstTreeRoleBlackSlot_injective role E.property))
        (hslot sW (firstTreeRoleWhiteSlot_injective role E.property))
        (fun j => tupleGen_mem U (sB j)) (fun j => tupleGen_mem U (sW j))
        (fun _ => rfl) (fun _ => rfl)
      dsimp only at henv
      rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (zero_le_one.trans hlam) _)
        (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)),
        ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hlam) _)]
      rw [mul_assoc (ENNReal.ofReal (lam^(E.valᶜ).card)),
        mul_assoc (ENNReal.ofReal (lam^(E.valᶜ).card))]
      apply mul_le_mul' le_rfl
      rw [← ENNReal.ofReal_mul (p := G^E.val.card) (pow_nonneg ((le_max_left 1 _).trans' zero_le_one) _)]
      have hW' : ((taylorLiftGramBound P c0)^2)^(q-r) * W ≤ G^E.val.card * W := by
        apply mul_le_mul_of_nonneg_right _ hW
        exact (pow_le_pow_left₀ (sq_nonneg _) (le_max_right 1 _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans hq))
      refine (le_trans ?_ henv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hW') le_rfl)
      apply le_of_eq
      apply congrArg ENNReal.ofReal
      refine Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun h _ => ?_
      simp only [taylorTupleLiftIntegrand, dite_eq_left hT, role, R, sB, sW, f]
      rfl
    · exact le_rfl
  have hsum : m Q ≤ ∑ E ∈ choices, m (J E) := by
    unfold m
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with hg
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hlam) _) (hw S))), ← Finset.sum_mul]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg (zero_le_one.trans hlam) _) (hw S))
      change ‖(monomialBasis _).coord S (∑ E ∈ choices, J E)‖ ≤ _
      rw [map_sum]
      exact norm_sum_le _ _
    · simp
  change m Q ≤ if g ∈ D then _ else _
  refine hsum.trans ?_
  by_cases hg : g ∈ D
  · simp only [ite_eq_left hg]
    let R := (ENNReal.ofReal (σ^kmin))⁻¹
    let B (E : Finset (Fin n)) := lam^(Eᶜ).card * (σ*G)^E.card
    have hG : 0 ≤ G := (zero_le_one.trans (le_max_left 1 _))
    have hσ₀ : 0 < σ := zero_lt_one.trans_le hσ
    have hB E : 0 ≤ B E := by dsimp [B]; positivity
    have hp E (hE : E ∈ choices) :
        m (J E) ≤ (R * ENNReal.ofReal (B E.val * W)) * H := by
      refine (hchoice E).trans ?_
      simp only [ite_eq_left hg]
      apply mul_le_mul' _ le_rfl
      have hres : 0 < σ^kmin := pow_pos hσ₀ _
      rw [show R * ENNReal.ofReal (B E.val * W) =
          ENNReal.ofReal (B E.val * W / σ^kmin) by
        rw [ENNReal.ofReal_div_of_pos hres]
        exact mul_comm _ _]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ hres).mpr
      calc
        _ ≤ (lam^(E.valᶜ).card * G^E.val.card * W) * σ^E.val.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ (hchoices E hE)) (by positivity)
        _ = _ := by simp only [B, mul_pow]; ring
    have hsumB : (∑ E : BalancedWickChoice colour, B E.val) ≤ (lam+σ*G)^n := by
      let balanced := Finset.univ.filter (fun E : Finset (Fin n) =>
        firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
      rw [← Finset.sum_subtype balanced (by simp [balanced]) B]
      calc
        _ ≤ ∑ E : Finset (Fin n), (∏ _ ∈ E, σ*G) * ∏ _ ∈ Eᶜ, lam := by
          rw [show B = (fun E => (∏ _ ∈ E, σ*G) * ∏ _ ∈ Eᶜ, lam) by
            funext E; simp [B, mul_comm]]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
        _ = _ := by rw [firstTreeSlotChoiceSum]; simp [add_comm]
    calc
      _ ≤ ∑ E ∈ choices, (R * ENNReal.ofReal (B E.val * W)) * H :=
        Finset.sum_le_sum fun E hE => hp E hE
      _ ≤ ∑ E : BalancedWickChoice colour, (R * ENNReal.ofReal (B E.val * W)) * H :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
      _ = R * ENNReal.ofReal ((∑ E : BalancedWickChoice colour, B E.val) * W) * H := by
        rw [← Finset.sum_mul, ← Finset.mul_sum,
          ← ENNReal.ofReal_sum_of_nonneg (fun E _ => mul_nonneg (hB E.val) hW),
          ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hsumB hW))) le_rfl
  · simpa only [hg, ite_false, Finset.sum_const_zero] using
      Finset.sum_le_sum (s := choices) (fun E _ => hchoice E)

/-- The signed planar tuple satisfies a pinned BBF estimate with the
same diameter exponent on the incoming supports. The outgoing valence
base increases by only a fixed per-slot Gram cost. -/
theorem taylorPlanarTuple_pinned_le
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ {L : ℝ}, 0 < L → ∀ (N k : ℕ) {z : ℂ}, ‖z‖ ≤ 1/2 →
      ∀ κ ∈ Set.Ico 0 b, ∀ {r : ℕ}
        (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (anchor : Fin (r+1) → ℝ × ℝ),
      ∀ {lam : ℝ}, 1 ≤ lam → ∀ g : Fin (2*taylorJetDim N),
      let X := fun g : Fin (2*taylorJetDim N) =>
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
      let ℓ := L / (2 : ℝ)^k
      let w (S : Finset (Fin (2*taylorJetDim N))) := Real.exp (κ * Real.sqrt
        (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ))))
      let line x y := 2 * ENNReal.ofReal (taylorDefectLine C (b-κ) ℓ (X x) (X y))
      let Q := ∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
        balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
          (P.taylorTupleLiftIntegrand c0 L N k z U E anchor)
      (∑ S : Finset (Fin (2*taylorJetDim N)), if g ∈ S then
        ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).coord S Q‖ * (lam^S.card * w S))
        else 0) ≤
      if g ∈ Finset.univ.biUnion U then
        ENNReal.ofReal ((lam + max 1 ((taylorLiftGramBound P c0)^2))^(∑ i, (U i).card) *
          ∏ i, w (U i)) *
          ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge line (U (firstTreeLabelledParent T j)) (U j.succ)
      else 0 := by
  classical
  obtain ⟨C,b,hC,hb,h⟩ := P.taylorPlanarTuple_selected_pinned_le c0 hc
  refine ⟨C,b,hC,hb,?_⟩
  intro L hL N k z hz κ hκ r U anchor lam hlam g
  simpa only [pow_zero, ENNReal.ofReal_one, inv_one, one_mul] using
    h hL N k hz κ hκ U anchor hlam (show (1 : ℝ) ≤ 1 from le_rfl)
      Finset.univ (fun _ _ => Nat.zero_le _) g

end TiltedIsing.Impl.Reference.GMT20Parameters
