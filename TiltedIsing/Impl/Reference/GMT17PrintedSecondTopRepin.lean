-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopPlacementBudget
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPinnedMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopCanonicalMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPinnedMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareOrdering
import Mathlib.Tactic

/-! # Reanchoring the absolute inherited placements at a parent occurrence -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- Root a complete ordered word at its first leg, without changing its labels. -/
def rootedParentInput {d : ℕ} (w : Fin (2 * (d + 1)) → Leg) : RootedTopWord d :=
  ⟨fun i => ((w i).1 - (w 0).1, (w i).2), sub_self _⟩

private def topPlacementPermute {d : ℕ} (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    Equiv.Perm (TopCanonicalPlacement d) where
  toFun u := ⟨u.1, σ.toEmbedding.trans u.2.1, u.2.2⟩
  invFun u := ⟨u.1, σ.symm.toEmbedding.trans u.2.1, u.2.2⟩
  left_inv u := congrArg (Sigma.mk u.1) (Prod.ext (Function.Embedding.ext fun i => by simp) rfl)
  right_inv u := congrArg (Sigma.mk u.1) (Prod.ext (Function.Embedding.ext fun i => by simp) rfl)

private theorem topPlacementPermute_full {d : ℕ} (σ : Equiv.Perm (Fin (2 * (d + 1))))
    (u : TopCanonicalPlacement d) :
    let t := -((topContourPlacementDatum u.1.2 u.2).1.val (σ 0)).1
    (topContourPlacementWord u.1.2 (topPlacementPermute σ u).2).val.1 =
      translateTopLeg t ∘ (topContourPlacementWord u.1.2 u.2).val.1 := by
  intro t
  let offset (b : PlaneSlot (fun i => (u.1.2 i).degree)) := (u.1.2 b.1).sites b.2
  let x (b : PlaneSlot (fun i => (u.1.2 i).degree)) := Fin.cases 0 u.2.2.2 b.1 + offset b
  funext b
  apply Prod.ext
  · change x b - x (u.2.1 (σ 0)) = x b - x (u.2.1 0) + -(x (u.2.1 (σ 0)) - x (u.2.1 0))
    abel
  · rfl

private theorem topPlacementPermute_output {d : ℕ} (σ : Equiv.Perm (Fin (2 * (d + 1))))
    (u : TopCanonicalPlacement d) :
    (topContourPlacementDatum u.1.2 (topPlacementPermute σ u).2).1 =
      rootedParentInput ((topContourPlacementDatum u.1.2 u.2).1.val ∘ σ) := by
  apply Subtype.ext
  funext i
  have h := congrFun (topPlacementPermute_full σ u) (u.2.1 (σ i))
  change _ = translateTopLeg (-((topContourPlacementDatum u.1.2 u.2).1.val (σ 0)).1)
    ((topContourPlacementDatum u.1.2 u.2).1.val (σ i)) at h
  exact h.trans (by unfold translateTopLeg rootedParentInput; simp only [Function.comp_apply, sub_eq_add_neg])

private theorem topPlacementPermute_norm {d : ℕ} (a : ℝ)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) (u : TopCanonicalPlacement d) :
    ‖topPlacedCoefficient a (topPlacementPermute σ u)‖ = ‖topPlacedCoefficient a u‖ := by
  let R := topContourPlacementDatum u.1.2 u.2
  let S := topContourPlacementDatum u.1.2 (topPlacementPermute σ u).2
  let t := -(R.1.val (σ 0)).1
  have hOut : S.1.val = translateTopLeg t ∘ (R.1.val ∘ σ) := by
    rw [show S.1 = rootedParentInput (R.1.val ∘ σ) from topPlacementPermute_output σ u]
    funext i
    simp only [rootedParentInput, Function.comp_apply, translateTopLeg, t, sub_eq_add_neg]
  have hDatum : S.2 = translateTopDatum t (planeWickDatumPermuteOutput R.2 σ) := by
    let e := σ.toEmbedding.trans u.2.1
    change (⟨_, e, fun b => (topContourPlacementWord u.1.2 (topPlacementPermute σ u).2).val.1 b.val⟩ :
      PlaneWickDatum (u.1.1 + 1) d) = ⟨_, e, fun b => translateTopLeg t
        ((topContourPlacementWord u.1.2 u.2).val.1 b.val)⟩
    exact congrArg (fun l => (⟨_, e, l⟩ : PlaneWickDatum (u.1.1 + 1) d))
      (funext fun b => congrFun (topPlacementPermute_full σ u) b.val)
  have hWick :
      planeWickTerm (planeCovariance 0 0) (planeBare a) S.1.val S.2 =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          planeWickTerm (planeCovariance 0 0) (planeBare a) R.1.val R.2 := by
    rw [hOut, hDatum, planeWickTerm_top_translate, planeWickTerm_permute_retained]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  unfold topPlacedCoefficient
  rw [topCanonicalContourCoefficient_eq_native, topCanonicalContourCoefficient_eq_native]
  change ‖(topVertexMultiplicity u.1.2 : ℂ) * ((∏ j, fermiPhase (S.1.val j).2 (S.1.val j).1) *
      ((u.1.1 + 1).factorial : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 0 0) (planeBare a) S.1.val S.2)‖ =
    ‖(topVertexMultiplicity u.1.2 : ℂ) * ((∏ j, fermiPhase (R.1.val j).2 (R.1.val j).1) *
      ((u.1.1 + 1).factorial : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 0 0) (planeBare a) R.1.val R.2)‖
  simp only [hWick, norm_mul, norm_prod, hsign, norm_fermiPhase_eq_one,
    Finset.prod_const_one, one_mul]

/-- The absolute inherited coefficients, before summing the signed placements.
A change of the retained ordering repins the inherited contour by the first
retained field and preserves this absolute fiber mass. -/
noncomputable def topRetainedPlacementMass (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) : ℝ≥0∞ :=
  ∑' u : TopRetainedPlacement (rootedParentInput w), ‖topPlacedCoefficient a u.val‖ₑ

private theorem rootedParentInput_idem {d : ℕ} (w : RootedTopWord d) :
    rootedParentInput w.val = w := by
  apply Subtype.ext
  funext i
  simp only [rootedParentInput, w.property, sub_zero, Prod.eta]

private theorem rootedParentInput_perm_repinned {d : ℕ}
    (w : Fin (2 * (d + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    rootedParentInput ((rootedParentInput w).val ∘ σ) = rootedParentInput (w ∘ σ) := by
  apply Subtype.ext
  funext i
  apply Prod.ext
  · change (w (σ i)).1 - (w 0).1 - ((w (σ 0)).1 - (w 0).1) =
      (w (σ i)).1 - (w (σ 0)).1
    abel
  · rfl

/-- The absolute inherited family is invariant under all permutations
of the ordered retained legs. The signed reindexing is applied before
taking each norm. -/
theorem topRetainedPlacementMass_permute (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    topRetainedPlacementMass a d (w ∘ σ) = topRetainedPlacementMass a d w := by
  let P := topPlacementPermute σ
  let E : TopRetainedPlacement (rootedParentInput w) ≃
      TopRetainedPlacement (rootedParentInput (w ∘ σ)) :=
    { toFun := fun u => ⟨P u.val, (topPlacementPermute_output σ u.val).trans
        ((congrArg (fun v : RootedTopWord d => rootedParentInput (v.val ∘ σ)) u.property).trans
          (rootedParentInput_perm_repinned w σ))⟩
      invFun := fun u => ⟨P.symm u.val, (topPlacementPermute_output σ.symm u.val).trans
        ((congrArg (fun v : RootedTopWord d => rootedParentInput (v.val ∘ σ.symm)) u.property).trans
          ((rootedParentInput_perm_repinned (w ∘ σ) σ.symm).trans
            (congrArg rootedParentInput (funext fun i => congrArg w (σ.apply_symm_apply i)))))⟩
      left_inv := fun u => Subtype.ext (P.symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext (P.apply_symm_apply u.val) }
  unfold topRetainedPlacementMass
  rw [← E.tsum_eq]
  exact tsum_congr fun u => by
    simp only [← ofReal_norm]
    exact congrArg ENNReal.ofReal (topPlacementPermute_norm a σ u.val)

/-- Moving the whole input word leaves its absolute placement mass unchanged. -/
theorem topRetainedPlacementMass_translate (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) (t : Position) :
    topRetainedPlacementMass a d (fun i => ((w i).1 + t, (w i).2)) =
      topRetainedPlacementMass a d w := by
  have h : rootedParentInput (fun i => ((w i).1 + t, (w i).2)) = rootedParentInput w := by
    apply Subtype.ext
    funext i
    exact Prod.ext (add_sub_add_right_eq_sub _ _ _) rfl
  exact congrArg (fun v : RootedTopWord d =>
    ∑' u : TopRetainedPlacement v, ‖topPlacedCoefficient a u.val‖ₑ) h

/-- The weight of all inherited placements at one specified ordered word. -/
noncomputable def topRetainedMomentActivity (a b : ℝ) (p : ℕ)
    (V : PlaneTopBareVertex) : ℝ≥0∞ :=
  ENNReal.ofReal (b ^ (2 * (V.1 + 1)) * planeTopSupportMoment (planeTopBareVertexSupport V) ^ p) *
    topRetainedPlacementMass a V.1 V.2

private theorem topRetainedMomentActivity_rooted_eq (a b : ℝ) (p d : ℕ) :
    (∑' w : RootedTopWord d, topRetainedMomentActivity a b p ⟨d, w.val⟩) =
      ∑' u, topPlacementMomentMass a b p d u := by
  rw [← ENNReal.tsum_fiberwise (topPlacementMomentMass a b p d)
    (fun u => (topContourPlacementDatum u.1.2 u.2).1)]
  apply tsum_congr
  intro w
  simp only [topRetainedMomentActivity, topRetainedPlacementMass, ← ENNReal.tsum_mul_left]
  let E : TopRetainedPlacement (rootedParentInput w.val) ≃ TopRetainedPlacement w :=
    Equiv.subtypeEquivRight fun u => Iff.of_eq (congrArg
      (fun v : RootedTopWord d => (topContourPlacementDatum u.1.2 u.2).1 = v)
        (rootedParentInput_idem w))
  change _ = ∑' v : TopRetainedPlacement w, topPlacementMomentMass a b p d v.val
  rw [← E.tsum_eq (fun v : TopRetainedPlacement w => topPlacementMomentMass a b p d v.val)]
  apply tsum_congr
  intro u
  let v := E u
  have hv := v.property
  change (topContourPlacementDatum u.val.1.2 u.val.2).1 = w at hv
  simp only [topPlacementMomentMass]
  change _ = ENNReal.ofReal (b ^ (2 * (d + 1)) * planeTopSupportMoment
    (Finset.univ.image (topContourPlacementDatum u.val.1.2 u.val.2).1.val) ^ p) *
      ‖topPlacedCoefficient a u.val‖ₑ
  rw [hv]
  rfl

private theorem topRetainedMomentActivity_pinned_word_le (a b : ℝ) (p d : ℕ)
    (g : Leg) (j : Fin (2 * (d + 1))) :
    (∑' w : PlanePinnedWord (2 * (d + 1)) j g, topRetainedMomentActivity a b p ⟨d, w.val⟩) ≤
      ∑' u, topPlacementMomentMass a b p d u := by
  rw [← topRetainedMomentActivity_rooted_eq]
  let σ := Equiv.swap (0 : Fin (2 * (d + 1))) j
  let F (w : PlanePinnedWord (2 * (d + 1)) j g) : RootedTopWord d :=
    ⟨fun i => ((w.val (σ i)).1 + -g.1, (w.val (σ i)).2), by
      simp [σ, Equiv.swap_apply_left, w.property]⟩
  have hF : Function.Injective F := by
    intro u v h
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val h) (σ.symm i)
    change ((u.val (σ (σ.symm i))).1 + -g.1, (u.val (σ (σ.symm i))).2) =
      ((v.val (σ (σ.symm i))).1 + -g.1, (v.val (σ (σ.symm i))).2) at hi
    simp only [σ.apply_symm_apply, Prod.mk.injEq, add_left_inj] at hi
    exact Prod.ext hi.1 hi.2
  have hMass (w : PlanePinnedWord (2 * (d + 1)) j g) :
      topRetainedMomentActivity a b p ⟨d, (F w).val⟩ =
        topRetainedMomentActivity a b p ⟨d, w.val⟩ := by
    change topRetainedMomentActivity a b p
      ⟨d, fun i => (((w.val ∘ σ) i).1 + -g.1, ((w.val ∘ σ) i).2)⟩ = _
    simp only [topRetainedMomentActivity, planeTopBareVertexSupport, wordSupportMoment_translate,
      topRetainedPlacementMass_translate, wordSupportMoment_perm, topRetainedPlacementMass_permute]
  simp_rw [← hMass]
  exact ENNReal.tsum_comp_le_tsum_of_injective hF
    (fun w : RootedTopWord d => topRetainedMomentActivity a b p ⟨d, w.val⟩)

private theorem topRetainedMomentActivity_support_le (a b : ℝ) (hb : 1 ≤ b)
    (p d : ℕ) (g : Leg) :
    (∑' w : Fin (2 * (d + 1)) → Leg,
      if g ∈ planeTopBareVertexSupport ⟨d, w⟩ then topRetainedMomentActivity a b p ⟨d, w⟩ else 0) ≤
      ∑' u, topPlacementMomentMass a (2 * b) p d u := by
  let n := 2 * (d + 1)
  let A (w : Fin n → Leg) := topRetainedMomentActivity a b p ⟨d, w⟩
  calc
    _ ≤ ∑' w : Fin n → Leg, ∑ j : Fin n, if w j = g then A w else 0 := by
      apply ENNReal.tsum_le_tsum
      intro w
      split_ifs with hw
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
        have hh := Finset.single_le_sum (f := fun j => if w j = g then A w else 0)
          (fun _ _ => zero_le) (Finset.mem_univ j)
        simpa only [ite_eq_left hj, A] using hh
      · exact zero_le
    _ = ∑ j : Fin n, ∑' w : PlanePinnedWord n j g, A w.val := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑' w, ({w : Fin n → Leg | w j = g} : Set (Fin n → Leg)).indicator A w :=
          tsum_congr fun w => by simp [Set.indicator]
        _ = _ := (tsum_subtype {w | w j = g} A).symm
    _ ≤ ∑ _j : Fin n, ∑' u, topPlacementMomentMass a b p d u :=
      Finset.sum_le_sum fun j _ => topRetainedMomentActivity_pinned_word_le a b p d g j
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro u
      unfold topPlacementMomentMass
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by unfold planeTopSupportMoment; positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- The absolute inherited top family has pinned support mass of order
one at every parent input leg. The valence factor for repinning is paid
by doubling the field reserve before applying the top placement bound. -/
theorem topRetainedMomentActivity_pinned_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ g : Leg,
      (∑' S : {S : Finset Leg // g ∈ S},
        firstTreeSupportActivity planeTopBareVertexSupport (topRetainedMomentActivity a b p) S.val) ≤
        ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, C, hr, hC, H⟩ := topPlacementMomentMass_linear (2 * b) (by linarith) p
  refine ⟨r, C, hr, hC, fun a ha g => ?_⟩
  have he := firstTreeSupportActivity_rooted_sum planeTopBareVertexSupport
    (topRetainedMomentActivity a b p) (fun _ => 1) g
  simp only [mul_one] at he
  rw [he, ENNReal.tsum_sigma']
  exact (ENNReal.tsum_le_tsum fun d => topRetainedMomentActivity_support_le a b hb p d g).trans (H a ha)

/-- The higher retained degrees of the absolute inherited top family
have a quadratic budget at every possible parent pin. -/
theorem topRetainedMomentActivity_pinned_higher_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ g : Leg,
      (∑' S : {S : Finset Leg // g ∈ S},
        firstTreeSupportActivity planeTopBareVertexSupport
          (fun V => if 1 ≤ V.1 then topRetainedMomentActivity a b p V else 0) S.val) ≤
        ENNReal.ofReal (C * |bareCoordinate a| ^ 2) := by
  obtain ⟨r, C, hr, hC, H⟩ := topPlacementMomentMass_higher_quadratic (2 * b) (by linarith) p
  refine ⟨r, C, hr, hC, fun a ha g => ?_⟩
  have he := firstTreeSupportActivity_rooted_sum planeTopBareVertexSupport
    (fun V => if 1 ≤ V.1 then topRetainedMomentActivity a b p V else 0) (fun _ => 1) g
  simp only [mul_one] at he
  rw [he, ENNReal.tsum_sigma']
  let F (d : ℕ) := ∑' u, topPlacementMomentMass a (2 * b) p d u
  have h (d : ℕ) :
      (∑' w : Fin (2 * (d + 1)) → Leg,
        if g ∈ planeTopBareVertexSupport ⟨d, w⟩ then
          if 1 ≤ d then topRetainedMomentActivity a b p ⟨d, w⟩ else 0 else 0) ≤
        ({d : ℕ | 1 ≤ d} : Set ℕ).indicator F d := by
    by_cases hd : 1 ≤ d
    · simpa only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hd, F] using
        topRetainedMomentActivity_support_le a b hb p d g
    · simp [Set.indicator, hd]
  exact (ENNReal.tsum_le_tsum h).trans (by rw [← tsum_subtype]; exact H a ha)

/-- Convert a placed fast contour coefficient to the phase-stripped
point coefficient at an arbitrary complete inherited input word. -/
noncomputable def topRetainedPointCoefficient (a : ℝ) {d : ℕ}
    (w : Fin (2 * (d + 1)) → Leg) (u : TopRetainedPlacement (rootedParentInput w)) : ℂ :=
  (∏ j, fermiPhase ((rootedParentInput w).val j).2 ((rootedParentInput w).val j).1)⁻¹ *
    topPlacedCoefficient a u.val

/-- In the phase-stripped point convention the inherited sum has the
same absolute budget used for the rooted reassembly. -/
theorem topRetainedPointCoefficient_enorm (a : ℝ) {d : ℕ}
    (w : Fin (2 * (d + 1)) → Leg) :
    (∑' u, ‖topRetainedPointCoefficient a w u‖ₑ) = topRetainedPlacementMass a d w := by
  unfold topRetainedPlacementMass
  apply tsum_congr
  intro u
  rw [← ofReal_norm, ← ofReal_norm]
  simp only [topRetainedPointCoefficient, norm_mul, norm_inv, norm_prod, norm_fermiPhase_eq_one,
    Finset.prod_const_one, inv_one, one_mul]

/-- The same signed inherited family sums to the actual top fast
point kernel at every retained parent word, including translated words. -/
theorem topRetainedPointCoefficient_hasSum :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ d (w : Fin (2 * (d + 1)) → Leg),
        HasSum (topRetainedPointCoefficient a w)
          (planeFastContribution 0 (planeBare a) d w) := by
  obtain ⟨r, hr, H⟩ := topRetainedPlacement_hasSum
  refine ⟨r, hr, fun a ha d w => ?_⟩
  let v := rootedParentInput w
  let p := ∏ j, fermiPhase (v.val j).2 (v.val j).1
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  have hv : v.val = (fun i => ((w i).1 + -(w 0).1, (w i).2)) := by
    funext i
    exact Prod.ext (sub_eq_add_neg _ _) rfl
  have h := (H a ha d v).mul_left p⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul, hv,
    planeFastContribution_top_translationInvariant] at h
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
