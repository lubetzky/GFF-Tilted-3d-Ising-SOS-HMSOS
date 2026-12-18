-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesMarkedChoices
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Finite connected coefficients on quotient support fibres

The Gram vectors may live in the twisted-grid Hilbert space. The output
weight is imposed on the coefficients in site coordinates, and the
endpoint sums range over the actual input supports (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal

namespace TiltedIsing.Impl.RG
open Grassmann

private theorem balancedChoice_coefficient_le_support
    {N r m d : ℕ} {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (position : Fin N → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j, position j)) {j | colour j = true})
    (hw : Set.InjOn (fun j => (family.owner j, position j)) {j | colour j = false})
    (hpos : ∀ j, position j ∈ support (family.owner j))
    (hC : ∀ i j, colour i = true → colour j = false →
      ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (position i) (position j))
    (E : Finset (Fin N))
    (h : firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
    (U : Finset (Fin (2*d))) :
    let role := firstTreeChoiceRole colour E
    let black := firstTreeRoleBlackSlot role h
    let white := firstTreeRoleWhiteSlot role h
    let ext := firstTreeRoleExternalSlot role h
    ENNReal.ofReal ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (family.insertion (firstTreeRoleVectors role b w e)))‖ ≤
      ENNReal.ofReal (((∏ i, max 1 ‖u (black i)‖) * ∏ j, max 1 ‖v (white j)‖) *
        ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ _ (e ∘ ext))‖) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  let z := fun E U => (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))
  let role := firstTreeChoiceRole colour E
  let black := firstTreeRoleBlackSlot role h
  let white := firstTreeRoleWhiteSlot role h
  let ext := firstTreeRoleExternalSlot role h
  let fam := firstTreeOccurrenceRelabel family (firstTreeBalancedRoleEnum role h)
  let G := (∏ i, max 1 ‖u (black i)‖) * ∏ j, max 1 ‖v (white j)‖
  let extCoeff : Finset (Fin (2*d)) → ℂ := fun U => (monomialBasis d).coord U
    (ExteriorAlgebra.ιMulti ℂ _ (e ∘ ext))
  have Hblack (i : Fin _) : colour (black i) = true :=
    firstTreeChoiceRole_black_colour colour E _ (firstTreeRoleBlackSlot_role role h i)
  have Hwhite (j : Fin _) : colour (white j) = false :=
    firstTreeChoiceRole_white_colour colour E _ (firstTreeRoleWhiteSlot_role role h j)
  change ENNReal.ofReal ‖z E U‖ ≤ ENNReal.ofReal (G * ‖extCoeff U‖) * trees
  dsimp only [z]
  rw [firstTreeBalancedChoice_cumulant C family role h b w e]
  have H := firstTreeExternalCoefficient_norm_le_endpoints C fam
    (b ∘ black) (w ∘ white) (e ∘ ext)
    (firstTreeOccurrenceRelabel_even family _ heven) (u ∘ black) (v ∘ white)
    (fun i j => hgram _ _ (Hblack i) (Hwhite j)) U
  have htree := firstTreeEndpointSum_le_supportProducts
    fam.blackVertex fam.whiteVertex (C.submatrix (b ∘ black) (w ∘ white))
    (position ∘ black) (position ∘ white) support k hsymm
    (fun i j hij => firstTreeRoleBlackSlot_injective role h (hb (Hblack i) (Hblack j) hij))
    (fun i j hij => firstTreeRoleWhiteSlot_injective role h (hw (Hwhite i) (Hwhite j) hij))
    (fun i => hpos _) (fun j => hpos _) (fun i j => hC _ _ (Hblack i) (Hwhite j))
  refine (ENNReal.ofReal_le_ofReal H).trans ?_
  change ENNReal.ofReal ((firstTreeEndpointSum fam.blackVertex fam.whiteVertex
    (C.submatrix (b ∘ black) (w ∘ white)) * G) * ‖extCoeff U‖) ≤ _
  rw [mul_assoc, ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg _ _ _), mul_comm]
  exact mul_le_mul_of_nonneg_left htree bot_le

/-- Regroup the original padded slot choices by colour and by external
status, keeping the budgets independent of the Gram Hilbert space. -/
theorem torusFirstTrees_balancedChoice_cost
    {N : ℕ} (colour : Fin N → Bool) (E : Finset (Fin N))
    (h : firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
    (gB gW external : Fin N → ℝ) :
    let role := firstTreeChoiceRole colour E
    (((∏ i, gB (firstTreeRoleBlackSlot role h i)) *
      ∏ j, gW (firstTreeRoleWhiteSlot role h j)) *
        ∏ i, external (firstTreeRoleExternalSlot role h i)) =
      (∏ j ∈ E, if colour j then gB j else gW j) * ∏ j ∈ Eᶜ, external j := by
  let role := firstTreeChoiceRole colour E
  let black := firstTreeRoleBlackSlot role h
  let white := firstTreeRoleWhiteSlot role h
  let ext := firstTreeRoleExternalSlot role h
  let fast j := if colour j then gB j else gW j
  let cost := (∏ j ∈ E, fast j) * ∏ j ∈ Eᶜ, external j
  let G := (∏ i, gB (black i)) * ∏ j, gW (white j)
  have Hblack (i : Fin _) : colour (black i) = true :=
    firstTreeChoiceRole_black_colour colour E _ (firstTreeRoleBlackSlot_role role h i)
  have Hwhite (j : Fin _) : colour (white j) = false :=
    firstTreeChoiceRole_white_colour colour E _ (firstTreeRoleWhiteSlot_role role h j)
  change G * (∏ i, external (ext i)) = cost
  let slot j := if j ∈ E then fast j else external j
  have hslot : ∏ j, slot j = cost := by
    unfold slot cost
    rw [Finset.prod_ite]
    congr 1 <;> (congr 1; ext j; simp)
  rw [← hslot, firstTreeRole_product role h]
  change G * (∏ i, external (ext i)) =
    ((∏ i, slot (black i)) * ∏ j, slot (white j)) * ∏ i, slot (ext i)
  apply congrArg₂ (· * ·)
  · unfold G
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      have hi : black i ∈ E := by
        by_contra hn
        have ht := firstTreeRoleBlackSlot_role role h i
        change firstTreeChoiceRole colour E (black i) = .fastBlack at ht
        simp [firstTreeChoiceRole, hn] at ht
      simp [slot, hi, fast, Hblack i]
    · apply Finset.prod_congr rfl
      intro j _
      have hj : white j ∈ E := by
        by_contra hn
        have ht := firstTreeRoleWhiteSlot_role role h j
        change firstTreeChoiceRole colour E (white j) = .fastWhite at ht
        simp [firstTreeChoiceRole, hn] at ht
      simp [slot, hj, fast, Hwhite j]
  · apply Finset.prod_congr rfl
    intro i _
    have hi : ext i ∉ E := by
      intro hi
      have ht := firstTreeBalancedRoleEnum_external role h i
      change firstTreeChoiceRole colour E (ext i) = .external at ht
      simp only [firstTreeChoiceRole, hi, ite_true] at ht
      split at ht <;> contradiction
    simp only [slot, hi, ite_false]

private theorem sum_weighted_le {I : Type*} [Fintype I]
    (f g w : I → ℝ) (G : ℝ) (trees : ℝ≥0∞) (B : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hw : ∀ i, 0 ≤ w i)
    (hG : 0 ≤ G) (h : ∀ i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal (G * g i) * trees)
    (hB : (∑ i, g i * w i) ≤ B) :
    (∑ i, ENNReal.ofReal (f i * w i)) ≤ ENNReal.ofReal (G * B) * trees := by
  calc
    _ ≤ ∑ i, ENNReal.ofReal (G * (g i * w i)) * trees := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc, ENNReal.ofReal_mul (hf i),
        ENNReal.ofReal_mul (mul_nonneg hG (hg i)), mul_right_comm]
      exact mul_le_mul_of_nonneg_right (h i) bot_le
    _ = ENNReal.ofReal (G * ∑ i, g i * w i) * trees := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg hG (mul_nonneg (hg i) (hw i))), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hB hG)) bot_le

private theorem balancedChoice_le_support
    {N r m d : ℕ} {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (position : Fin N → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j, position j)) {j | colour j = true})
    (hw : Set.InjOn (fun j => (family.owner j, position j)) {j | colour j = false})
    (hpos : ∀ j, position j ∈ support (family.owner j))
    (hC : ∀ i j, colour i = true → colour j = false →
      ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (position i) (position j))
    (weight : Finset (Fin (2*d)) → ℝ) (hweight : ∀ U, 0 ≤ weight U)
    (leg : Fin N → Fin (2*d) → ℝ) (hleg0 : ∀ j y, 0 ≤ leg j y)
    (external : Fin N → ℝ) (_he : ∀ j, 0 ≤ external j)
    (hcover : ∀ E : Finset (Fin N),
      ∀ h : firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack,
      ∀ f : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E) .external) → Fin (2*d),
      weight (Finset.univ.image f) ≤
        ∏ i, leg (firstTreeRoleExternalSlot (firstTreeChoiceRole colour E) h i) (f i))
    (hleg : ∀ j, (∑ y : Fin (2*d), ‖e j y‖ * leg j y) ≤ external j)
    (E : Finset (Fin N))
    (h : firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))‖ * weight U)) ≤
      ENNReal.ofReal ((∏ j ∈ E, if colour j then max 1 ‖u j‖ else max 1 ‖v j‖) *
          ∏ j ∈ Eᶜ, external j) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let fast j := if colour j then max 1 ‖u j‖ else max 1 ‖v j‖
  let cost (E : Finset (Fin N)) := (∏ j ∈ E, fast j) * ∏ j ∈ Eᶜ, external j
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  let z := fun E U => (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))
  let role := firstTreeChoiceRole colour E
  let black := firstTreeRoleBlackSlot role h
  let white := firstTreeRoleWhiteSlot role h
  let ext := firstTreeRoleExternalSlot role h
  change (∑ U, ENNReal.ofReal (‖z E U‖ * weight U)) ≤ ENNReal.ofReal (cost E) * trees
  let G := (∏ i, max 1 ‖u (black i)‖) * ∏ j, max 1 ‖v (white j)‖
  let extCoeff : Finset (Fin (2*d)) → ℂ := fun U => (monomialBasis d).coord U
    (ExteriorAlgebra.ιMulti ℂ _ (e ∘ ext))
  have hpoint (U : Finset (Fin (2*d))) :
      ENNReal.ofReal ‖z E U‖ ≤ ENNReal.ofReal (G * ‖extCoeff U‖) * trees :=
    balancedChoice_coefficient_le_support C family colour b w e u v heven hgram position
      support k hsymm hb hw hpos hC E h U
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hbudget : G * (∏ i, external (ext i)) = cost E :=
    torusFirstTrees_balancedChoice_cost colour E h (fun j => max 1 ‖u j‖)
      (fun j => max 1 ‖v j‖) external
  have hword := firstTreeExternalWord_product_bound (e ∘ ext) weight hweight
    (fun i => leg (ext i)) 1 (by simpa only [one_mul] using hcover E h)
  have hlegprod : (∑ U, ‖extCoeff U‖ * weight U) ≤ ∏ i, external (ext i) := by
    refine hword.trans ?_
    rw [one_mul]
    exact Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (hleg0 _ _))
      (fun i _ => hleg (ext i))
  rw [← hbudget]
  exact sum_weighted_le (fun U => ‖z E U‖) _ weight G trees _
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hweight hG hpoint hlegprod

/-- Actual complete-word cumulants are dominated by their positive support
tree sum when the output weight is paid by the indicated leg budgets.
The spaces of the Gram vectors, the output basis and the quotient input
positions are independent. -/
theorem torusFirstTrees_connectedSupport_le_of_outputWeight
    {N r m d : ℕ} {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → H)
    (scalar : Fin (r+1) → ℂ)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (position : Fin N → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j, position j)) {j | colour j = true})
    (hw : Set.InjOn (fun j => (family.owner j, position j)) {j | colour j = false})
    (hpos : ∀ j, position j ∈ support (family.owner j))
    (hC : ∀ i j, colour i = true → colour j = false →
      ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (position i) (position j))
    (weight : Finset (Fin (2*d)) → ℝ) (hweight : ∀ U, 0 ≤ weight U)
    (leg : Fin N → Fin (2*d) → ℝ) (hleg0 : ∀ j y, 0 ≤ leg j y)
    (external : Fin N → ℝ) (he : ∀ j, 0 ≤ external j)
    (hcover : ∀ E : Finset (Fin N),
      ∀ h : firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack,
      ∀ f : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E) .external) → Fin (2*d),
      weight (Finset.univ.image f) ≤
        ∏ i, leg (firstTreeRoleExternalSlot (firstTreeChoiceRole colour E) h i) (f i))
    (hleg : ∀ j, (∑ y : Fin (2*d), ‖e j y‖ * leg j y) ≤ external j) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (fun i => scalar i • family.insertion (firstTreeOriginalFastVectors colour b w +
          (fun j => (0, e j))) i))‖ * weight U)) ≤
      ENNReal.ofReal ((∏ i, ‖scalar i‖) * ∏ j,
        (external j + if colour j then max 1 ‖u j‖ else max 1 ‖v j‖)) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let choices := (Finset.univ : Finset (Finset (Fin N))).filter
    (fun E => firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
  let fast j := if colour j then max 1 ‖u j‖ else max 1 ‖v j‖
  let cost (E : Finset (Fin N)) := (∏ j ∈ E, fast j) * ∏ j ∈ Eᶜ, external j
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  let z := fun E U => (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))
  have hf (j : Fin N) : 0 ≤ fast j := by dsimp [fast]; split <;> positivity
  have hcost (E : Finset (Fin N)) : 0 ≤ cost E :=
    mul_nonneg (Finset.prod_nonneg fun j _ => hf j) (Finset.prod_nonneg fun j _ => he j)
  have hE (E : Finset (Fin N)) (hE : E ∈ choices) :
      (∑ U, ENNReal.ofReal (‖z E U‖ * weight U)) ≤ ENNReal.ofReal (cost E) * trees :=
    balancedChoice_le_support C family colour b w e u v heven hgram position support k
      hsymm hb hw hpos hC weight hweight leg hleg0 external he hcover hleg E
      (Finset.mem_filter.mp hE).2
  have hcoeff (U : Finset (Fin (2*d))) :
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
          (family.insertion (firstTreeOriginalFastVectors colour b w + fun j => (0, e j)))) =
        ∑ E ∈ choices, z E U := by
    simpa only [choices, z, eq_comm] using
      firstTreeActualCoefficient_balanced_choices C family colour b w e U
  let a := ∏ i, ‖scalar i‖
  have ha : 0 ≤ a := Finset.prod_nonneg fun i _ => norm_nonneg _
  simp only [firstTreeCovarianceCumulant_smul_inputs, map_smul, norm_smul, norm_prod, hcoeff]
  calc
    _ ≤ ∑ U, ∑ E ∈ choices, ENNReal.ofReal (a * (‖z E U‖ * weight U)) := by
      apply Finset.sum_le_sum
      intro U _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun E _ =>
        mul_nonneg ha (mul_nonneg (norm_nonneg _) (hweight U))), ← Finset.mul_sum, ← Finset.sum_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hweight U)) ha
    _ = ENNReal.ofReal a * ∑ E ∈ choices, ∑ U, ENNReal.ofReal (‖z E U‖ * weight U) := by
      simp_rw [ENNReal.ofReal_mul ha, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ENNReal.ofReal a * ∑ E ∈ choices, ENNReal.ofReal (cost E) * trees :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E h => hE E h) bot_le
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun E _ => hcost E),
        ← mul_assoc, ← ENNReal.ofReal_mul ha]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ ha
      simpa only [cost, fast, add_comm] using
        firstTreeRestrictedChoiceSum_le fast external hf he choices

end TiltedIsing.Impl.RG
