-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatial
import Mathlib.Tactic

/-! # Anchored connected mass of the full vertex union

In a fixed-order period comparison the omitted vertices can be far
from the anchor even when all surviving external fields are near it.
Keep the diameter weight of the union inside the absolute tuple sum,
before summing the signed cumulants over input placements.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The rooted absolute tuple expansion is bounded with a spatial weight
on the union of all input supports, including contracted fields. -/
theorem pinned_cumulant_tuple_union_mass_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card) (r : ℕ)
    (sw : Finset (Fin (2 * d)) → ℝ≥0∞) (ω : Fin (2 * d) → Fin (2 * d) → ℝ≥0∞)
    (hglue : ∀ (τ : Fin (r + 1) → Finset (Fin (2 * d)))
      (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2 * d)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * ω g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * (lam + max 1 γ) ^ S.1.card) * sw S.1 *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ) (g : Fin (2 * d)) :
    (∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
      ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal
        (‖∏ i, (monomialBasis d).repr W (τ i)‖ *
          ‖(monomialBasis d).coord V (gaussianCovarianceJointCumulant C
            (fun i => diagSub d (monomialBasis d (τ i))))‖ *
          (if g ∈ V then lam ^ V.card else 0)) * sw (Finset.univ.biUnion τ)) ≤
      ((r + 1).factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  classical
  have hl : 0 ≤ lam + max 1 γ := by have := le_max_left 1 γ; linarith
  set w := (monomialBasis d).repr W with hw_def
  set wt : Finset (Fin (2 * d)) → ℝ := fun V => if g ∈ V then lam ^ V.card else 0 with hwt
  set b : Finset (Fin (2 * d)) → ℝ≥0∞ := fun S =>
    ENNReal.ofReal (‖w S‖ * (lam + max 1 γ) ^ S.card) * sw S with hb_def
  set κ : (Fin (r + 1) → Finset (Fin (2 * d))) → Algebra d := fun τ =>
    gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (τ i))) with hκ_def
  set trees : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g' * ω g g')
        (τ (firstTreeLabelledParent T j)) (τ j.succ) with htrees_def
  set f : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ V : Finset (Fin (2 * d)),
      ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw (Finset.univ.biUnion τ)
    with hf_def
  have hzero : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)), ¬ (∀ i, Even (τ i).card) →
      ∏ i, w (τ i) = 0 := by
    intro τ hτ
    push Not at hτ
    obtain ⟨i, hi⟩ := hτ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun h => hi (hWeven _ h))
  -- (2) only tuples meeting `g` contribute
  have h2 : ∀ τ, f τ ≤ ∑ i, (if g ∈ τ i then f τ else 0) := by
    intro τ
    by_cases hg : ∃ i, g ∈ τ i
    · obtain ⟨i, hi⟩ := hg
      calc f τ = (if g ∈ τ i then f τ else 0) := by simp only [hi, ↓reduceIte]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if g ∈ τ i then f τ else 0)
            (fun _ _ => by positivity) (Finset.mem_univ i)
    · push Not at hg
      have hf0 : f τ = 0 := by
        rw [hf_def]
        refine Finset.sum_eq_zero fun V _ => ?_
        by_cases hev : ∀ i, Even (τ i).card
        · by_cases hV : g ∈ V
          · rw [coord_cumulant_eq_zero_of_not_mem C u v hgram hu hv τ hev hg hV]
            simp
          · simp [hwt, hV]
        · simp [hzero τ hev]
      rw [hf0]
      positivity
  -- (3) symmetry: every vertex may be taken as the root
  have h3 : ∀ i, ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), (if g ∈ τ i then f τ else 0) =
      ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), (if g ∈ τ 0 then f τ else 0) := by
    intro i
    have hfp : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        f (τ ∘ Equiv.swap 0 i) = f τ := by
      intro τ
      by_cases hev : ∀ j, Even (τ j).card
      · have hκ : κ (τ ∘ Equiv.swap 0 i) = κ τ :=
          cumulant_tuple_comp_perm C τ hev (Equiv.swap 0 i)
        have hw : ∏ j, w ((τ ∘ Equiv.swap 0 i) j) = ∏ j, w (τ j) :=
          Equiv.prod_comp (Equiv.swap (0 : Fin (r + 1)) i) (fun j => w (τ j))
        have hUnion : Finset.univ.biUnion (τ ∘ Equiv.swap 0 i) = Finset.univ.biUnion τ := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
          exact (Equiv.swap (0 : Fin (r + 1)) i).exists_congr_right (q := fun j => x ∈ τ j)
        simp only [hf_def, hκ, hw, hUnion]
      · have hev' : ¬ ∀ j, Even ((τ ∘ Equiv.swap 0 i) j).card := fun h =>
          hev fun j => by simpa using h (Equiv.swap 0 i j)
        simp only [hf_def, hzero τ hev, hzero _ hev', norm_zero, zero_mul, ENNReal.ofReal_zero]
    refine Fintype.sum_equiv ((Equiv.swap 0 i).arrowCongr (Equiv.refl _)) _ _ fun τ => ?_
    have he : (Equiv.swap (0 : Fin (r + 1)) i).arrowCongr (Equiv.refl (Finset (Fin (2 * d)))) τ =
        τ ∘ Equiv.swap 0 i := by
      funext j
      simp [Equiv.arrowCongr_apply, Equiv.symm_swap]
    rw [he, hfp]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
  -- (4) the spatially weighted pinned tuple bound at the root
  have h4 : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)),
      (if g ∈ τ 0 then f τ else 0) ≤ (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ := by
    intro τ
    by_cases hg0 : g ∈ τ 0
    · simp only [hg0, ↓reduceIte]
      by_cases hev : ∀ j, Even (τ j).card
      · have hp := sum_coord_cumulant_tuple_pinned_le C u v hgram hu hv τ hev g hlam
          (Lam := lam) le_rfl
        simp only [ite_self] at hp
        have htree := treeSum_mul_le_of_glue τ (fun g g' => 2 * genKernel C g g') ω
          (sw (Finset.univ.biUnion τ)) (∏ i, sw (τ i)) (hglue τ)
        have hwt' : ∀ V, (if g ∈ V then lam * lam ^ (V.card - 1) else 0) = wt V := by
          intro V
          simp only [hwt]
          split_ifs with hV
          · rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨g, hV⟩)]
          · rfl
        simp only [hwt'] at hp
        have hsplit : ∀ V : Finset (Fin (2 * d)),
            ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw (Finset.univ.biUnion τ) =
              ENNReal.ofReal ‖∏ i, w (τ i)‖ *
                (ENNReal.ofReal (‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw (Finset.univ.biUnion τ)) := fun V => by
          rw [mul_assoc ‖∏ i, w (τ i)‖, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
        rw [hf_def]
        simp only [hsplit]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        have hP : (∏ i, ENNReal.ofReal (‖w (τ i)‖ * (lam + max 1 γ) ^ (τ i).card)) =
            ENNReal.ofReal ‖∏ i, w (τ i)‖ *
              ENNReal.ofReal (∏ _o : Fin (∑ i, (τ i).card), (lam + max 1 γ)) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (norm_nonneg _)
              (pow_nonneg hl _))]
          congr 1
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, norm_prod]
        have hb' : (∏ i, b (τ i)) =
            (∏ i, ENNReal.ofReal (‖w (τ i)‖ * (lam + max 1 γ) ^ (τ i).card)) *
              ∏ i, sw (τ i) := by
          simp only [hb_def, Finset.prod_mul_distrib]
        let a := ENNReal.ofReal (∏ _o : Fin (∑ i, (τ i).card), (lam + max 1 γ))
        let p : ℝ≥0∞ := ENNReal.ofReal ‖∏ i, w (τ i)‖
        let t := ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
            (τ (firstTreeLabelledParent T j)) (τ j.succ)
        let m := sw (Finset.univ.biUnion τ)
        let b' := ∏ i, sw (τ i)
        calc _ ≤ p * ((a * t) * m) := mul_le_mul' le_rfl (mul_le_mul' hp le_rfl)
          _ = p * (a * (m * t)) := by ring
          _ ≤ p * (a * (b' * trees τ)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl htree)
          _ = ENNReal.ofReal ‖∏ i, w (τ i)‖ *
              (ENNReal.ofReal (∏ _o : Fin (∑ i, (τ i).card), (lam + max 1 γ)) *
                (∏ i, sw (τ i)) * trees τ) := by dsimp only [p, a, b']; ring
          _ = (∏ i, b (τ i)) * trees τ := by
            rw [hb', hP]
            ring
      · have : f τ = 0 := by
          rw [hf_def]
          simp [hzero τ hev]
        rw [this]
        positivity
    · simp only [hg0, ↓reduceIte, zero_mul, le_refl]
  calc ∑ τ, f τ ≤ ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), ∑ i, (if g ∈ τ i then f τ else 0) :=
        Finset.sum_le_sum fun τ _ => h2 τ
    _ = ∑ i : Fin (r + 1), ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        (if g ∈ τ 0 then f τ else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => h3 i
    _ ≤ ∑ _i : Fin (r + 1), ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => h4 τ
    _ ≤ ∑ _i : Fin (r + 1), (r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) :=
        Finset.sum_le_sum fun i _ =>
          rootSum_le (fun g g' => 2 * genKernel C g g' * ω g g') b ha hrow hδ g
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        norm_cast

end TiltedIsing.Impl.Reference.SiteCluster
