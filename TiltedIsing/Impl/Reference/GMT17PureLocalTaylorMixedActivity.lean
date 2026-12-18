-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatial
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse
import Mathlib.Tactic

/-! # Rooted BBF estimates with different incoming activities -/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d : ℕ}

/-- The rooted spatial bound on the positive tuple envelope before the
signed mixed coefficient is summed. -/
theorem pinned_siteMixedLogTupleMass_spatial_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (r : ℕ) (W : Fin (r+1) → Algebra d)
    (hWeven : ∀ i U, (monomialBasis d).repr (W i) U ≠ 0 → Even U.card)
    (sw : Finset (Fin (2 * d)) → ℝ≥0∞) (ω : Fin (2 * d) → Fin (2 * d) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2 * d)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (hglue : ∀ (τ : Fin (r + 1) → Finset (Fin (2 * d)))
      (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2 * d)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * ω g g') ≤ G)
    (b : Finset (Fin (2*d)) → ℝ≥0∞) (A : Fin (r+1) → ℝ≥0∞)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2*d)) // g ∈ S},
      b S.1 * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (hb : ∀ i S, ENNReal.ofReal (‖(monomialBasis d).repr (W i) S‖ *
        (lam + max 1 γ) ^ S.card) * sw S ≤ A i * b S)
    (g : Fin (2*d)) :
    ((r+1).factorial : ℝ≥0∞)⁻¹ * ∑ τ : Fin (r+1) → Finset (Fin (2*d)),
      ∑ V : Finset (Fin (2*d)),
        ENNReal.ofReal (‖∏ i, (monomialBasis d).repr (W i) (τ i)‖ *
          ‖(monomialBasis d).coord V (gaussianCovarianceJointCumulant C
            (fun i => diagSub d (monomialBasis d (τ i))))‖ *
          (if g ∈ V then lam ^ V.card else 0)) * sw V ≤
      (∏ i, A i) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  classical
  have hl : 0 ≤ lam + max 1 γ := by have := le_max_left 1 γ; linarith
  let w := fun i => (monomialBasis d).repr (W i)
  let bW := fun i (S : Finset (Fin (2*d))) =>
    ENNReal.ofReal (‖w i S‖ * (lam + max 1 γ) ^ S.card) * sw S
  set wt : Finset (Fin (2 * d)) → ℝ := fun V => if g ∈ V then lam ^ V.card else 0 with hwt
  have hwt0 : ∀ V, 0 ≤ wt V := fun V => by
    simp only [hwt]; split_ifs
    · exact pow_nonneg (by linarith) _
    · exact le_rfl
  set κ : (Fin (r + 1) → Finset (Fin (2 * d))) → Algebra d := fun τ =>
    gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (τ i))) with hκ_def
  set trees : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g' * ω g g')
        (τ (firstTreeLabelledParent T j)) (τ j.succ) with htrees_def
  set f : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ V : Finset (Fin (2 * d)),
      ENNReal.ofReal (‖∏ i, w i (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V
    with hf_def
  have hzero : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)), ¬ (∀ i, Even (τ i).card) →
      ∏ i, w i (τ i) = 0 := by
    intro τ hτ
    push Not at hτ
    obtain ⟨i, hi⟩ := hτ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun h => hi (hWeven i _ h))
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
  let swap (i : Fin (r+1)) := Equiv.swap (0 : Fin (r+1)) i
  let f' i τ := ∑ V : Finset (Fin (2*d)),
    ENNReal.ofReal (‖∏ j, w (swap i j) (τ j)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V
  have h3 (i : Fin (r+1)) :
      (∑ τ : Fin (r+1) → Finset (Fin (2*d)), if g ∈ τ i then f τ else 0) =
       ∑ τ, if g ∈ τ 0 then f' i τ else 0 := by
    refine Fintype.sum_equiv (((swap i).arrowCongr (Equiv.refl _))) _ _ fun τ => ?_
    have he : ((swap i).arrowCongr (Equiv.refl (Finset (Fin (2*d))))) τ = τ ∘ swap i := by
      funext j
      simp [swap, Equiv.arrowCongr_apply, Equiv.symm_swap]
    rw [he]
    have hswap : swap i 0 = i := Equiv.swap_apply_left _ _
    simp only [Function.comp_apply, hswap]
    by_cases hev : ∀ j, Even (τ j).card
    · have hk : κ (τ ∘ swap i) = κ τ := cumulant_tuple_comp_perm C τ hev (swap i)
      have hw : (∏ j, w (swap i j) (τ (swap i j))) = ∏ j, w j (τ j) :=
        Equiv.prod_comp (swap i) (fun j => w j (τ j))
      simp only [f', hf_def, hk, Function.comp_apply, hw]
    · have hzero' : (∏ j, w (swap i j) (τ (swap i j))) = 0 :=
        Equiv.prod_comp (swap i) (fun j => w j (τ j)) |>.trans (hzero τ hev)
      simp only [hf_def, f', Function.comp_apply, hzero τ hev, hzero', norm_zero, zero_mul,
        ENNReal.ofReal_zero, Finset.sum_const_zero]
  -- (4) the spatially weighted pinned tuple bound at the root
  have h4 (i : Fin (r+1)) (τ : Fin (r+1) → Finset (Fin (2*d))) :
      (if g ∈ τ 0 then f' i τ else 0) ≤
        (∏ j, A j) * ((if g ∈ τ 0 then ∏ j, b (τ j) else 0) * trees τ) := by
    by_cases hg0 : g ∈ τ 0
    · simp only [hg0, ↓reduceIte]
      by_cases hev : ∀ j, Even (τ j).card
      · have hp := sum_coord_cumulant_tuple_pinned_spatial_le C u v hgram hu hv τ hev g hlam
          le_rfl sw ω hmono (hglue τ)
        simp only [ite_self] at hp
        have hwt' : ∀ V, (if g ∈ V then lam * lam ^ (V.card - 1) else 0) = wt V := by
          intro V
          simp only [hwt]
          split_ifs with hV
          · rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨g, hV⟩)]
          · rfl
        simp only [hwt'] at hp
        have hsplit : ∀ V : Finset (Fin (2 * d)),
            ENNReal.ofReal (‖∏ j, w (swap i j) (τ j)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V =
              ENNReal.ofReal ‖∏ j, w (swap i j) (τ j)‖ *
                (ENNReal.ofReal (‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V) := fun V => by
          rw [mul_assoc ‖∏ j, w (swap i j) (τ j)‖, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
        unfold f'
        simp only [hsplit]
        rw [← Finset.mul_sum]
        have hP : (∏ j, ENNReal.ofReal (‖w (swap i j) (τ j)‖ * (lam + max 1 γ) ^ (τ j).card)) =
            ENNReal.ofReal ‖∏ j, w (swap i j) (τ j)‖ *
              ENNReal.ofReal (∏ _o : Fin (∑ i, (τ i).card), (lam + max 1 γ)) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (norm_nonneg _)
              (pow_nonneg hl _))]
          congr 1
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, norm_prod]
        have hb' : (∏ j, bW (swap i j) (τ j)) =
            (∏ j, ENNReal.ofReal (‖w (swap i j) (τ j)‖ * (lam + max 1 γ) ^ (τ j).card)) *
              ∏ j, sw (τ j) := by simp only [bW, Finset.prod_mul_distrib]
        calc _ ≤ ENNReal.ofReal ‖∏ j, w (swap i j) (τ j)‖ *
              (ENNReal.ofReal (∏ _o : Fin (∑ i, (τ i).card), (lam + max 1 γ)) *
                (∏ i, sw (τ i)) * trees τ) :=
              mul_le_mul' le_rfl hp
          _ = (∏ j, bW (swap i j) (τ j)) * trees τ := by rw [hb', hP]; ring
          _ ≤ _ := by
            rw [← Equiv.prod_comp (swap i) A, ← mul_assoc, ← Finset.prod_mul_distrib]
            exact mul_le_mul' (Finset.prod_le_prod' fun j _ => hb (swap i j) (τ j)) le_rfl
      · have hz : (∏ j, w (swap i j) (τ j)) = 0 := by
          push Not at hev
          obtain ⟨j, hj⟩ := hev
          exact Finset.prod_eq_zero (Finset.mem_univ j)
            (by_contra fun h => hj (hWeven _ _ h))
        simp only [f', hz, norm_zero, zero_mul, ENNReal.ofReal_zero, Finset.sum_const_zero, zero_le]
    · simp [hg0]
  let B := (r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r)
  have hr (i : Fin (r+1)) : (∑ τ, if g ∈ τ i then f τ else 0) ≤ (∏ j, A j) * B := by
    rw [h3 i]
    refine (Finset.sum_le_sum fun τ _ => h4 i τ).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul' le_rfl (rootSum_le _ b ha hrow hδ g)
  have hsum : (∑ τ, f τ) ≤ ((r+1).factorial : ℝ≥0∞) *
      ((∏ j, A j) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r)) := by
    calc
      _ ≤ ∑ τ, ∑ i, if g ∈ τ i then f τ else 0 :=
        Finset.sum_le_sum fun τ _ => h2 τ
      _ ≤ ∑ _i : Fin (r+1), (∏ j, A j) * B := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun i _ => hr i
      _ = _ := by
        simp only [B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.factorial_succ, Nat.cast_mul]
        ac_rfl
  refine (mul_le_mul' le_rfl hsum).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- The rooted spatial bound for a mixed coefficient keeps one separate
activity multiplier per incoming vertex. The perturbative factorial
cancels the rooted vertex count and the labelled tree factorial. -/
theorem pinned_siteMixedLogCoefficient_spatial_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (r : ℕ) (W : Fin (r+1) → Algebra d)
    (hWeven : ∀ i U, (monomialBasis d).repr (W i) U ≠ 0 → Even U.card)
    (sw : Finset (Fin (2 * d)) → ℝ≥0∞) (ω : Fin (2 * d) → Fin (2 * d) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2 * d)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (hglue : ∀ (τ : Fin (r + 1) → Finset (Fin (2 * d)))
      (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2 * d)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * ω g g') ≤ G)
    (b : Finset (Fin (2*d)) → ℝ≥0∞) (A : Fin (r+1) → ℝ≥0∞)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2*d)) // g ∈ S},
      b S.1 * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (hb : ∀ i S, ENNReal.ofReal (‖(monomialBasis d).repr (W i) S‖ *
        (lam + max 1 γ) ^ S.card) * sw S ≤ A i * b S)
    (g : Fin (2*d)) :
    ∑ V : Finset (Fin (2*d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (siteMixedLogCoefficient C W)‖ * (if g ∈ V then lam ^ V.card else 0)) * sw V ≤
      (∏ i, A i) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  classical
  let w := fun i => (monomialBasis d).repr (W i)
  set wt : Finset (Fin (2 * d)) → ℝ := fun V => if g ∈ V then lam ^ V.card else 0 with hwt
  have hwt0 : ∀ V, 0 ≤ wt V := fun V => by
    simp only [hwt]; split_ifs
    · exact pow_nonneg (by linarith) _
    · exact le_rfl
  set κ : (Fin (r + 1) → Finset (Fin (2 * d))) → Algebra d := fun τ =>
    gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (τ i))) with hκ_def
  set f : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ V : Finset (Fin (2 * d)),
      ENNReal.ofReal (‖∏ i, w i (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V
    with hf_def
  have h1 : ∑ V : Finset (Fin (2*d)), ENNReal.ofReal
      (‖(monomialBasis d).coord V (siteMixedLogCoefficient C W)‖ * wt V) * sw V ≤
      ((r+1).factorial : ℝ≥0∞)⁻¹ * ∑ τ, f τ := by
    rw [siteMixedLogCoefficient_eq_sum, hf_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (r+1) → Finset (Fin (2*d)))))]
    refine Finset.sum_le_sum fun V _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul' ?_ le_rfl
    have hfactor : ∀ τ : Fin (r+1) → Finset (Fin (2*d)),
        ‖(monomialBasis d).coord V (siteMixedLogCoefficient C
          (fun i => monomialBasis d (τ i)))‖ =
        ((r+1).factorial : ℝ)⁻¹ * ‖(monomialBasis d).coord V (κ τ)‖ := by
      intro τ
      simp [siteMixedLogCoefficient, hκ_def, norm_smul, norm_inv]
    rw [map_sum]
    refine (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hwt0 V))).trans ?_
    simp only [map_smul, norm_smul, hfactor]
    rw [show (∑ τ, ‖∏ i, w i (τ i)‖ *
        (((r+1).factorial : ℝ)⁻¹ * ‖(monomialBasis d).coord V (κ τ)‖)) * wt V =
        ((r+1).factorial : ℝ)⁻¹ * ∑ τ, ‖∏ i, w i (τ i)‖ *
          ‖(monomialBasis d).coord V (κ τ)‖ * wt V by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact h1.trans (pinned_siteMixedLogTupleMass_spatial_le C u v hgram hu hv r W hWeven
    sw ω hmono hglue hlam ha hrow b A hδ hb g)

end TiltedIsing.Impl.Reference.SiteCluster
