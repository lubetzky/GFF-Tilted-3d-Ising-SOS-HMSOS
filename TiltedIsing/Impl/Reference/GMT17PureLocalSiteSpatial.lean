-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
public import TiltedIsing.Impl.RG.ReferenceUVSteinerTreeRank
public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
import Mathlib.Tactic

/-!
# The spatially weighted tree bound (construction lemma, step N4, first part)

The
localization remainder `R = 1 − 𝓛` gains a factor `2^{-θ}` only through spatial moments of the
kernels (GMT20 §6.4.1, arXiv:1904.07526; tex Lemma 5.22 [`lem:reference-history-derivatives`]): `Σ_y |W(x, y)| |x − y|^p` for the relevant parts. The BBF/Gram engine
(`RG.firstTreeAllChoices_weighted_support_bound`) accepts only output weights that factor over the
external legs, with a tree-independent prefactor. This file supplies the TREE-DEPENDENT weight.

The mechanism is the standard one of the tree expansion (GMT17 §6.1, arXiv:1406.7710;
BM04 §2, arXiv:cond-mat/0303319; the spatial weights are those of GMT20 (6.62)–(6.64)): a spanning
tree `T` of the BBF formula, together with the endpoints `x_ℓ ∈ supp(parent)`, `y_ℓ ∈ supp(child)`
of its lines, connects the input supports; a weight `w` that is submultiplicative under this
gluing, `w(∪ supp_i) ≤ Π_i w(supp_i) Π_ℓ ω(x_ℓ, y_ℓ)`, is then absorbed into the tree-line kernel:
`k ↦ k·ω`. The per-tree statement of the engine already sums over the endpoints
independently, so the absorption is an exact expansion of `Π_ℓ Σ_{x_ℓ, y_ℓ}` into a sum over
endpoint choices (`treeTerm_mul_le_of_glue`); no step of the engine needs to be reopened. The
output weight is then bounded uniformly by the weight of the union of the input supports, since
every output monomial with nonzero coefficient lies in that union
(`coord_cumulant_subset_of_ne_zero`).

## Statement (all helpers; no source statement is claimed here)

* `treeTerm_mul_le_of_glue`, `treeSum_mul_le_of_glue` (PROVEN): for supports `τ_i`, kernels
 `k, ω ≥ 0` and `M ≤ A Π_ℓ ω(x_ℓ, y_ℓ)` for every tree and endpoint choice:
 `M · Σ_T Π_ℓ Σ_{x,y} k ≤ A · Σ_T Π_ℓ Σ_{x,y} k ω`.
* `firstTreeRoleCoefficient_mul_weight_le_supportProducts` (PROVEN): the generalization of the
 `RG.firstTreeRoleCoefficient_le_supportProducts` (FirstTreesRoleSupport.lean) with a
 tree-dependent weight; same premises plus the gluing premise on `Wt`.
* `labelledTree_steinerWeight_le` (PROVEN): Steiner gluing along a labelled Wick spanning tree:
 `w_κ(∪ X_i) ≤ Π_i w_κ(X_i) Π_j ω_κ(a_j, b_j)` with `w_κ = (1 + diam)² e^{2κ·steiner}` and
 `ω_κ(a, b) = (1 + dist)² e^{2κ√dist}` (`RG.referenceUV_steinerWeight`), for `a_j` in the parent
 support and `b_j` in the child support; from `RG.referenceUV_steinerWeight_tree_of_rank` with the
 graph distance to the root as the rank.
* `coord_cumulant_subset_of_ne_zero` (PROVEN): an output monomial with nonzero coefficient lies in
 the union of the input monomials.
* `sum_coord_cumulant_tuple_pinned_spatial_le` (PROVEN): the pinned tuple bound of
 `sum_coord_cumulant_tuple_pinned_le` with an extra output weight `sw(V)`, at the cost of
 `Π_i sw(U_i)` and the tree-line kernel `2 genKernel · ω`. Premises: `sw` monotone on nonempty
 sets, the gluing premise for the tuple.
* `pinned_coord_cumulant_spatial_le` (PROVEN; premises: those of `pinned_coord_cumulant_le` with
 the row bound for `2 genKernel · ω`, the rooted activity with the extra factor `sw(S)`, `sw`
 monotone on nonempty sets, gluing for every tuple): for every generator `g`,
 `Σ_{V ∋ g} |coord_V κ_{r+1}(W)| λ^{|V|} sw(V) ≤ (r+1)! · δ (4Gδ/a)^r`. Constants: those of
 `pinned_coord_cumulant_le`, independent of the number of sites `d`.
* `pinned_coord_cumulant_steiner_le` (PROVEN): the instance `sw(S) = w_κ(pos(S))`,
 `ω(g, g') = ω_κ(pos g, pos g')` for positions `pos` in any pseudo-metric space (`κ ≥ 0`). With
 `κ = 0` this is the polynomial weight `(1 + diam)²` that carries the first and second spatial
 moments needed by the R-gain; the scale of lengths is the choice of the metric.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-! ### Absorbing a tree-dependent weight into the tree lines -/

/-- **Endpoint expansion of one tree term** (PROVEN): a weight bounded by `A Π_ℓ ω(x_ℓ, y_ℓ)` for
every endpoint choice is absorbed into the tree-line kernel. -/
theorem treeTerm_mul_le_of_glue {X : Type*} {r : ℕ}
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (τ : Fin (r + 1) → Finset X) (k ω : X → X → ℝ≥0∞) (M A : ℝ≥0∞)
    (hM : ∀ x y : Fin r → X, (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
      (∀ j, y j ∈ τ j.succ) → M ≤ A * ∏ j, ω (x j) (y j)) :
    M * ∏ j : Fin r, firstTreeSupportEdge k (τ (firstTreeLabelledParent T j)) (τ j.succ) ≤
      A * ∏ j : Fin r, firstTreeSupportEdge (fun x y => k x y * ω x y)
        (τ (firstTreeLabelledParent T j)) (τ j.succ) := by
  classical
  have hexp : ∀ F : X → X → ℝ≥0∞, ∏ j : Fin r, firstTreeSupportEdge F
      (τ (firstTreeLabelledParent T j)) (τ j.succ) =
      ∑ p ∈ Fintype.piFinset (fun j : Fin r => τ (firstTreeLabelledParent T j) ×ˢ τ j.succ),
        ∏ j, F (p j).1 (p j).2 := by
    intro F
    rw [← Finset.prod_univ_sum (fun j : Fin r => τ (firstTreeLabelledParent T j) ×ˢ τ j.succ)
      (fun _ p => F p.1 p.2)]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold firstTreeSupportEdge
    rw [Finset.sum_product]
  rw [hexp, hexp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Fintype.mem_piFinset] at hp
  have hx : ∀ j, (p j).1 ∈ τ (firstTreeLabelledParent T j) := fun j =>
    (Finset.mem_product.mp (hp j)).1
  have hy : ∀ j, (p j).2 ∈ τ j.succ := fun j => (Finset.mem_product.mp (hp j)).2
  calc M * ∏ j, k (p j).1 (p j).2 ≤ (A * ∏ j, ω (p j).1 (p j).2) * ∏ j, k (p j).1 (p j).2 :=
        mul_le_mul' (hM _ _ hx hy) le_rfl
    _ = A * ∏ j, (k (p j).1 (p j).2 * ω (p j).1 (p j).2) := by
        rw [Finset.prod_mul_distrib, mul_assoc, mul_comm (∏ j, ω _ _)]

/-- **Tree-dependent weight in the tree sum** (PROVEN). -/
theorem treeSum_mul_le_of_glue {X : Type*} {r : ℕ} (τ : Fin (r + 1) → Finset X)
    (k ω : X → X → ℝ≥0∞) (M A : ℝ≥0∞)
    (hM : ∀ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∀ x y : Fin r → X, (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) → M ≤ A * ∏ j, ω (x j) (y j)) :
    M * ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge k (τ (firstTreeLabelledParent T j)) (τ j.succ) ≤
      A * ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => k x y * ω x y)
          (τ (firstTreeLabelledParent T j)) (τ j.succ) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun T _ => treeTerm_mul_le_of_glue T τ k ω M A (hM T)

/-- **Spatially weighted BBF/Gram bound for one balanced role choice** (PROVEN): the `RG.firstTreeRoleCoefficient_le_supportProducts` with a tree-dependent output weight `Wt`,
absorbed into the tree lines by the gluing premise `hglue`. -/
theorem firstTreeRoleCoefficient_mul_weight_le_supportProducts {N r m d : ℕ} {X : Type*}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) (u v : Fin N → CorrectGramSpace)
    (heven : ∀ i, Even (a.words i).length)
    (hgram : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      C (b i) (w j) = ⟪u i, v j⟫_ℂ)
    (U : Finset (Fin (2 * d)))
    (position : Fin N → X) (support : Fin (r + 1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun i => (a.owner i, position i)) {i | role i = .fastBlack})
    (hw : Set.InjOn (fun i => (a.owner i, position i)) {i | role i = .fastWhite})
    (hpos : ∀ i, position i ∈ support (a.owner i))
    (hC : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (position i) (position j))
    (ω : X → X → ℝ≥0∞) (Wt A : ℝ≥0∞)
    (hglue : ∀ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∀ x y : Fin r → X, (∀ j, x j ∈ support (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ support j.succ) → Wt ≤ A * ∏ j, ω (x j) (y j)) :
    ENNReal.ofReal ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant C (a.insertion (firstTreeRoleVectors role b w e)))‖ * Wt ≤
      ENNReal.ofReal (firstTreeRoleExternalCost role h a e u v U) * A *
      ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y * ω x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  have hbnd := firstTreeRoleCoefficient_le_supportProducts role h C a b w e u v heven hgram U
    position support k hsymm hb hw hpos hC
  have htree := treeSum_mul_le_of_glue support (fun x y => 2 * k x y) ω Wt A hglue
  calc _ ≤ (ENNReal.ofReal (firstTreeRoleExternalCost role h a e u v U) *
        ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ)) * Wt :=
        mul_le_mul' hbnd le_rfl
    _ = ENNReal.ofReal (firstTreeRoleExternalCost role h a e u v U) *
        (Wt * ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ)) := by ring
    _ ≤ ENNReal.ofReal (firstTreeRoleExternalCost role h a e u v U) *
        (A * ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y * ω x y)
            (support (firstTreeLabelledParent T j)) (support j.succ)) :=
        mul_le_mul' le_rfl htree
    _ = _ := by ring

/-! ### Steiner gluing along a labelled Wick tree -/

/-- **Steiner gluing along a labelled Wick spanning tree** (PROVEN). -/
theorem labelledTree_steinerWeight_le {G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (κ : ℝ) (hκ : 0 ≤ κ) {r : ℕ}
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (Xs : Fin (r + 1) → Finset G) (a b : Fin r → G)
    (ha : ∀ j, a j ∈ Xs (firstTreeLabelledParent T j)) (hb : ∀ j, b j ∈ Xs j.succ) :
    referenceUV_steinerWeight κ (Finset.univ.biUnion Xs) ≤
      (∏ i, referenceUV_steinerWeight κ (Xs i)) *
        ∏ j, referenceUV_steinerEdgeWeight κ (a j) (b j) := by
  have hconn : (firstTreeWickGraph T.val).Connected :=
    (wickSpanningTrees_isTree T.property).connected
  let rank : Fin (r + 1) → ℕ := fun i => (firstTreeWickGraph T.val).dist 0 i
  let e : Fin r ≃ {i : Fin (r + 1) // i ≠ 0} :=
    { toFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun i => i.1.pred i.2
      left_inv := fun j => by simp
      right_inv := fun i => Subtype.ext (by simp) }
  have hsucc : ∀ i : {i : Fin (r + 1) // i ≠ 0}, (e.symm i).succ = i.1 := fun i => by
    simp [e]
  have h := referenceUV_steinerWeight_tree_of_rank κ hκ (0 : Fin (r + 1)) rank
    (fun i hi => by
      simp only [rank, SimpleGraph.dist_self]
      exact hconn.pos_dist_of_ne (Ne.symm hi))
    (fun i => firstTreeLabelledParent T (e.symm i))
    (fun i => by
      have hs := (firstTreeLabelledParent_spec T (e.symm i)).2
      rw [hsucc i] at hs
      simp only [rank]
      omega)
    Xs (fun i => a (e.symm i)) (fun i => b (e.symm i)) (fun i => ha _)
    (fun i => by have := hb (e.symm i); rwa [hsucc i] at this)
  rw [← Equiv.prod_comp e] at h
  simpa only [Equiv.symm_apply_apply] using h

/-! ### The spatially weighted site cluster bound -/

variable {d : ℕ}

/-- **Output support** (PROVEN): an output monomial with nonzero coefficient lies in the union of
the input monomials. -/
theorem coord_cumulant_subset_of_ne_zero {r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (U : Fin (r + 1) → Finset (Fin (2 * d))) (heven : ∀ i, Even (U i).card)
    {V : Finset (Fin (2 * d))}
    (hV : (monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i)))) ≠ 0) :
    V ⊆ Finset.univ.biUnion U := by
  intro h hh
  by_contra hn
  exact hV (coord_cumulant_eq_zero_of_not_mem C u v hgram hu hv U heven
    (fun i hi => hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)) hh)

/-- **Spatially weighted pinned BBF/Gram bound for one tuple** (PROVEN). -/
theorem sum_coord_cumulant_tuple_pinned_spatial_le {r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (U : Fin (r + 1) → Finset (Fin (2 * d))) (heven : ∀ i, Even (U i).card) (g : Fin (2 * d))
    {lam Lam : ℝ} (hlam : 1 ≤ lam) (hLam : lam ≤ Lam)
    (sw : Finset (Fin (2 * d)) → ℝ≥0∞) (ω : Fin (2 * d) → Fin (2 * d) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2 * d)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (hglue : ∀ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∀ x y : Fin r → Fin (2 * d), (∀ j, x j ∈ U (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ U j.succ) →
          sw (Finset.univ.biUnion U) ≤ (∏ i, sw (U i)) * ∏ j, ω (x j) (y j)) :
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))))‖ *
        (if g ∈ V then Lam * lam ^ (V.card - 1) else 0)) * sw V ≤
    ENNReal.ofReal (∏ o, ((if tupleGen U o = g then Lam else lam) + max 1 γ)) *
      (∏ i, sw (U i)) *
      ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g' * ω g g')
          (U (firstTreeLabelledParent T j)) (U j.succ) := by
  set c : Finset (Fin (2 * d)) → ℂ := fun V => (monomialBasis d).coord V
    (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i)))) with hc
  set wt : Finset (Fin (2 * d)) → ℝ := fun V =>
    if g ∈ V then Lam * lam ^ (V.card - 1) else 0 with hwt
  have hp := sum_coord_cumulant_tuple_pinned_le C u v hgram hu hv U heven g hlam hLam
  have htree := treeSum_mul_le_of_glue U (fun g g' => 2 * genKernel C g g') ω
    (sw (Finset.univ.biUnion U)) (∏ i, sw (U i)) hglue
  have hterm : ∀ V, ENNReal.ofReal (‖c V‖ * wt V) * sw V ≤
      ENNReal.ofReal (‖c V‖ * wt V) * sw (Finset.univ.biUnion U) := by
    intro V
    by_cases hcV : c V = 0
    · simp [hcV]
    by_cases hgV : g ∈ V
    · exact mul_le_mul' le_rfl (hmono V _ ⟨g, hgV⟩
        (coord_cumulant_subset_of_ne_zero C u v hgram hu hv U heven hcV))
    · simp [hwt, hgV]
  calc _ ≤ ∑ V : Finset (Fin (2 * d)),
        ENNReal.ofReal (‖c V‖ * wt V) * sw (Finset.univ.biUnion U) :=
        Finset.sum_le_sum fun V _ => hterm V
    _ = (∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖c V‖ * wt V)) *
        sw (Finset.univ.biUnion U) := (Finset.sum_mul _ _ _).symm
    _ ≤ (ENNReal.ofReal (∏ o, ((if tupleGen U o = g then Lam else lam) + max 1 γ)) *
        ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
            (U (firstTreeLabelledParent T j)) (U j.succ)) * sw (Finset.univ.biUnion U) :=
        mul_le_mul' hp le_rfl
    _ = ENNReal.ofReal (∏ o, ((if tupleGen U o = g then Lam else lam) + max 1 γ)) *
        (sw (Finset.univ.biUnion U) *
        ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
            (U (firstTreeLabelledParent T j)) (U j.succ)) := by ring
    _ ≤ ENNReal.ofReal (∏ o, ((if tupleGen U o = g then Lam else lam) + max 1 γ)) *
        ((∏ i, sw (U i)) *
        ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g' * ω g g')
            (U (firstTreeLabelledParent T j)) (U j.succ)) := mul_le_mul' le_rfl htree
    _ = _ := by ring

/-- **Spatially weighted rooted cluster bound** (PROVEN): `pinned_coord_cumulant_le` with the
extra output weight `sw(V)`, paid by `sw(S)` in the rooted input activity and by `ω` in the row
bound of the tree-line kernel. -/
theorem pinned_coord_cumulant_spatial_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card) (r : ℕ)
    (sw : Finset (Fin (2 * d)) → ℝ≥0∞) (ω : Fin (2 * d) → Fin (2 * d) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2 * d)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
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
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ *
        (if g ∈ V then lam ^ V.card else 0)) * sw V ≤
      ((r + 1).factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  classical
  have hl : 0 ≤ lam + max 1 γ := by have := le_max_left 1 γ; linarith
  set w := (monomialBasis d).repr W with hw_def
  set wt : Finset (Fin (2 * d)) → ℝ := fun V => if g ∈ V then lam ^ V.card else 0 with hwt
  have hwt0 : ∀ V, 0 ≤ wt V := fun V => by
    simp only [hwt]; split_ifs
    · exact pow_nonneg (by linarith) _
    · exact le_rfl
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
      ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V
    with hf_def
  have hzero : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)), ¬ (∀ i, Even (τ i).card) →
      ∏ i, w (τ i) = 0 := by
    intro τ hτ
    push Not at hτ
    obtain ⟨i, hi⟩ := hτ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun h => hi (hWeven _ h))
  -- (1) triangle inequality
  have h1 : ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ * wt V) * sw V ≤
      ∑ τ, f τ := by
    rw [cumulant_diagSub_eq_sum, hf_def]
    simp only
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun V _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by have := hwt0 V; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hwt0 V)
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_))
    rw [map_smul, smul_eq_mul, norm_mul]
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
        simp only [hf_def, hκ, hw]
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
            ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V =
              ENNReal.ofReal ‖∏ i, w (τ i)‖ *
                (ENNReal.ofReal (‖(monomialBasis d).coord V (κ τ)‖ * wt V) * sw V) := fun V => by
          rw [mul_assoc ‖∏ i, w (τ i)‖, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
        rw [hf_def]
        simp only [hsplit]
        rw [← Finset.mul_sum]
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
        calc _ ≤ ENNReal.ofReal ‖∏ i, w (τ i)‖ *
              (ENNReal.ofReal (∏ _o : Fin (∑ i, (τ i).card), (lam + max 1 γ)) *
                (∏ i, sw (τ i)) * trees τ) :=
              mul_le_mul' le_rfl hp
          _ = (∏ i, b (τ i)) * trees τ := by
            rw [hb', hP]
            ring
      · have : f τ = 0 := by
          rw [hf_def]
          simp [hzero τ hev]
        rw [this]
        positivity
    · simp only [hg0, ↓reduceIte, zero_mul, le_refl]
  calc _ ≤ ∑ τ, f τ := h1
    _ ≤ ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), ∑ i, (if g ∈ τ i then f τ else 0) :=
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

/-- **Steiner instance of the spatially weighted rooted cluster bound** (PROVEN): output weight
`w_κ(pos(V)) = (1 + diam pos(V))² e^{2κ·steiner(pos V)}`, tree-line kernel
`2 genKernel · ω_κ(pos g, pos g')`, for positions in any pseudo-metric space and `κ ≥ 0`. -/
theorem pinned_coord_cumulant_steiner_le {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    (pos : Fin (2 * d) → E) (κs : ℝ) (hκs : 0 ≤ κs) (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card) (r : ℕ)
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' *
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κs (pos g) (pos g'))) ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * (lam + max 1 γ) ^ S.1.card) *
        ENNReal.ofReal (referenceUV_steinerWeight κs (S.1.image pos)) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ) (g : Fin (2 * d)) :
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ *
        (if g ∈ V then lam ^ V.card else 0)) *
        ENNReal.ofReal (referenceUV_steinerWeight κs (V.image pos)) ≤
      ((r + 1).factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  classical
  have hnn : ∀ X : Finset E, 0 ≤ referenceUV_steinerWeight κs X := fun X => by
    unfold referenceUV_steinerWeight; positivity
  have hen : ∀ p q : E, 0 ≤ referenceUV_steinerEdgeWeight κs p q := fun p q => by
    unfold referenceUV_steinerEdgeWeight; positivity
  refine pinned_coord_cumulant_spatial_le C u v hgram hu hv W hWeven r
    (fun S => ENNReal.ofReal (referenceUV_steinerWeight κs (S.image pos)))
    (fun g g' => ENNReal.ofReal (referenceUV_steinerEdgeWeight κs (pos g) (pos g')))
    ?_ ?_ hlam ha hrow hδ g
  · intro V S hV hVS
    exact ENNReal.ofReal_le_ofReal (referenceUV_steinerWeight_mono κs hκs
      (Finset.Nonempty.image (Finset.Nonempty.mono hVS hV) pos)
      (Finset.image_subset_image hVS))
  · intro τ T x y hx hy
    have h := labelledTree_steinerWeight_le κs hκs T (fun i => (τ i).image pos)
      (fun j => pos (x j)) (fun j => pos (y j))
      (fun j => Finset.mem_image_of_mem pos (hx j)) (fun j => Finset.mem_image_of_mem pos (hy j))
    rw [Finset.biUnion_image]
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hnn _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn _),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => hen _ _)]

end TiltedIsing.Impl.Reference.SiteCluster
