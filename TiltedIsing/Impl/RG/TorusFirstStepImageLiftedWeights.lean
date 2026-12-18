-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Weights of marked images on the lifted tree 

Geometric input of the finite-size comparison of `lem:finite-size-source-kernels`, following
the source's own proof (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): "Lift the contraction tree, together with the
internal connecting trees of its endpoints, starting at a fixed root. Split each of the torus and plane sums at total tree length `λ_N/4` ... Their reserved spatial weights give
`e^{-c√(N s_j)}` by the path inequality below. ... every nonzero image has distance at least `3λ_N/4`."

We weight the ACTUAL lengths of the lifted lines. Every pattern `w` carries its finite set of
canonical sites `P w` (white and black, in mode coordinates) and its lift `Z w`; a line between
the patterns `u, v` at the relative image `η` has length at least the set distance
`dist(P u, P v; η) = min_{s ∈ P u, t ∈ P v} |s − t + η|` (`finsetPairDist`), which depends only on
the line image and not on the summed endpoint inside the pattern. The in-pattern hops between
the endpoints of consecutive lines are paid by the diameter `diam (P w)` (`finsetDiam`).

**Root paths (`wickSpanningTree_setRootPathBound`).** Walking from a site of `P u` up the
labelled parents to the root charges every tree line and every pattern AT MOST ONCE (one hop
per pattern on the path, not one per incident line — otherwise the tree degree would enter the
exponent). Two root paths give the factor `2` (`wickSpanningTree_setPathBound`).

**Cycle inequality (`torusFirstStep_liftedMarkedWeight_le`).** For a residual line between
`u` and `v` with a NONZERO period `γ`, the closest residual endpoints `s, t` and the tree
path close a cycle with period `γ`, so the systole gives
`√(n/(6C)) ≤ √δ_res + 2 Σ_l √δ_l + 2 Σ_w √diam_w`, hence
`rate ≤ Π_w e^{2c√diam_w} · Π_l e^{2c√δ_l} · e^{c√δ_res}` whenever `rate ≤ e^{c√(n/(6C))}`.

**Rows (`torusFirstStep_projectedFastImage_patternWeightedRow`).** Weighted by
`e^{c√dist(P u, P v; R(Z u − Z v) + γ)}`, the image rows of a selected fast line are bounded by
`Σ_l ‖K_{j l}‖ · Wn`, uniformly in the lifts `Z` and with no canonical-lift offset (compare
`torusFirstStep_projectedFastImage_liftWeightedRow`, whose bound carries `e^{c√|w − b|}` at the
canonical positions and is not uniform across the fundamental-domain seam).

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-! ### Distances and diameters of finite sets -/

/-- The minimum of `ν (s − t + η)` over `s ∈ A`, `t ∈ B` (`0` if one of them is empty). -/
@[expose] noncomputable def finsetPairDist {G : Type*} [AddCommGroup G] (ν : G → ℝ)
    (A B : Finset G) (η : G) : ℝ :=
  if h : (A ×ˢ B).Nonempty then (A ×ˢ B).inf' h (fun st => ν (st.1 - st.2 + η)) else 0

theorem finsetPairDist_le {G : Type*} [AddCommGroup G] (ν : G → ℝ) {A B : Finset G} (η : G)
    {s t : G} (hs : s ∈ A) (ht : t ∈ B) : finsetPairDist ν A B η ≤ ν (s - t + η) := by
  have hst : (s, t) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨hs, ht⟩
  rw [finsetPairDist, dif_pos ⟨_, hst⟩]
  exact Finset.inf'_le (fun st : G × G => ν (st.1 - st.2 + η)) hst

theorem finsetPairDist_exists {G : Type*} [AddCommGroup G] (ν : G → ℝ) {A B : Finset G}
    (η : G) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ s ∈ A, ∃ t ∈ B, finsetPairDist ν A B η = ν (s - t + η) := by
  have h : (A ×ˢ B).Nonempty := hA.product hB
  obtain ⟨st, hst, heq⟩ := Finset.exists_mem_eq_inf' h (fun st : G × G => ν (st.1 - st.2 + η))
  refine ⟨st.1, (Finset.mem_product.mp hst).1, st.2, (Finset.mem_product.mp hst).2, ?_⟩
  rw [finsetPairDist, dif_pos h, heq]

theorem finsetPairDist_nonneg {G : Type*} [AddCommGroup G] {ν : G → ℝ} (hν0 : ∀ x, 0 ≤ ν x)
    (A B : Finset G) (η : G) : 0 ≤ finsetPairDist ν A B η := by
  unfold finsetPairDist
  split_ifs with h
  · obtain ⟨st, _, heq⟩ := Finset.exists_mem_eq_inf' h (fun st : G × G => ν (st.1 - st.2 + η))
    rw [heq]
    exact hν0 _
  · exact le_rfl

/-- The diameter `max_{s, t ∈ A} ν (s − t)` of a finite set (`0` if it is empty). -/
@[expose] noncomputable def finsetDiam {G : Type*} [AddCommGroup G] (ν : G → ℝ)
    (A : Finset G) : ℝ :=
  if h : (A ×ˢ A).Nonempty then (A ×ˢ A).sup' h (fun st => ν (st.1 - st.2)) else 0

theorem le_finsetDiam {G : Type*} [AddCommGroup G] (ν : G → ℝ) {A : Finset G} {s t : G}
    (hs : s ∈ A) (ht : t ∈ A) : ν (s - t) ≤ finsetDiam ν A := by
  have hst : (s, t) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hs, ht⟩
  rw [finsetDiam, dif_pos ⟨_, hst⟩]
  exact Finset.le_sup' (fun st : G × G => ν (st.1 - st.2)) hst

theorem finsetDiam_nonneg {G : Type*} [AddCommGroup G] {ν : G → ℝ} (hν0 : ∀ x, 0 ≤ ν x)
    (A : Finset G) : 0 ≤ finsetDiam ν A := by
  unfold finsetDiam
  split_ifs with h
  · obtain ⟨st, hst⟩ := h
    exact (hν0 _).trans (Finset.le_sup' (fun st : G × G => ν (st.1 - st.2)) hst)
  · exact le_rfl

/-! ### Root paths of lifted patterns -/

/-- **Root-path bound for lifted patterns.** For a Wick spanning tree `S` with line endpoints
`src, dst`, site sets `P w` and lifts `Y w` in an additive group, a symmetric subadditive
`ν ≥ 0`, and site sets that are nonempty at the endpoints of every line: the root's site set
is nonempty and every lifted site `a + Y u` (`a ∈ P u`) is within
`Σ_l dist(P src, P dst; Y src − Y dst) + Σ_w diam (P w)` of every lifted root site.
Proof: induction on the graph distance to the root along the labelled parents; the parent
line of a child is a tree line (`firstTreeChildLine_spec`), its closest endpoints give one
line term and one hop inside the child's site set, and each line and each pattern is used at
most once along the path. -/
theorem wickSpanningTree_setRootPathBound {r : ℕ} {G : Type*} [AddCommGroup G] (ν : G → ℝ)
    (hν0 : ∀ x, 0 ≤ ν x) (hadd : ∀ x y, ν (x + y) ≤ ν x + ν y) (hneg : ∀ x, ν (-x) = ν x)
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (P : Fin (r + 1) → Finset G) (Y : Fin (r + 1) → G)
    (hne : ∀ l, (P (src l)).Nonempty ∧ (P (dst l)).Nonempty)
    (u : Fin (r + 1)) {a : G} (ha : a ∈ P u) :
    (P 0).Nonempty ∧ ∀ b ∈ P 0, ν ((a + Y u) - (b + Y 0)) ≤
      ∑ l, finsetPairDist ν (P (src l)) (P (dst l)) (Y (src l) - Y (dst l)) +
        ∑ w, finsetDiam ν (P w) := by
  have hconn : (firstTreeWickGraph S).Connected := (wickSpanningTrees_isTree hS).connected
  let dist0 : Fin (r + 1) → ℕ := fun v => (firstTreeWickGraph S).dist 0 v
  let par := firstTreeLabelledParent ⟨S, hS⟩
  let dl : Fin S.toList.length → ℝ := fun l =>
    finsetPairDist ν (P (src l)) (P (dst l)) (Y (src l) - Y (dst l))
  let Dw : Fin (r + 1) → ℝ := fun w => finsetDiam ν (P w)
  let d : Fin r → ℝ := fun i => dl (firstTreeChildLineEquiv S hS i)
  have hd0 : ∀ i, 0 ≤ d i := fun i => finsetPairDist_nonneg hν0 _ _ _
  have hD0 : ∀ w, 0 ≤ Dw w := fun w => finsetDiam_nonneg hν0 _
  -- one step up the tree: a hop inside the child and its parent line
  have hstep : ∀ (i : Fin r) (a : G), a ∈ P i.succ →
      ∃ t ∈ P (par i), ν ((a + Y i.succ) - (t + Y (par i))) ≤ Dw i.succ + d i := by
    intro i a ha
    have hl := hends (firstTreeChildLine S hS i)
    rw [firstTreeChildLine_spec S hS i] at hl
    obtain ⟨hs, ht⟩ := hne (firstTreeChildLine S hS i)
    obtain ⟨s, hsP, t, htP, heq⟩ := finsetPairDist_exists ν
      (Y (src (firstTreeChildLine S hS i)) - Y (dst (firstTreeChildLine S hS i))) hs ht
    have hdi : d i = ν (s - t + (Y (src (firstTreeChildLine S hS i)) -
        Y (dst (firstTreeChildLine S hS i)))) := heq
    rcases Sym2.eq_iff.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨t, (show t ∈ P (firstTreeLabelledParent ⟨S, hS⟩ i) from h2 ▸ htP), ?_⟩
      have e : (a + Y i.succ) - (t + Y (par i)) = (a - s) + (s - t +
          (Y (src (firstTreeChildLine S hS i)) - Y (dst (firstTreeChildLine S hS i)))) := by
        rw [h1, h2]
        abel
      rw [e]
      exact (hadd _ _).trans (add_le_add (le_finsetDiam ν ha (h1 ▸ hsP)) hdi.ge)
    · refine ⟨s, (show s ∈ P (firstTreeLabelledParent ⟨S, hS⟩ i) from h1 ▸ hsP), ?_⟩
      have e : (a + Y i.succ) - (s + Y (par i)) = (a - t) + -(s - t +
          (Y (src (firstTreeChildLine S hS i)) - Y (dst (firstTreeChildLine S hS i)))) := by
        rw [h1, h2]
        abel
      rw [e]
      refine (hadd _ _).trans ?_
      rw [hneg]
      exact add_le_add (le_finsetDiam ν ha (h2 ▸ htP)) hdi.ge
  let A : ℕ → Finset (Fin r) := fun k => Finset.univ.filter (fun i : Fin r => dist0 i.succ ≤ k)
  let B : ℕ → Finset (Fin (r + 1)) := fun k => Finset.univ.filter (fun w => dist0 w ≤ k)
  have key : ∀ k : ℕ, ∀ v : Fin (r + 1), dist0 v ≤ k → ∀ a ∈ P v, (P 0).Nonempty ∧
      ∀ b ∈ P 0, ν ((a + Y v) - (b + Y 0)) ≤ ∑ i ∈ A k, d i + ∑ w ∈ B k, Dw w := by
    intro k
    induction k with
    | zero =>
      intro v hv a ha
      have hv0 : v = 0 := ((hconn.dist_eq_zero_iff).mp (Nat.le_zero.mp hv)).symm
      subst hv0
      refine ⟨⟨a, ha⟩, fun b hb => ?_⟩
      have h0B : (0 : Fin (r + 1)) ∈ B 0 := by simp [B, dist0]
      have e : (a + Y 0) - (b + Y 0) = a - b := by abel
      rw [e]
      calc ν (a - b) ≤ Dw 0 := le_finsetDiam ν ha hb
        _ ≤ ∑ w ∈ B 0, Dw w := Finset.single_le_sum (fun w _ => hD0 w) h0B
        _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hd0 i)
    | succ k ih =>
      intro v hv a ha
      have hsubA : A k ⊆ A (k + 1) := fun i hi => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have hsubB : B k ⊆ B (k + 1) := fun w hw => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        omega
      rcases Nat.lt_or_ge (dist0 v) (k + 1) with h | h
      · obtain ⟨hne0, hb⟩ := ih v (by omega) a ha
        refine ⟨hne0, fun b hb' => (hb b hb').trans ?_⟩
        exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsubA fun i _ _ => hd0 i)
          (Finset.sum_le_sum_of_subset_of_nonneg hsubB fun w _ _ => hD0 w)
      · have hk : dist0 v = k + 1 := by omega
        have hv0 : v ≠ 0 := by
          intro h0
          rw [h0] at hk
          simp [dist0] at hk
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hv0
        have hp := (firstTreeLabelledParent_spec ⟨S, hS⟩ i).2
        have hpk : dist0 (par i) = k := by
          have h' : dist0 (par i) + 1 = dist0 i.succ := hp
          omega
        obtain ⟨t, ht, hat⟩ := hstep i a ha
        obtain ⟨hne0, hb⟩ := ih (par i) hpk.le t ht
        refine ⟨hne0, fun b hb' => ?_⟩
        have hiA : i ∉ A k := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hvB : i.succ ∉ B k := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hinsA : insert i (A k) ⊆ A (k + 1) := by
          refine Finset.insert_subset ?_ hsubA
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hinsB : insert i.succ (B k) ⊆ B (k + 1) := by
          refine Finset.insert_subset ?_ hsubB
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have e : (a + Y i.succ) - (b + Y 0) =
            ((a + Y i.succ) - (t + Y (par i))) + ((t + Y (par i)) - (b + Y 0)) := by abel
        rw [e]
        calc _ ≤ ν ((a + Y i.succ) - (t + Y (par i))) + ν ((t + Y (par i)) - (b + Y 0)) :=
              hadd _ _
          _ ≤ (Dw i.succ + d i) + (∑ j ∈ A k, d j + ∑ w ∈ B k, Dw w) :=
              add_le_add hat (hb b hb')
          _ = ∑ j ∈ insert i (A k), d j + ∑ w ∈ insert i.succ (B k), Dw w := by
              rw [Finset.sum_insert hiA, Finset.sum_insert hvB]
              ring
          _ ≤ _ := add_le_add
              (Finset.sum_le_sum_of_subset_of_nonneg hinsA fun j _ _ => hd0 j)
              (Finset.sum_le_sum_of_subset_of_nonneg hinsB fun w _ _ => hD0 w)
  obtain ⟨hne0, hb⟩ := key (dist0 u) u le_rfl a ha
  refine ⟨hne0, fun b hb' => (hb b hb').trans ?_⟩
  have h1 : ∑ i ∈ A (dist0 u), d i ≤ ∑ i, d i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hd0 i
  have h2 : ∑ w ∈ B (dist0 u), Dw w ≤ ∑ w, Dw w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => hD0 w
  have h3 : ∑ i, d i = ∑ l, dl l := (firstTreeChildLineEquiv S hS).sum_comp dl
  exact (add_le_add h1 h2).trans (le_of_eq (by rw [h3]))

/-- **Two-site path bound for lifted patterns.** Under the hypotheses of
`wickSpanningTree_setRootPathBound`, two lifted sites `a + Y u`, `b + Y v` (`a ∈ P u`,
`b ∈ P v`) are within `2 (Σ_l dist(P src, P dst; Y src − Y dst) + Σ_w diam (P w))`. -/
theorem wickSpanningTree_setPathBound {r : ℕ} {G : Type*} [AddCommGroup G] (ν : G → ℝ)
    (hν0 : ∀ x, 0 ≤ ν x) (hadd : ∀ x y, ν (x + y) ≤ ν x + ν y) (hneg : ∀ x, ν (-x) = ν x)
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (P : Fin (r + 1) → Finset G) (Y : Fin (r + 1) → G)
    (hne : ∀ l, (P (src l)).Nonempty ∧ (P (dst l)).Nonempty)
    (u v : Fin (r + 1)) {a b : G} (ha : a ∈ P u) (hb : b ∈ P v) :
    ν ((a + Y u) - (b + Y v)) ≤
      2 * (∑ l, finsetPairDist ν (P (src l)) (P (dst l)) (Y (src l) - Y (dst l)) +
        ∑ w, finsetDiam ν (P w)) := by
  obtain ⟨⟨c, hc⟩, hu⟩ :=
    wickSpanningTree_setRootPathBound ν hν0 hadd hneg S hS src dst hends P Y hne u ha
  obtain ⟨_, hv⟩ :=
    wickSpanningTree_setRootPathBound ν hν0 hadd hneg S hS src dst hends P Y hne v hb
  have e : (a + Y u) - (b + Y v) = ((a + Y u) - (c + Y 0)) + -((b + Y v) - (c + Y 0)) := by
    abel
  rw [e]
  have h := hadd ((a + Y u) - (c + Y 0)) (-((b + Y v) - (c + Y 0)))
  rw [hneg] at h
  linarith [hu c hc, hv c hc]

/-! ### The cycle inequality on lifted displacements -/

/-- **The cycle inequality (lifted lines).** For a Wick spanning tree with line endpoints
`src, dst`, site sets `P w ⊆ HexCoord` (mode coordinates) nonempty at the endpoints of every
line, lifts `Z`, two patterns `u, v` with nonempty site sets and a NONZERO mode period `γ`,
every `rate ≤ e^{c√(n/(6C))}` satisfies
`rate ≤ (Π_w e^{2c√diam(P w)} · Π_l e^{2c√δ_l}) · e^{c√δ_res}`, where
`δ_l = dist(P src, P dst; R(Z src − Z dst))` is the length of the lifted tree line and
`δ_res = dist(P u, P v; R(Z u − Z v) + γ)` that of the residual image (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]:
the residual image closes a cycle with the lifted tree; its period is at least the systole). -/
theorem torusFirstStep_liftedMarkedWeight_le {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (P : Fin (r + 1) → Finset HexCoord)
    (hne : ∀ l, (P (src l)).Nonempty ∧ (P (dst l)).Nonempty)
    (c rate : ℝ) (hc : 0 ≤ c)
    (hrate : rate ≤ Real.exp (c * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (u v : Fin (r + 1))
    (hu : (P u).Nonempty) (hv : (P v).Nonempty)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
    rate ≤ ((∏ w, Real.exp (2 * c * Real.sqrt (finsetDiam torusFirstStepHexNorm (P w)))) *
        ∏ l, Real.exp (2 * c * Real.sqrt (finsetPairDist torusFirstStepHexNorm (P (src l))
          (P (dst l)) (torusFirstStepModeCoordinates ((Z (src l)).val - (Z (dst l)).val))))) *
      Real.exp (c * Real.sqrt (finsetPairDist torusFirstStepHexNorm (P u) (P v)
        (torusFirstStepModeCoordinates ((Z u).val - (Z v).val) + γ.val))) := by
  let Y : Fin (r + 1) → HexCoord := fun w => torusFirstStepModeCoordinates (Z w).val
  have hY : ∀ w w', torusFirstStepModeCoordinates ((Z w).val - (Z w').val) = Y w - Y w' :=
    fun w w' => map_sub _ _ _
  obtain ⟨s, hs, t, ht, hres⟩ := finsetPairDist_exists torusFirstStepHexNorm
    (torusFirstStepModeCoordinates ((Z u).val - (Z v).val) + γ.val) hu hv
  let dl : Fin S.toList.length → ℝ := fun l =>
    finsetPairDist torusFirstStepHexNorm (P (src l)) (P (dst l)) (Y (src l) - Y (dst l))
  let Dw : Fin (r + 1) → ℝ := fun w => finsetDiam torusFirstStepHexNorm (P w)
  let δ := finsetPairDist torusFirstStepHexNorm (P u) (P v)
    (torusFirstStepModeCoordinates ((Z u).val - (Z v).val) + γ.val)
  have hpath : torusFirstStepHexNorm ((s + Y u) - (t + Y v)) ≤ 2 * (∑ l, dl l + ∑ w, Dw w) :=
    wickSpanningTree_setPathBound torusFirstStepHexNorm torusFirstStepHexNorm_nonneg
      torusFirstStepHexNorm_add_le torusFirstStepHexNorm_neg S hS src dst hends P Y hne u v hs ht
  have hdl0 : ∀ l, 0 ≤ dl l := fun l => finsetPairDist_nonneg torusFirstStepHexNorm_nonneg _ _ _
  have hDw0 : ∀ w, 0 ≤ Dw w := fun w => finsetDiam_nonneg torusFirstStepHexNorm_nonneg _
  have hδ0 : 0 ≤ δ := finsetPairDist_nonneg torusFirstStepHexNorm_nonneg _ _ _
  have hγle : torusFirstStepHexNorm γ.val ≤ δ + 2 * (∑ l, dl l + ∑ w, Dw w) := by
    have e : γ.val = (s - t + (torusFirstStepModeCoordinates ((Z u).val - (Z v).val) + γ.val)) +
        -((s + Y u) - (t + Y v)) := by
      rw [hY]
      abel
    have h1 := torusFirstStepHexNorm_add_le
      (s - t + (torusFirstStepModeCoordinates ((Z u).val - (Z v).val) + γ.val))
      (-((s + Y u) - (t + Y v)))
    rw [torusFirstStepHexNorm_neg, ← hres, ← e] at h1
    have h1' : torusFirstStepHexNorm γ.val ≤ δ + torusFirstStepHexNorm ((s + Y u) - (t + Y v)) :=
      h1
    linarith
  have hsys := torusFirstStep_modeSystole F hT γ hγ
  have hdS : 0 ≤ ∑ l, dl l := Finset.sum_nonneg fun l _ => hdl0 l
  have hDS : 0 ≤ ∑ w, Dw w := Finset.sum_nonneg fun w _ => hDw0 w
  have hsq : Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)) ≤
      Real.sqrt δ + 2 * (∑ l, Real.sqrt (dl l) + ∑ w, Real.sqrt (Dw w)) := by
    have h3 : Real.sqrt (∑ l, dl l + ∑ w, Dw w) ≤
        ∑ l, Real.sqrt (dl l) + ∑ w, Real.sqrt (Dw w) :=
      (real_sqrt_add_le_add_sqrt hdS hDS).trans (add_le_add
        (real_sqrt_sum_le_sum_sqrt Finset.univ dl hdl0)
        (real_sqrt_sum_le_sum_sqrt Finset.univ Dw hDw0))
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))
        ≤ Real.sqrt (δ + 2 * (∑ l, dl l + ∑ w, Dw w)) := Real.sqrt_le_sqrt (hsys.trans hγle)
      _ ≤ Real.sqrt δ + Real.sqrt (2 * (∑ l, dl l + ∑ w, Dw w)) :=
          real_sqrt_add_le_add_sqrt hδ0 (by positivity)
      _ ≤ Real.sqrt δ + 2 * (∑ l, Real.sqrt (dl l) + ∑ w, Real.sqrt (Dw w)) := by
          refine add_le_add le_rfl ?_
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          calc Real.sqrt 2 * Real.sqrt (∑ l, dl l + ∑ w, Dw w)
              ≤ 2 * Real.sqrt (∑ l, dl l + ∑ w, Dw w) :=
                mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
            _ ≤ _ := by linarith
  have hprod : ((∏ w, Real.exp (2 * c * Real.sqrt (finsetDiam torusFirstStepHexNorm (P w)))) *
        ∏ l, Real.exp (2 * c * Real.sqrt (finsetPairDist torusFirstStepHexNorm (P (src l))
          (P (dst l)) (torusFirstStepModeCoordinates ((Z (src l)).val - (Z (dst l)).val))))) *
      Real.exp (c * Real.sqrt δ) =
      Real.exp (2 * c * ∑ w, Real.sqrt (Dw w) + 2 * c * ∑ l, Real.sqrt (dl l) +
        c * Real.sqrt δ) := by
    simp only [hY]
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Finset.mul_sum,
      Finset.mul_sum]
  change rate ≤ ((∏ w, Real.exp (2 * c * Real.sqrt (finsetDiam torusFirstStepHexNorm (P w)))) *
        ∏ l, Real.exp (2 * c * Real.sqrt (finsetPairDist torusFirstStepHexNorm (P (src l))
          (P (dst l)) (torusFirstStepModeCoordinates ((Z (src l)).val - (Z (dst l)).val))))) *
      Real.exp (c * Real.sqrt δ)
  rw [hprod]
  refine hrate.trans (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_left hsq hc
  linarith

/-! ### The canonical site sets of the patterns -/

/-- The canonical sites (white and black, in mode coordinates) of the pattern `w` of a tuple. -/
@[expose] noncomputable def torusFirstStepPatternSites (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (w : Fin (r + 1)) : Finset HexCoord :=
  Finset.univ.image (fun i => torusFirstStepModeCoordinates
      ((firstTreeCanonicalInputData L M (p w)).2.2.white i)) ∪
    Finset.univ.image (fun i => torusFirstStepModeCoordinates
      ((firstTreeCanonicalInputData L M (p w)).2.2.black i))

theorem torusFirstStep_white_mem_patternSites (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput) (w : Fin (r + 1))
    (i : Fin (firstTreeCanonicalInputData L M (p w)).1) :
    torusFirstStepModeCoordinates ((firstTreeCanonicalInputData L M (p w)).2.2.white i) ∈
      torusFirstStepPatternSites L M p w :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem torusFirstStep_black_mem_patternSites (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput) (w : Fin (r + 1))
    (i : Fin (firstTreeCanonicalInputData L M (p w)).1) :
    torusFirstStepModeCoordinates ((firstTreeCanonicalInputData L M (p w)).2.2.black i) ∈
      torusFirstStepPatternSites L M p w :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- The length of a line between the patterns `u, v` at the relative image `η`: the set
distance of their canonical sites. -/
@[expose] noncomputable def torusFirstStepPatternDist (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (u v : Fin (r + 1)) (η : HexCoord) : ℝ :=
  finsetPairDist torusFirstStepHexNorm (torusFirstStepPatternSites L M p u)
    (torusFirstStepPatternSites L M p v) η

/-- The diameter of the canonical sites of the pattern `w`. -/
@[expose] noncomputable def torusFirstStepPatternDiam (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (w : Fin (r + 1)) : ℝ :=
  finsetDiam torusFirstStepHexNorm (torusFirstStepPatternSites L M p w)

/-! ### Image rows weighted by the lifted line lengths -/

/-- **Pattern-weighted image rows of the selected fast lines.** For an exponent `0 ≤ c ≤ aW`
of a weighted row bound `hW` of the fast pair images, the image row of the selected fast line
from column `b` to row `a` at the lift `z`, weighted by `e^{c√δ}` with `δ` the set distance of
the two lifted patterns at the image (`torusFirstStepPatternDist`), is summable with sum at most
`Σ_l ‖K_{j l}‖ · Wn`, uniformly in `z`. -/
theorem torusFirstStep_projectedFastImage_patternWeightedRow (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (aW c Wn : ℝ) (hc : 0 ≤ c) (hca : c ≤ aW)
    (hW : ∀ b w : HexCoord,
      Summable (fun γ : torusFirstStepModePeriodLattice T =>
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖) ∧
      ∑' γ : torusFirstStepModePeriodLattice T,
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖ ≤ Wn)
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let i := firstTreePatchEnum n a
    let j := firstTreePatchEnum n b
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let wt (γ : torusFirstStepModePeriodLattice T) := Real.exp (c * Real.sqrt
      (torusFirstStepPatternDist L M p i.1 j.1
        (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val)))
    Summable (fun γ => wt γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖) ∧
    ∑' γ, wt γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖ ≤
      ∑ l, ‖K j.1 l j.2‖ * Wn := by
  intro n i j K wt
  have hwt0 (γ : torusFirstStepModePeriodLattice T) : 0 ≤ wt γ := (Real.exp_pos _).le
  let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
  let w' : HexCoord := (Sc i.1).white i.2 + (z i.1).val
  let b' (l : Fin (n j.1)) : HexCoord := (Sc j.1).black l + (z j.1).val
  let f (l : Fin (n j.1)) (γ : torusFirstStepModePeriodLattice T) : ℂ :=
    (wt γ : ℂ) * (K j.1 l j.2 * torusFirstStepFastPairImage T D y (b' l) w' γ)
  have hrow (l : Fin (n j.1)) : Summable (fun γ => ‖f l γ‖) ∧
      ∑' γ, ‖f l γ‖ ≤ ‖K j.1 l j.2‖ * Wn := by
    obtain ⟨hs, hle⟩ := hW (b' l) w'
    have hpt (γ : torusFirstStepModePeriodLattice T) : ‖f l γ‖ ≤ ‖K j.1 l j.2‖ *
        (firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w' - b' l) + γ.val) *
          ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) := by
      have hd : torusFirstStepPatternDist L M p i.1 j.1
          (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val) ≤
          torusFirstStepHexNorm (torusFirstStepModeCoordinates (w' - b' l) + γ.val) := by
        have h := finsetPairDist_le torusFirstStepHexNorm
          (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val)
          (torusFirstStep_white_mem_patternSites L M p i.1 i.2)
          (torusFirstStep_black_mem_patternSites L M p j.1 l)
        have e : torusFirstStepModeCoordinates ((Sc i.1).white i.2) -
            torusFirstStepModeCoordinates ((Sc j.1).black l) +
            (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val) =
            torusFirstStepModeCoordinates (w' - b' l) + γ.val := by
          simp only [w', b', map_sub, map_add]
          abel
        have h' : torusFirstStepPatternDist L M p i.1 j.1
            (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val) ≤
            torusFirstStepHexNorm (torusFirstStepModeCoordinates ((Sc i.1).white i.2) -
              torusFirstStepModeCoordinates ((Sc j.1).black l) +
              (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val)) := h
        rw [e] at h'
        exact h'
      have hw : wt γ ≤ firstIntegrationSpatialWeight aW
          (torusFirstStepModeCoordinates (w' - b' l) + γ.val) := by
        rw [firstIntegrationSpatialWeight_eq_exp_hexNorm]
        exact Real.exp_le_exp.mpr (mul_le_mul hca (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _)
          (hc.trans hca))
      have hn : ‖f l γ‖ = wt γ * (‖K j.1 l j.2‖ *
          ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) := by
        simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt0 γ)]
      rw [hn]
      have hK : 0 ≤ ‖K j.1 l j.2‖ * ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc wt γ * (‖K j.1 l j.2‖ * ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖)
          ≤ firstIntegrationSpatialWeight aW
              (torusFirstStepModeCoordinates (w' - b' l) + γ.val) *
            (‖K j.1 l j.2‖ * ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) :=
            mul_le_mul_of_nonneg_right hw hK
        _ = _ := by ring
    have hs' := hs.mul_left ‖K j.1 l j.2‖
    refine ⟨hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hpt, ?_⟩
    calc ∑' γ, ‖f l γ‖ ≤ ∑' γ, ‖K j.1 l j.2‖ *
          (firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w' - b' l) + γ.val) *
            ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) :=
          (hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hpt).tsum_le_tsum hpt hs'
      _ = ‖K j.1 l j.2‖ * ∑' γ,
          (firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w' - b' l) + γ.val) *
            ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) := tsum_mul_left
      _ ≤ ‖K j.1 l j.2‖ * Wn := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have H := summable_norm_finsetSum_of_rows f _ hrow
  have heq (γ : torusFirstStepModePeriodLattice T) :
      wt γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖ = ‖∑ l, f l γ‖ := by
    simp only [f, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hwt0 γ)]
    rfl
  simp only [heq]
  exact H

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `finsetPairDist`, `finsetDiam` and their lemmas — the minimum of `ν (s − t + η)` over
  `A × B` and the maximum of `ν (s − t)` over `A × A` (`0` on empty sets); attained, bounds,
  nonnegativity. No constants.
* `wickSpanningTree_setRootPathBound`, `wickSpanningTree_setPathBound` — for a Wick spanning
  tree on `r + 1` vertices with line endpoints `src, dst` (`hends`: each line is an edge of the
  tree, either orientation), site sets `P w` nonempty at the ends of every line (`hne`), lifts
  `Y` in an additive group and a nonnegative, subadditive, symmetric `ν`: the root site set is
  nonempty, `ν (a + Y u − (b + Y 0)) ≤ Σ_l dist_l + Σ_w diam_w` for `a ∈ P u`, `b ∈ P 0`, and
  `ν (a + Y u − (b + Y v)) ≤ 2 (Σ_l dist_l + Σ_w diam_w)` for `a ∈ P u`, `b ∈ P v`, with
  `dist_l = dist(P src, P dst; Y src − Y dst)`. Each line and each pattern is charged at most
  once per root path. No constants beyond the factor `2`.
* `torusFirstStep_liftedMarkedWeight_le` — data `F, T ∈ F.tori`, tree `S` with `src, dst`,
  site sets `P` (`hne`), `c ≥ 0`, `rate ≤ e^{c√(n/(6C))}`, lifts `Z`, patterns `u, v` with
  nonempty site sets, a nonzero mode period `γ`. Conclusion:
  `rate ≤ (Π_w e^{2c√diam(P w)} · Π_l e^{2c√dist(P src, P dst; R(Z src − Z dst))}) ·
  e^{c√dist(P u, P v; R(Z u − Z v) + γ)}`. Constants: the factors `2`.
* `torusFirstStepPatternSites`, `torusFirstStepPatternDist`, `torusFirstStepPatternDiam` — the
  canonical white and black sites of a pattern of the tuple in mode coordinates, the set
  distance of two patterns at a relative image, the diameter of one pattern.
* `torusFirstStep_projectedFastImage_patternWeightedRow` — data: torus, patches, `0 ≤ c ≤ aW`,
  a weighted pair-row bound `hW` at `aW` with bound `Wn` (supplied by
  `torusFirstStep_fastPairImage_weightedRow`), a lift `z`, slots `a, b`. Conclusion: the image
  row weighted by `e^{c√dist(P i, P j; R(z i − z j) + γ)}` is summable with sum
  `≤ Σ_l ‖K_{j l}‖ · Wn` (independent of `z` and of the canonical positions).
-/
