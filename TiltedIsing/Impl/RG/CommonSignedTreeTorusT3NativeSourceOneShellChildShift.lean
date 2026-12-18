-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellLiftedDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSourcedIdentity
import Mathlib.Tactic

/-! # One-shell periodization, part 4: the child-shift term

The proof of Lemma 5.36 [`lem:finite-size-source-kernels`] (the long-tree case) and the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] (the path
inequality). In the exact sourced identity
(`CommonSignedTreeTorusT3NativeSourceOneShellSourcedIdentity.lean`) the score on a lift `v` contains the
child-shift term `(Σ_{η ≠ 0} F(v − η ∘ owner)) · tree_G(v) · I(C_torus)`, in
which some child is evaluated a nonzero period away from the lifted tree.

Reading of the source. The source lifts the contraction tree TOGETHER WITH
the connecting trees of its endpoints, source positions included
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), so the lifted sources of a short tree are
consistent in one plane neighbourhood (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). In the fixed-source
formulation used here a shifted sourced child places its sources at
`e i + η i` in the frame of the lifted tree, while the root keeps `e root`;
the connected lifted configuration therefore spans the planar distance
`‖e i + η i − e root‖ ≥ λ_N − diam(sources)`. Decay thus needs all planar
sources within one plane neighbourhood (diameter at most a fixed fraction of
the shortest period `λ_N`). This is a data condition on the planar source
edge set `E` of the statement: in `PhysicalT3NativeSourcedMarkedEstimateStatementR`
the torus scale threshold `N₀` is chosen AFTER `E`, and the bounded torus shape
(`RGAdmissible.bounded_shape`) gives `λ_N ≥ N / shapeConstant`, so for
`N ≥ N₀(E)` every source word of `E` has planar diameter at most `λ_N / 4`.
No statement change is needed.

Contents:
* `rgIntegerDisplacement_add`;
* `sourcedChildShift_separation`: a nonzero period moves a source at least
  `λ_N − D₀` away from the root sources;
* `sourcedChildShift_weight_reserve`: on one lift, the torus output weight
  times the reserve `e^{c√(s λ)}` is at most the shifted sourced child weights
  and the line weights, all in the exponent `κ + c`.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The planar displacement is additive. -/
theorem rgIntegerDisplacement_add (x y : ℤ × ℤ) :
    rgIntegerDisplacement (x + y) = rgIntegerDisplacement x + rgIntegerDisplacement y := by
  ext <;> simp [rgIntegerDisplacement]

/-- The planar displacement is subtractive. -/
theorem rgIntegerDisplacement_sub (x y : ℤ × ℤ) :
    rgIntegerDisplacement (x - y) = rgIntegerDisplacement x - rgIntegerDisplacement y := by
  ext <;> simp [rgIntegerDisplacement]

/-- Statement (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], the separation of a shifted child). If
every nonzero period has planar length at least `lam`, two sources `x, y` are
at planar distance at most `D₀`, and `γ` is a nonzero period, then `x + γ` is
at planar distance at least `lam − D₀` from `y`. -/
theorem sourcedChildShift_separation (Γ : AddSubgroup (ℤ × ℤ)) (lam D₀ : ℝ)
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → lam ≤ ‖rgIntegerDisplacement γ‖)
    (x y γ : ℤ × ℤ) (hxy : ‖rgIntegerDisplacement (x - y)‖ ≤ D₀)
    (hγ : γ ∈ Γ) (hγ0 : γ ≠ 0) :
    lam - D₀ ≤ ‖rgIntegerDisplacement (x + γ - y)‖ := by
  have h1 := hΓ γ hγ hγ0
  have h2 : rgIntegerDisplacement γ =
      rgIntegerDisplacement (x + γ - y) - rgIntegerDisplacement (x - y) := by
    rw [← rgIntegerDisplacement_sub]
    congr 1
    abel
  have h3 := norm_sub_le (rgIntegerDisplacement (x + γ - y)) (rgIntegerDisplacement (x - y))
  rw [← h2] at h3
  linarith

/-- Statement (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], the long tree of a
shifted child, on one lift). `z` is a lifted occurrence configuration (the
frame of the lifted tree), `e i` the planar sources of child `i`, `η i ∈ Γ`
the period by which child `i` is shifted (`η root = 0`), `eOut` any tuple of
child sources (`hOut`). If the shifted source `e i₀ j₁ + η i₀` lies at planar
distance at least `lam` from the root source `e root j₀`, then the torus
output weight of the projected sources and retained positions, times the
reserve `e^{c√(s·lam)}`, is at most the shifted sourced child weights
`e^{(κ+c)√(s·diam(e i ++ (child i − η i)))}` and the line weights, all in the
exponent `κ + c`. -/
theorem sourcedChildShift_weight_reserve
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (η : Fin (r + 1) → ℤ × ℤ) (hη : ∀ i, η i ∈ Γ) (hroot : η root = 0)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ)
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (i₀ : Fin (r + 1)) (j₁ : Fin (m i₀)) (j₀ : Fin (m root))
    (κ c s lam : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hlam : lam ≤ ‖rgIntegerDisplacement (e i₀ j₁ + η i₀ - e root j₀)‖) :
    let child := fun i (j : Fin (a.words i).length) => z ((a.words i).get j)
    let l := fun j : Fin h.1.val.toList.length =>
      z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))
    let w := fun j : Fin h.1.val.toList.length =>
      z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ]))))) *
        Real.exp (c * Real.sqrt (s * lam)) ≤
      (∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => child i j - η i))))) *
        ∏ j, jetKernelOneStepLineWeight (κ + c) s (l j - w j) := by
  intro child l w
  let D : ℤ × ℤ → ℝ × ℝ := rgIntegerDisplacement
  have hdist (u v : ℤ × ℤ) : dist (D u) (D v) = ‖rgIntegerDisplacement (u - v)‖ := by
    rw [dist_eq_norm, rgIntegerDisplacement_sub]
  let ret : Fin n → ℤ × ℤ := fun i => z (Fin.natAdd (q + q) i)
  -- lifted output sources, in the frame of the lifted tree
  have hex (k : ι) : ∃ p : (i : Fin (r + 1)) × Fin (m i), e p.1 p.2 = eOut k := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hOut ⟨k, rfl⟩)
    obtain ⟨j, hj⟩ := hi
    exact ⟨⟨i, j⟩, hj⟩
  let p : ι → (i : Fin (r + 1)) × Fin (m i) := fun k => (hex k).choose
  let eOut' : ι → ℤ × ℤ := fun k => e (p k).1 (p k).2 + η (p k).1
  have hproj (k : ι) : ((eOut' k : ℤ × ℤ) : Q[Γ]) = (eOut k : Q[Γ]) := by
    simp only [eOut', QuotientAddGroup.mk_add,
      (QuotientAddGroup.eq_zero_iff _).mpr (hη (p k).1), add_zero, (hex k).choose_spec, p]
  have hq : quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ]))) ≤
      planarTupleDiameter (Sum.elim eOut' ret) := by
    have hfun : Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ])) =
        fun k => ((Sum.elim eOut' ret k : ℤ × ℤ) : Q[Γ]) := by
      funext k
      rcases k with k | k
      · exact (hproj k).symm
      · rfl
    rw [hfun]
    exact quotientTupleDiameter_le_lift Γ _
  -- the shifted source clusters
  let E : Fin (r + 1) → Set (ℝ × ℝ) := fun i => Set.range (fun j => D (e i j + η i))
  let Y : Set (ℝ × ℝ) := (Set.range (fun k => D (eOut' k)) ∪ Set.range (fun k => D (ret k))) ∪
    {D (e root j₀), D (e i₀ j₁ + η i₀)}
  have hY : Y ⊆ Set.range (fun j => D (z j)) ∪ ⋃ i, E i := by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨(p k).1, ⟨(p k).2, rfl⟩⟩)
    · rintro _ ⟨k, rfl⟩
      exact Or.inl ⟨_, rfl⟩
    · intro y hy
      rcases hy with hy | hy
      · refine Or.inr (Set.mem_iUnion.mpr ⟨root, ⟨j₀, ?_⟩⟩)
        rw [hy]
        simp only [hroot, add_zero]
      · rw [Set.mem_singleton_iff] at hy
        exact Or.inr (Set.mem_iUnion.mpr ⟨i₀, ⟨j₁, hy.symm⟩⟩)
  have hYfin : Y.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.toFinite _)
  have hh := sourcedJetBBF_metric_weight_history a h root (fun j => D (z j)) E
    (fun i => Set.finite_range _) Y hY (κ + c) s (add_nonneg hκ hc) hs
  -- the shifted cluster is a translate of the planar sourced cluster
  have hchild (i : Fin (r + 1)) :
      Metric.diam (E i ∪ Set.range (fun j => D (z ((a.words i).get j)))) =
        planarTupleDiameter (Sum.elim (e i) (fun j => child i j - η i)) := by
    rw [planarTupleDiameter_sum_elim_eq_diam]
    have himg : E i ∪ Set.range (fun j => D (z ((a.words i).get j))) =
        (fun x => x + D (η i)) '' (Set.range (fun j => rgIntegerDisplacement (e i j)) ∪
          Set.range (fun j => rgIntegerDisplacement (child i j - η i))) := by
      have h1 : E i = (fun x => x + D (η i)) ''
          Set.range (fun j => rgIntegerDisplacement (e i j)) := by
        rw [← Set.range_comp]
        exact congrArg Set.range (funext fun j => rgIntegerDisplacement_add _ _)
      have h2 : Set.range (fun j => D (z ((a.words i).get j))) = (fun x => x + D (η i)) ''
          Set.range (fun j => rgIntegerDisplacement (child i j - η i)) := by
        rw [← Set.range_comp]
        refine congrArg Set.range (funext fun j => ?_)
        simp only [Function.comp_apply, rgIntegerDisplacement_sub, sub_add_cancel, child, D]
      rw [Set.image_union, ← h1, ← h2]
    rw [himg, (isometry_add_right (D (η i))).diam_image]
  simp_rw [hchild] at hh
  -- the left-hand side
  have hdY : 0 ≤ Metric.diam Y := Metric.diam_nonneg
  have hA : quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ]))) ≤
      Metric.diam Y := by
    refine hq.trans ?_
    rw [planarTupleDiameter_sum_elim_eq_diam]
    exact Metric.diam_mono Set.subset_union_left hYfin.isBounded
  have hL : lam ≤ Metric.diam Y := by
    refine hlam.trans ?_
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hYfin.isBounded (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  have hsA := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA hs)
  have hsL := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL hs)
  have hlhs : Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ]))))) *
        Real.exp (c * Real.sqrt (s * lam)) ≤
      Real.exp ((κ + c) * Real.sqrt (s * Metric.diam Y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsA hκ, mul_le_mul_of_nonneg_left hsL hc]
  refine hlhs.trans (hh.trans (le_of_eq ?_))
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [jetKernelOneStepLineWeight, l, w, hdist]

/-! ### The shift-summed kernels and the child-shift score -/

/-- The admissible periods of child `i`: the root and the bulk children
(no sources, `m i = 0`) are not shifted. -/
abbrev SourcedShiftSlot (Γ : AddSubgroup (ℤ × ℤ)) {r : ℕ} (root : Fin (r + 1))
    (m : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :=
  {γ : Γ // (i = root ∨ m i = 0) → γ = 0}

/-- The shift-summed sourced kernel of child `i`: the weighted absolute
values of the planar kernel at all admissible period translates, with the
sourced weight `e^{κ√(s·diam(e i ++ (x − γ)))}`. -/
@[expose] noncomputable def sourcedShiftSummedKernel (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (κ s : ℝ)
    (i : Fin (r + 1)) (β : Fin (a.words i).length → JetLeg)
    (x : Fin (a.words i).length → ℤ × ℤ) : ℂ :=
  ((∑' γ : SourcedShiftSlot Γ root m i,
    Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖ : ℝ) : ℂ)

/-- The child-shift integrand of one history on one lift `v`: the torus
output weight, the planar tree lines on `v` and the input product with at
least one sourced child translated by a nonzero admissible period. -/
@[expose] noncomputable def sourcedChildShiftScore (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (root : Fin (r + 1))
    (m : Fin (r + 1) → ℕ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ) (κ s : ℝ)
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : ℝ :=
  (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => ((v (Fin.natAdd (q + q) i)).2 : Q[Γ]))))) *
    ‖contractionCovarianceProduct
      (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd n j))) h.2.val‖ *
    ∑' η : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i,
      if ∃ i, (η i).val ≠ 0 then
        ‖jetKernelOneStepInputProduct a K
          (sourcedChildShift Γ a (-(fun i => (η i).val)) v)‖
      else 0

/-- The empty source tuples. -/
@[expose] def sourcedNoSources {r : ℕ} : (i : Fin (r + 1)) → Fin ((fun _ => 0) i) → ℤ × ℤ :=
  fun _ => Fin.elim0

/-- Statement (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], the shifted children on one lift). If
the root child carries a source (`hroot`), every admissible nonzero period
moves every source at least `lam` from every root source (`hsep`, see
`sourcedChildShift_separation`), the output sources are child sources
(`hOut`) and the admissible translates of each child kernel are weighted
summable (`hKs`), then the child-shift integrand is summable in the periods
and at most `e^{-c√(s·lam)}` times the positive lifted integrand of the
shift-summed kernels (no sources, exponent `κ + c`). -/
theorem sourcedChildShiftScore_le (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ)
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c s lam : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s)
    (hroot : 0 < m root)
    (hsep : ∀ i (j₁ : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ), γ ≠ 0 →
      lam ≤ ‖rgIntegerDisplacement (e i j₁ + γ.val - e root j₀)‖)
    (hKs : ∀ i (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ),
      Summable (fun γ : SourcedShiftSlot Γ root m i =>
      Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    Summable (fun η : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i =>
      if ∃ i, (η i).val ≠ 0 then
        ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (η i).val)) v)‖
      else 0) ∧
    sourcedChildShiftScore Γ a h g root m K eOut κ s v ≤
      Real.exp (-(c * Real.sqrt (s * lam))) *
        sourcedLiftedHistoryMass a h g (sourcedShiftSummedKernel Γ a root e K (κ + c) s)
          sourcedNoSources (κ + c) s v := by
  let z : Fin (q + q + n) → ℤ × ℤ := fun j => (v j).2
  let child := fun i (j : Fin (a.words i).length) => z ((a.words i).get j)
  let lab := fun i (j : Fin (a.words i).length) => (v ((a.words i).get j)).1
  let Sl := fun i => SourcedShiftSlot Γ root m i
  let f : (i : Fin (r + 1)) → Sl i → ℝ := fun i γ =>
    Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => child i j - γ.val.val)))) *
      ‖K i (lab i) (fun j => child i j - γ.val.val)‖
  have hf : ∀ i γ, 0 ≤ f i γ := fun i γ => by positivity
  let G : ((i : Fin (r + 1)) → Sl i) → ℝ := fun η => ∏ i, f i (η i)
  have hG : 0 ≤ G := fun η => Finset.prod_nonneg (fun i _ => hf i (η i))
  -- the product family is summable, with sum at most the product of sums
  have hpart : ∀ T : Finset ((i : Fin (r + 1)) → Sl i),
      ∑ η ∈ T, G η ≤ ∏ i, ∑' γ, f i γ := by
    intro T
    let t : (i : Fin (r + 1)) → Finset (Sl i) := fun i => T.image (fun η => η i)
    have hsub : T ⊆ Fintype.piFinset t := by
      intro η hη
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_image_of_mem _ hη
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun η _ _ => hG η)).trans ?_
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun γ _ => hf i γ))
      (fun i _ => (hKs i (lab i) (child i)).sum_le_tsum _ (fun γ _ => hf i γ))
  have hGs : Summable G := summable_of_sum_le hG hpart
  have hGle : (∑' η, G η) ≤ ∏ i, ∑' γ, f i γ := Real.tsum_le_of_sum_le hG hpart
  -- the shifted input product
  have hF (η : (i : Fin (r + 1)) → Sl i) :
      ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (η i).val)) v)‖ =
        ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ := by
    unfold jetKernelOneStepInputProduct
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    funext j
    have ho : a.owner ((a.words i).get j) = i := a.support i _ (List.get_mem _ _)
    simp only [sourcedChildShift, ho, Pi.neg_apply, AddSubgroup.coe_neg, child, z,
      sub_eq_add_neg]
  -- the line weights
  let lw : ℝ := ∏ k : Fin h.1.val.toList.length, jetKernelOneStepLineWeight (κ + c) s
    (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
      z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))
  have hlw : 0 ≤ lw := Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  let wq : ℝ := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => ((v (Fin.natAdd (q + q) i)).2 : Q[Γ])))))
  let ec : ℝ := Real.exp (c * Real.sqrt (s * lam))
  have hec : 0 < ec := Real.exp_pos _
  let T : ((i : Fin (r + 1)) → Sl i) → ℝ := fun η =>
    if ∃ i, (η i).val ≠ 0 then
      ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (η i).val)) v)‖
    else 0
  have hT0 : ∀ η, 0 ≤ T η := fun η => by
    dsimp only [T]
    split_ifs <;> positivity
  -- one shifted configuration
  have hTη (η : (i : Fin (r + 1)) → Sl i) : wq * T η * ec ≤ lw * G η := by
    dsimp only [T]
    split_ifs with hne
    · obtain ⟨i₀, hi₀⟩ := hne
      have hm : 0 < m i₀ := by
        rcases Nat.eq_zero_or_pos (m i₀) with h0 | h0
        · exact absurd ((η i₀).property (Or.inr h0)) hi₀
        · exact h0
      have hres := sourcedChildShift_weight_reserve Γ a h root z e (fun i => (η i).val.val)
        (fun i => (η i).val.property)
        (by
          have := (η root).property (Or.inl rfl)
          simp only [this, ZeroMemClass.coe_zero])
        eOut hOut i₀ ⟨0, hm⟩ ⟨0, hroot⟩ κ c s lam hκ hc hs.le
        (hsep i₀ ⟨0, hm⟩ ⟨0, hroot⟩ (η i₀).val hi₀)
      dsimp only at hres
      rw [hF η]
      have hK0 : 0 ≤ ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ :=
        Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      calc wq * (∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖) * ec
          = (wq * ec) * ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ := by ring
        _ ≤ ((∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
              (Sum.elim (e i) (fun j => child i j - (η i).val.val))))) * lw) *
              ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ :=
            mul_le_mul_of_nonneg_right hres hK0
        _ = lw * G η := by
            simp only [G, f, Finset.prod_mul_distrib]
            ring
    · simp only [mul_zero, zero_mul]
      exact mul_nonneg hlw (hG η)
  have hTle (η : (i : Fin (r + 1)) → Sl i) : T η ≤ (lw / (wq * ec)) * G η := by
    have hpos : 0 < wq * ec := mul_pos (Real.exp_pos _) hec
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith [hTη η]
  have hTs : Summable T := (hGs.mul_left _).of_nonneg_of_le hT0 hTle
  refine ⟨hTs, ?_⟩
  -- assemble
  have hsumT : wq * (∑' η, T η) * ec ≤ lw * ∏ i, ∑' γ, f i γ := by
    have h1 : wq * (∑' η, T η) * ec = ∑' η, wq * T η * ec := by
      rw [← tsum_mul_left, ← tsum_mul_right]
    rw [h1]
    refine ((hTs.mul_left wq).mul_right ec).tsum_le_tsum hTη (hGs.mul_left lw) |>.trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hGle hlw
  have hK' (i : Fin (r + 1)) :
      ‖sourcedShiftSummedKernel Γ a root e K (κ + c) s i (lab i) (child i)‖ = ∑' γ, f i γ := by
    unfold sourcedShiftSummedKernel
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg (fun γ => hf i γ))]
  have hmass := sourcedLiftedHistoryMass_eq_root_area a h g
    (sourcedShiftSummedKernel Γ a root e K (κ + c) s) sourcedNoSources (κ + c) s hs v
  dsimp only at hmass
  rw [hmass]
  have hFK : ‖jetKernelOneStepInputProduct a (sourcedShiftSummedKernel Γ a root e K (κ + c) s) v‖
      = ∏ i, ∑' γ, f i γ := by
    unfold jetKernelOneStepInputProduct
    rw [norm_prod]
    exact Finset.prod_congr rfl (fun i _ => hK' i)
  rw [hFK]
  have hcw : 1 ≤ ∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (sourcedNoSources i) (fun j => (v ((a.words i).get j)).2)))) :=
    Finset.one_le_prod₀ (fun i _ => Real.one_le_exp (by positivity))
  let tr := ‖contractionCovarianceProduct
    (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd n j))) h.2.val‖
  have htr : 0 ≤ tr := norm_nonneg _
  have hPf : 0 ≤ ∏ i, ∑' γ, f i γ := Finset.prod_nonneg (fun i _ => tsum_nonneg (hf i))
  have hlw' : lw = ∏ k : Fin h.1.val.toList.length, jetKernelOneStepLineWeight (κ + c) s
      ((v (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
        (v (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2) :=
    rfl
  rw [← hlw']
  have hscore : sourcedChildShiftScore Γ a h g root m K eOut κ s v =
      (s ^ 2)⁻¹ * tr * (wq * ∑' η, T η) := by
    unfold sourcedChildShiftScore
    ring
  rw [hscore]
  have hmain : wq * (∑' η, T η) ≤ ec⁻¹ * (lw * ∏ i, ∑' γ, f i γ) := by
    rw [le_inv_mul_iff₀ hec]
    linarith [hsumT]
  have hec' : Real.exp (-(c * Real.sqrt (s * lam))) = ec⁻¹ := Real.exp_neg _
  rw [hec']
  have hs2 : 0 ≤ (s ^ 2)⁻¹ := by positivity
  calc (s ^ 2)⁻¹ * tr * (wq * ∑' η, T η)
      ≤ (s ^ 2)⁻¹ * tr * (ec⁻¹ * (lw * ∏ i, ∑' γ, f i γ)) :=
        mul_le_mul_of_nonneg_left hmain (mul_nonneg hs2 htr)
    _ = ec⁻¹ * ((s ^ 2)⁻¹ * ((∏ i, ∑' γ, f i γ) * tr * (1 * lw))) := by ring
    _ ≤ ec⁻¹ * ((s ^ 2)⁻¹ * ((∏ i, ∑' γ, f i γ) * tr *
          ((∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (sourcedNoSources i) (fun j => (v ((a.words i).get j)).2))))) * lw))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hec.le)
        apply mul_le_mul_of_nonneg_left _ hs2
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hPf htr)
        exact mul_le_mul_of_nonneg_right hcw hlw

/-- Statement (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] with the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], the summed child-shift
term). Under the hypotheses of `sourcedChildShiftScore_le`, and the mass
hypotheses of `sourcedLiftedHistoryMass_sum_le` for the shift-summed kernels
`K' = sourcedShiftSummedKernel` without sources in the exponent `κ + c`
(planar covariance `g` translation invariant with G1 rows `hsum, hline`;
root: absolute mass `hs0, hN0`; other children dominated uniformly in their
anchor `hdom, hAs, hN`), the child-shift integrand summed over all histories
and ALL lifted occurrence configurations is summable and at most
`e^{-c√(s·lam)} · count · ∏ Nm · B ^ r`. -/
theorem sourcedChildShiftScore_sum_le (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ)
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c s lam B : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s) (hB : 0 ≤ B)
    (hroot : 0 < m root)
    (hsep : ∀ i (j₁ : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ), γ ≠ 0 →
      lam ≤ ‖rgIntegerDisplacement (e i j₁ + γ.val - e root j₀)‖)
    (hKs : ∀ i (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ),
      Summable (fun γ : SourcedShiftSlot Γ root m i =>
        Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖))
    (hsum : ∀ l m, Summable (fun z =>
      ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z))
    (hline : ∀ l m,
      (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ B / s ^ 2)
    (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ)
    (hdom : ∀ i, i ≠ root → ∀ y t,
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources i) (fun j => (y.val j).2 + t)))) *
      ‖sourcedShiftSummedKernel Γ a root e K (κ + c) s i (fun j => (y.val j).1)
        (fun j => (y.val j).2 + t)‖ ≤ Ahat i y)
    (hAs : ∀ i, i ≠ root → Summable (Ahat i))
    (hN : ∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i)
    (hs0 : Summable (fun p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
      (y (pivot root)).2 = 0} × (ℤ × ℤ) =>
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖sourcedShiftSummedKernel Γ a root e K (κ + c) s root (fun j => (p.1.val j).1)
        (fun j => (p.1.val j).2 + p.2)‖))
    (hN0 : ∑' p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
      (y (pivot root)).2 = 0} × (ℤ × ℤ),
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖sourcedShiftSummedKernel Γ a root e K (κ + c) s root (fun j => (p.1.val j).1)
        (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root) :
    Summable (fun v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v) ∧
    (∑' v : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
      ∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v) ≤
      Real.exp (-(c * Real.sqrt (s * lam))) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
          Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((∏ i, Nm i) * B ^ r)) := by
  have hmass := sourcedLiftedHistoryMass_sum_le a root pivot g hg
    (sourcedShiftSummedKernel Γ a root e K (κ + c) s) sourcedNoSources (κ + c) s B hs hB
    hsum hline Ahat Nm hdom hAs hN hs0 hN0
  let W := Real.exp (-(c * Real.sqrt (s * lam)))
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hterm (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      (∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v) ≤
        W * ∑ h, sourcedLiftedHistoryMass a h g
          (sourcedShiftSummedKernel Γ a root e K (κ + c) s) sourcedNoSources (κ + c) s v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ =>
      (sourcedChildShiftScore_le Γ a h g root e K eOut hOut κ c s lam hκ hc hs hroot hsep
        hKs v).2)
  have hpos (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      0 ≤ ∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v :=
    Finset.sum_nonneg (fun h _ => by
      unfold sourcedChildShiftScore
      refine mul_nonneg (by positivity) (tsum_nonneg (fun η => ?_))
      split_ifs <;> positivity)
  have hmajor := hmass.1.mul_left W
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hW

/-! ### Discharging the shift-summed hypotheses from anchor sums -/

/-- A nonnegative summable function on the plane, read along an injective
family, is summable with sum at most the total sum. -/
theorem summable_and_tsum_le_of_injective {α : Type*} (φ : α → ℤ × ℤ)
    (hφ : Function.Injective φ) (f : ℤ × ℤ → ℝ) (hf0 : 0 ≤ f) (hf : Summable f) :
    Summable (fun x => f (φ x)) ∧ (∑' x, f (φ x)) ≤ ∑' u, f u := by
  have hpart : ∀ T : Finset α, ∑ x ∈ T, f (φ x) ≤ ∑' u, f u := by
    intro T
    let emb : α ↪ ℤ × ℤ := ⟨φ, hφ⟩
    change ∑ x ∈ T, f (emb x) ≤ ∑' u, f u
    rw [← Finset.sum_map T emb f]
    exact hf.sum_le_tsum _ (fun u _ => hf0 u)
  exact ⟨summable_of_sum_le (fun x => hf0 (φ x)) hpart,
    Real.tsum_le_of_sum_le (fun x => hf0 (φ x)) hpart⟩

/-- Without sources the planar diameter of a configuration is at most the
sourced planar diameter of any period translate of it. -/
theorem planarTupleDiameter_noSources_le {r d m' : ℕ} (i : Fin (r + 1))
    (x : Fin d → ℤ × ℤ) (e' : Fin m' → ℤ × ℤ) (γ : ℤ × ℤ) :
    planarTupleDiameter (Sum.elim (sourcedNoSources i) x) ≤
      planarTupleDiameter (Sum.elim e' (fun j => x j - γ)) := by
  rw [planarTupleDiameter_sum_elim_eq_diam, planarTupleDiameter_sum_elim_eq_diam]
  have h0 : Set.range (fun j => rgIntegerDisplacement (sourcedNoSources i j)) = ∅ :=
    Set.range_eq_empty _
  rw [h0, Set.empty_union]
  have himg : Set.range (fun j => rgIntegerDisplacement (x j)) =
      (fun p => p + rgIntegerDisplacement γ) ''
        Set.range (fun j => rgIntegerDisplacement (x j - γ)) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun j => ?_)
    simp only [Function.comp_apply, rgIntegerDisplacement_sub, sub_add_cancel]
  rw [himg, (isometry_add_right _).diam_image]
  exact Metric.diam_mono Set.subset_union_right
    ((Set.finite_range _).union (Set.finite_range _)).isBounded

/-- The slot summability `hKs` of `sourcedChildShiftScore_le`
from the anchor summability of the sourced children. The root and the bulk
children have a single admissible period; every other child is assumed
weighted summable over all planar translates (`hanchor`, its absolute
anchor mass). -/
theorem sourcedShiftSlot_summable_of_anchor (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (κ s : ℝ)
    (hanchor : ∀ i, i ≠ root → m i ≠ 0 →
      ∀ (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ),
      Summable (fun u : ℤ × ℤ => Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖))
    (i : Fin (r + 1)) (β : Fin (a.words i).length → JetLeg)
    (x : Fin (a.words i).length → ℤ × ℤ) :
    Summable (fun γ : SourcedShiftSlot Γ root m i =>
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖) := by
  by_cases htriv : i = root ∨ m i = 0
  · haveI : Subsingleton (SourcedShiftSlot Γ root m i) :=
      ⟨fun γ δ => Subtype.ext ((γ.property htriv).trans (δ.property htriv).symm)⟩
    haveI : Finite (SourcedShiftSlot Γ root m i) := Finite.of_subsingleton
    exact Summable.of_finite
  · push_neg at htriv
    let f : ℤ × ℤ → ℝ := fun u => Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖
    have hinj : Function.Injective (fun γ : SourcedShiftSlot Γ root m i => -γ.val.val) := by
      intro γ δ hγδ
      exact Subtype.ext (Subtype.ext (neg_injective hγδ))
    have := (summable_and_tsum_le_of_injective _ hinj f (fun u => by positivity)
      (hanchor i htriv.1 htriv.2 β x)).1
    refine this.congr (fun γ => ?_)
    simp only [f, sub_eq_add_neg]

/-- The anchor domination `hdom` of
`sourcedChildShiftScore_sum_le` for a sourced child (`m i ≠ 0`, not the
root): the shift-summed kernel without sources, weighted at any anchor `t`,
is at most the sourced ANCHOR SUM of the planar kernel in the doubled
exponent `2κ` (the `Ahat` of `SourcedBBFChild.sourced`, uniform in `t`). -/
theorem sourcedShiftSummedKernel_dom_of_anchor (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (i : Fin (r + 1)) (hi : i ≠ root) (hm : m i ≠ 0)
    (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ)
    (hanchor : Summable (fun u : ℤ × ℤ => Real.exp ((2 * κ) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖))
    (t : ℤ × ℤ) :
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources i) (fun j => x j + t)))) *
      ‖sourcedShiftSummedKernel Γ a root e K κ s i β (fun j => x j + t)‖ ≤
      ∑' u : ℤ × ℤ, (s ^ 2)⁻¹ * Real.exp ((2 * κ) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖ := by
  let f2 : ℤ × ℤ → ℝ := fun u => Real.exp ((2 * κ) * Real.sqrt (s * planarTupleDiameter
    (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖
  have hf2 : 0 ≤ f2 := fun u => by positivity
  let φ : SourcedShiftSlot Γ root m i → ℤ × ℤ := fun γ => t - γ.val.val
  have hφ : Function.Injective φ := by
    intro γ δ hγδ
    exact Subtype.ext (Subtype.ext (sub_right_injective hγδ))
  obtain ⟨hs2, hle2⟩ := summable_and_tsum_le_of_injective φ hφ f2 hf2 hanchor
  let f1 : SourcedShiftSlot Γ root m i → ℝ := fun γ =>
    Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => (x j + t) - γ.val.val)))) *
      ‖K i β (fun j => (x j + t) - γ.val.val)‖
  have hf1 : 0 ≤ f1 := fun γ => by positivity
  have hpt (γ : SourcedShiftSlot Γ root m i) :
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources i) (fun j => x j + t)))) * f1 γ ≤ f2 (φ γ) := by
    have hx : (fun j => (x j + t) - γ.val.val) = fun j => x j + φ γ := by
      funext j
      simp only [φ]
      abel
    have hd := planarTupleDiameter_noSources_le i (fun j => x j + t) (e i) γ.val.val
    rw [hx] at hd
    have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)
    simp only [f1, f2, hx]
    rw [← mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hκ]
  have hs1 : Summable f1 := by
    refine (hs2.mul_left (Real.exp (-(κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (sourcedNoSources i) (fun j => x j + t))))))).of_nonneg_of_le hf1 (fun γ => ?_)
    have := hpt γ
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hK' : ‖sourcedShiftSummedKernel Γ a root e K κ s i β (fun j => x j + t)‖ = ∑' γ, f1 γ := by
    unfold sourcedShiftSummedKernel
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hf1)]
  let weight := Real.exp (κ * Real.sqrt (s * planarTupleDiameter
    (Sum.elim (sourcedNoSources i) (fun j => x j + t))))
  have hmass : (∑' γ, weight * f1 γ) ≤ ∑' u, f2 u :=
    ((hs1.mul_left weight).tsum_le_tsum hpt hs2).trans hle2
  rw [tsum_mul_left] at hmass
  rw [hK']
  have hscaled := mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr (sq_nonneg s))
  have hrhs : (∑' u : ℤ × ℤ, (s ^ 2)⁻¹ * Real.exp ((2 * κ) * Real.sqrt
      (s * planarTupleDiameter (Sum.elim (e i) (fun j => x j + u)))) *
      ‖K i β (fun j => x j + u)‖) = (s ^ 2)⁻¹ * ∑' u, f2 u := by
    simpa only [f2, mul_assoc] using (tsum_mul_left (a := (s ^ 2)⁻¹) (f := f2))
  rw [hrhs]
  simpa only [weight, mul_assoc] using hscaled

end TiltedIsing.Impl.RG
