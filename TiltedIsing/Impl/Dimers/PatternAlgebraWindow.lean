-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraBridge
public import TiltedIsing.Impl.Dimers.PatternAlgebraCompletion
public import TiltedIsing.Impl.Dimers.PatternAlgebraRecords
public import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-!
# Occupation records in a physical window

The auxiliary completion is used only for finite algebra. Its occupation moments
on the physical honeycomb edges are compared with the bulk formula.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The finitely many edges in the physical window. -/
abbrev WindowEdge {n : ℕ} (G : FiniteBipartiteGraph n) := {e // e ∈ G.edges}

noncomputable instance windowEdgeFintype {n : ℕ} (G : FiniteBipartiteGraph n) :
    Fintype (WindowEdge G) := Fintype.ofFinite _

/-- Physical edge coordinates in the augmented kernel. -/
def augmentedWindowEdge {n : ℕ} (e : Fin n × Fin n) : Fin (n + n) × Fin (n + n) :=
  (windowIndex n e.1, windowIndex n e.2)

theorem augmentedWindowEdge_injective {n : ℕ} :
    Function.Injective (@augmentedWindowEdge n) := by
  intro e f h
  exact Prod.ext ((windowIndex n).injective (congrArg Prod.fst h))
    ((windowIndex n).injective (congrArg Prod.snd h))

/-- The physical occupation record of a plane matching. -/
noncomputable def planeWindowRecord {n : ℕ} (G : FiniteBipartiteGraph n)
    (b₀ u₀ : Fin n ↪ HexCoord) (M : PlaneHoneycombMatching) : Finset (WindowEdge G) := by
  classical
  exact Finset.univ.filter fun e => M.mate (blackVertex (b₀ e.val.1)) = whiteVertex (u₀ e.val.2)

/-- The same record for a permutation in the augmented finite signed matching sum. -/
noncomputable def permutationWindowRecord {n : ℕ} (G : FiniteBipartiteGraph n)
    (σ : Equiv.Perm (Fin (n + n))) : Finset (WindowEdge G) := by
  classical
  exact Finset.univ.filter fun e => σ (windowIndex n e.val.1) = windowIndex n e.val.2

@[simp] theorem mem_planeWindowRecord {n : ℕ} (G : FiniteBipartiteGraph n)
    (b₀ u₀ : Fin n ↪ HexCoord) (M : PlaneHoneycombMatching) (e : WindowEdge G) :
    e ∈ planeWindowRecord G b₀ u₀ M ↔
      M.mate (blackVertex (b₀ e.val.1)) = whiteVertex (u₀ e.val.2) := by
  classical
  simp [planeWindowRecord]

@[simp] theorem mem_permutationWindowRecord {n : ℕ} (G : FiniteBipartiteGraph n)
    (σ : Equiv.Perm (Fin (n + n))) (e : WindowEdge G) :
    e ∈ permutationWindowRecord G σ ↔ σ (windowIndex n e.val.1) = windowIndex n e.val.2 := by
  classical
  simp [permutationWindowRecord]

/-- The partial-matching condition for a set of window edges, including the empty set. -/
def IsWindowPartialMatching {n : ℕ} {G : FiniteBipartiteGraph n}
    (S : Finset (WindowEdge G)) : Prop :=
  (∀ e ∈ S, ∀ f ∈ S, e.val.1 = f.val.1 → e = f) ∧
  (∀ e ∈ S, ∀ f ∈ S, e.val.2 = f.val.2 → e = f)

theorem IsWindowPartialMatching.mono {n : ℕ} {G : FiniteBipartiteGraph n}
    {S T : Finset (WindowEdge G)} (hT : IsWindowPartialMatching T) (hST : S ⊆ T) :
    IsWindowPartialMatching S :=
  ⟨fun e he f hf h => hT.1 e (hST he) f (hST hf) h,
    fun e he f hf h => hT.2 e (hST he) f (hST hf) h⟩

theorem planeWindowRecord_partial {n : ℕ} (G : FiniteBipartiteGraph n)
    (b₀ u₀ : Fin n ↪ HexCoord) (M : PlaneHoneycombMatching) :
    IsWindowPartialMatching (planeWindowRecord G b₀ u₀ M) := by
  constructor
  · intro e he f hf h
    have he := (mem_planeWindowRecord G b₀ u₀ M e).mp he
    have hf := (mem_planeWindowRecord G b₀ u₀ M f).mp hf
    apply Subtype.ext
    apply Prod.ext h
    apply u₀.injective
    exact congrArg Prod.fst (he.symm.trans ((congrArg M.mate (by rw [h])).trans hf))
  · intro e he f hf h
    have he := (mem_planeWindowRecord G b₀ u₀ M e).mp he
    have hf := (mem_planeWindowRecord G b₀ u₀ M f).mp hf
    apply Subtype.ext
    apply Prod.ext _ h
    apply b₀.injective
    apply_fun M.mate at he hf
    rw [M.involutive] at he hf
    have hh : M.mate (whiteVertex (u₀ e.val.2)) = M.mate (whiteVertex (u₀ f.val.2)) := by rw [h]
    exact congrArg Prod.fst (he.trans (hh.trans hf.symm))

theorem permutationWindowRecord_partial {n : ℕ} (G : FiniteBipartiteGraph n)
    (σ : Equiv.Perm (Fin (n + n))) : IsWindowPartialMatching (permutationWindowRecord G σ) := by
  constructor
  · intro e he f hf h
    have he := (mem_permutationWindowRecord G σ e).mp he
    have hf := (mem_permutationWindowRecord G σ f).mp hf
    apply Subtype.ext
    exact Prod.ext h ((windowIndex n).injective (he.symm.trans ((congrArg σ (by rw [h])).trans hf)))
  · intro e he f hf h
    have he := (mem_permutationWindowRecord G σ e).mp he
    have hf := (mem_permutationWindowRecord G σ f).mp hf
    apply Subtype.ext
    have hh : windowIndex n e.val.2 = windowIndex n f.val.2 := by rw [h]
    exact Prod.ext ((windowIndex n).injective (σ.injective (he.trans (hh.trans hf.symm)))) h

/-- Measurability of every atom of the physical record. -/
theorem measurableSet_planeWindowRecord {n : ℕ} (G : FiniteBipartiteGraph n)
    (b₀ u₀ : Fin n ↪ HexCoord) (T : Finset (WindowEdge G)) :
    MeasurableSet {M | planeWindowRecord G b₀ u₀ M = T} := by
  classical
  have heq : {M | planeWindowRecord G b₀ u₀ M = T} =
      ⋂ e : WindowEdge G, {M | (M.mate (blackVertex (b₀ e.val.1)) =
        whiteVertex (u₀ e.val.2)) ↔ e ∈ T} := by
    ext M
    simp [Finset.ext_iff]
  rw [heq]
  apply MeasurableSet.iInter
  intro e
  have hm : Measurable (fun M : PlaneHoneycombMatching => M.mate (blackVertex (b₀ e.val.1))) :=
    (measurable_of_finite (fun r : Fin 3 => lozengeNeighbor (blackVertex (b₀ e.val.1)) r)).comp
      ((measurable_pi_apply (blackVertex (b₀ e.val.1))).comp measurable_subtype_coe)
  have hs : MeasurableSet {M : PlaneHoneycombMatching |
      M.mate (blackVertex (b₀ e.val.1)) = whiteVertex (u₀ e.val.2)} :=
    hm (measurableSet_singleton (whiteVertex (u₀ e.val.2)))
  by_cases he : e ∈ T
  · simpa only [he, iff_true] using hs
  · simpa only [Set.compl_setOf, he, iff_false] using hs.compl

/-- An enumeration of the selected physical edges, also for an empty selection. -/
noncomputable def windowEnumeration {n : ℕ} {G : FiniteBipartiteGraph n}
    (S : Finset (WindowEdge G)) : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm

/-- Distinct black endpoints of a selected partial matching. -/
noncomputable def windowPartialBlack {n : ℕ} {G : FiniteBipartiteGraph n}
    (S : Finset (WindowEdge G)) (hS : IsWindowPartialMatching S) :
    Fin (Fintype.card S) ↪ Fin n where
  toFun i := (windowEnumeration S i).val.val.1
  inj' i j h := (windowEnumeration S).injective (Subtype.ext
    (hS.1 _ (windowEnumeration S i).property _ (windowEnumeration S j).property h))

/-- Distinct white endpoints of a selected partial matching. -/
noncomputable def windowPartialWhite {n : ℕ} {G : FiniteBipartiteGraph n}
    (S : Finset (WindowEdge G)) (hS : IsWindowPartialMatching S) :
    Fin (Fintype.card S) ↪ Fin n where
  toFun i := (windowEnumeration S i).val.val.2
  inj' i j h := (windowEnumeration S).injective (Subtype.ext
    (hS.2 _ (windowEnumeration S i).property _ (windowEnumeration S j).property h))

theorem subset_planeWindowRecord_iff {n : ℕ} (G : FiniteBipartiteGraph n)
    (b₀ u₀ : Fin n ↪ HexCoord) (S : Finset (WindowEdge G))
    (hS : IsWindowPartialMatching S) (M : PlaneHoneycombMatching) :
    S ⊆ planeWindowRecord G b₀ u₀ M ↔
      M ∈ planeMatchingCylinder (b₀ ∘ windowPartialBlack S hS)
        (u₀ ∘ windowPartialWhite S hS) := by
  constructor
  · intro h i
    exact (mem_planeWindowRecord G b₀ u₀ M _).mp (h (windowEnumeration S i).property)
  · intro h e he
    obtain ⟨i, hi⟩ := (windowEnumeration S).surjective ⟨e, he⟩
    have hh := h i
    change M.mate (blackVertex (b₀ (windowEnumeration S i).val.val.1)) =
      whiteVertex (u₀ (windowEnumeration S i).val.val.2) at hh
    rw [hi] at hh
    exact (mem_planeWindowRecord G b₀ u₀ M e).mpr hh

theorem subset_permutationWindowRecord_iff {n : ℕ} (G : FiniteBipartiteGraph n)
    (S : Finset (WindowEdge G)) (hS : IsWindowPartialMatching S)
    (σ : Equiv.Perm (Fin (n + n))) :
    S ⊆ permutationWindowRecord G σ ↔
      ∀ i, σ (windowIndex n (windowPartialBlack S hS i)) =
        windowIndex n (windowPartialWhite S hS i) := by
  constructor
  · intro h i
    exact (mem_permutationWindowRecord G σ _).mp (h (windowEnumeration S i).property)
  · intro h e he
    obtain ⟨i, hi⟩ := (windowEnumeration S).surjective ⟨e, he⟩
    have hh := h i
    change σ (windowIndex n (windowEnumeration S i).val.val.1) =
      windowIndex n (windowEnumeration S i).val.val.2 at hh
    rw [hi] at hh
    exact (mem_permutationWindowRecord G σ e).mpr hh

/-- The signed finite normalized free matching weight of the auxiliary completion. -/
noncomputable def completedWindowMatchingWeight {n : ℕ}
    (K G : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin (n + n))) : ℂ :=
  ((Equiv.Perm.sign σ : ℂ) * ∏ i, completedWindowKernel K G i (σ i)) /
    (completedWindowKernel K G).det

/-- The signed completion's occupation moment, computed by weighted Berezin insertion. -/
theorem completedWindow_occupationMoment {n : ℕ} (G₀ : FiniteBipartiteGraph n)
    (K G : Matrix (Fin n) (Fin n) ℂ) (S : Finset (WindowEdge G₀))
    (hS : IsWindowPartialMatching S) :
    (∑ σ, completedWindowMatchingWeight K G σ *
      occupationMonomial S (permutationWindowRecord G₀ σ)) =
      (∏ i, K (windowPartialBlack S hS i) (windowPartialWhite S hS i)) *
        (Matrix.of fun i j => G (windowPartialWhite S hS j) (windowPartialBlack S hS i)).det := by
  classical
  let b := windowPartialBlack S hS
  let u := windowPartialWhite S hS
  let W := completedWindowKernel K G
  let l := List.ofFn fun i => (windowIndex n (b i), windowIndex n (u i))
  have hl : (l.map Prod.fst).Nodup := by
    simpa [l, List.map_ofFn, Function.comp_def] using
      List.nodup_ofFn.mpr ((windowIndex n).injective.comp b.injective)
  have hi := bipartiteWeightedInsertion l W
  have he (σ : Equiv.Perm (Fin (n + n))) :
      (∀ e ∈ l, σ e.1 = e.2) ↔ S ⊆ permutationWindowRecord G₀ σ := by
    rw [subset_permutationWindowRecord_iff G₀ S hS σ]
    simp only [l, List.forall_mem_ofFn_iff, b, u]
  simp only [hl, true_and, he] at hi
  have hh := congrArg (fun z : ℂ => z / W.det) hi
  rw [Finset.sum_div] at hh
  have hw := gaussianExpectation_wick W (completedWindowKernel_det_ne_zero K G)
    (b.trans (windowIndex n)) (u.trans (windowIndex n))
  simp only [propagator, W, Function.Embedding.trans_apply, completedWindowKernel_inv_physical] at hw
  have hleft :
      (berezin (n + n))
        (((l.map fun e => W e.1 e.2).prod •
          (l.map fun e => pair e.1 e.2).prod) * bilinearExp (n + n) W) / W.det =
        (∏ i, K (b i) (u i)) *
          (Matrix.of fun i j => G (u j) (b i)).det := by
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, mul_div_assoc]
    have hp : (l.map fun e => W e.1 e.2).prod = ∏ i, K (b i) (u i) := by
      simp only [l, W, List.map_ofFn, Function.comp_apply, List.prod_ofFn,
        completedWindowKernel_physical]
    rw [hp]
    congr 1
    simpa only [gaussianExpectation, l, List.map_ofFn, Function.comp_def,
      Function.Embedding.trans_apply, W] using hw
  rw [hleft] at hh
  calc
    _ = ∑ σ, (if S ⊆ permutationWindowRecord G₀ σ then
        (Equiv.Perm.sign σ : ℂ) * ∏ i, W i (σ i) else 0) / W.det := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold occupationMonomial completedWindowMatchingWeight
      split_ifs <;> simp_all only [mul_one, mul_zero, zero_div, W]
    _ = _ := hh.symm

/-- The physical edge matrix in a finite window. -/
noncomputable def physicalWindowKernel {n : ℕ} (w : LiquidHoneycombWeights)
    (b₀ u₀ : Fin n ↪ HexCoord) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (planeEdgeWeight w (b₀ i) (u₀ j) : ℂ)

/-- The completed signed law and the actual free law have identical occupation moments. -/
theorem planeWindow_occupationMoments_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (G : FiniteBipartiteGraph n) (b₀ u₀ : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b₀ e.1)) (whiteVertex (u₀ e.2)))
    (S : Finset (WindowEdge G)) :
    (∫ M, occupationMonomial S (planeWindowRecord G b₀ u₀ M) ∂μ) =
      ∑ σ, completedWindowMatchingWeight (physicalWindowKernel w b₀ u₀)
        (planeWindowCovariance w b₀ u₀) σ *
          occupationMonomial S (permutationWindowRecord G σ) := by
  classical
  let : IsProbabilityMeasure μ := hμ
  by_cases hS : IsWindowPartialMatching S
  · rw [completedWindow_occupationMoment G _ _ S hS]
    have heq : (fun M => occupationMonomial S (planeWindowRecord G b₀ u₀ M)) =
        (planeMatchingCylinder (b₀ ∘ windowPartialBlack S hS)
          (u₀ ∘ windowPartialWhite S hS)).indicator (fun _ => (1 : ℂ)) := by
      funext M
      simp only [occupationMonomial, Set.indicator_apply,
        subset_planeWindowRecord_iff G b₀ u₀ S hS M]
    rw [heq, integral_planeMatchingCylinder]
    exact hbulk w μ hμ hlim _ _ _
      (b₀.injective.comp (windowPartialBlack S hS).injective)
      (u₀.injective.comp (windowPartialWhite S hS).injective)
      (fun i => hadj (windowEnumeration S i).val.val (windowEnumeration S i).val.property)
  · have hplane (M : PlaneHoneycombMatching) :
        occupationMonomial S (planeWindowRecord G b₀ u₀ M) = 0 := by
      apply ite_eq_right
      exact fun h => hS ((planeWindowRecord_partial G b₀ u₀ M).mono h)
    have hperm (σ : Equiv.Perm (Fin (n + n))) :
        occupationMonomial S (permutationWindowRecord G σ) = 0 := by
      apply ite_eq_right
      exact fun h => hS ((permutationWindowRecord_partial G σ).mono h)
    simp only [hplane, hperm, mul_zero, Finset.sum_const_zero, integral_zero]

/-- Every function of the physical finite-window record has its correct integral under the
auxiliary signed free matching sum. This includes the full pattern/source observable. -/
theorem planeWindowIntegral_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (G : FiniteBipartiteGraph n) (b₀ u₀ : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b₀ e.1)) (whiteVertex (u₀ e.2)))
    (f : Finset (WindowEdge G) → ℂ) :
    (∫ M, f (planeWindowRecord G b₀ u₀ M) ∂μ) =
      ∑ σ, completedWindowMatchingWeight (physicalWindowKernel w b₀ u₀)
        (planeWindowCovariance w b₀ u₀) σ * f (permutationWindowRecord G σ) := by
  let : IsProbabilityMeasure μ := hμ
  exact finiteOccupationIntegral_eq_signed_of_moments μ (planeWindowRecord G b₀ u₀)
    (measurableSet_planeWindowRecord G b₀ u₀) _ _
    (planeWindow_occupationMoments_of_weightedBulkLocalStatistics hbulk w μ hμ hlim
      G b₀ u₀ hadj) f

end TiltedIsing.Impl.Dimers
