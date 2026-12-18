-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Spatial weights for sampled Wick vertices

A connected cover may use a set of at most four points at its square-root
diameter cost. Larger supports still control the full Steiner length.
The small-set cost permits the actual quadratic and quartic interpolations
with a fixed spatial rate across the flow.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A cover built from small sets joined at shared points. Its cost
adds under joining, and an ordinary edge is a two-point cover. -/
inductive WickSpatialNetwork {X : Type*} [PseudoMetricSpace X] [DecidableEq X] :
    Finset X → ℝ → Prop
  | block (S : Finset X) (hS : S.card ≤ 4) :
      WickSpatialNetwork S (Real.sqrt (Metric.diam (S : Set X)))
  | join {S T : Finset X} {u v : ℝ} (h : (S ∩ T).Nonempty) :
      WickSpatialNetwork S u → WickSpatialNetwork T v → WickSpatialNetwork (S ∪ T) (u + v)

/-- Costs of networks covering the observed sites. Auxiliary sites are allowed. -/
@[expose] def wickSpatialCosts {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) : Set ℝ :=
  {u | ∃ T, S ⊆ T ∧ WickSpatialNetwork T u}

/-- The infimum of the costs of connected covers of the observed sites. -/
@[expose] noncomputable def wickSpatialLength {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) : ℝ :=
  sInf (wickSpatialCosts S)

private theorem WickSpatialNetwork.sqrt_diam_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {S : Finset X} {u : ℝ} (h : WickSpatialNetwork S u) :
    Real.sqrt (Metric.diam (S : Set X)) ≤ u := by
  induction h with
  | block => rfl
  | @join S T u v h _ _ ihS ihT =>
    rw [Finset.coe_union]
    obtain ⟨a, ha⟩ := h
    have hi : ((S : Set X) ∩ (T : Set X)).Nonempty := ⟨a, Finset.mem_inter.mp ha⟩
    have hsq : Real.sqrt (Metric.diam (S : Set X) + Metric.diam (T : Set X)) ≤
        Real.sqrt (Metric.diam (S : Set X)) + Real.sqrt (Metric.diam (T : Set X)) := by
      apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (Metric.diam_nonneg (s := (S : Set X))),
        Real.sq_sqrt (Metric.diam_nonneg (s := (T : Set X))),
        mul_nonneg (Real.sqrt_nonneg (Metric.diam (S : Set X)))
          (Real.sqrt_nonneg (Metric.diam (T : Set X)))]
    exact ((Real.sqrt_le_sqrt (Metric.diam_union' hi)).trans
      hsq).trans (add_le_add ihS ihT)

private theorem WickSpatialNetwork.nonempty_cost {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : Finset X) : ∃ u, WickSpatialNetwork S u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_, .block ∅ (by simp)⟩
  | @insert a S ha ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hS : S.Nonempty
    · obtain ⟨b, hb⟩ := hS
      have hi : (S ∩ {b, a}).Nonempty := ⟨b, by simp [hb]⟩
      have he : S ∪ {b, a} = insert a S := by ext x; simp; grind
      rw [← he]
      exact ⟨_, .join hi hu (.block {b, a} (by
        calc
          _ ≤ ({a} : Finset X).card + 1 := Finset.card_insert_le b {a}
          _ ≤ 4 := by simp))⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨_, .block _ (by simp)⟩

private theorem wickSpatialCosts_nonempty {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) : (wickSpatialCosts S).Nonempty := by
  obtain ⟨u, hu⟩ := WickSpatialNetwork.nonempty_cost S
  exact ⟨u, S, Finset.Subset.rfl, hu⟩

private theorem wickSpatialCosts_bddBelow {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) : BddBelow (wickSpatialCosts S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨T, _, h⟩
  exact (Real.sqrt_nonneg _).trans h.sqrt_diam_le

/-- The cost controls the diameter at every degree. -/
theorem sqrt_diam_le_wickSpatialLength {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) : Real.sqrt (Metric.diam (S : Set X)) ≤ wickSpatialLength S := by
  apply le_csInf (wickSpatialCosts_nonempty S)
  rintro u ⟨T, hST, hu⟩
  exact (Real.sqrt_le_sqrt (Metric.diam_mono hST T.finite_toSet.isBounded)).trans hu.sqrt_diam_le

/-- The cost on a set of at most four distinct sites is its square-root diameter. -/
theorem wickSpatialLength_eq_sqrt_diam {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) (hS : S.card ≤ 4) :
    wickSpatialLength S = Real.sqrt (Metric.diam (S : Set X)) :=
  le_antisymm (csInf_le (wickSpatialCosts_bddBelow S) ⟨S, Finset.Subset.rfl, .block S hS⟩)
    (sqrt_diam_le_wickSpatialLength S)

/-- Forgetting sites decreases the cost. -/
theorem wickSpatialLength_mono {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {S T : Finset X} (hST : S ⊆ T) :
    wickSpatialLength S ≤ wickSpatialLength T := by
  apply le_csInf (wickSpatialCosts_nonempty T)
  rintro u ⟨U, hTU, hu⟩
  exact csInf_le (wickSpatialCosts_bddBelow S) ⟨U, hST.trans hTU, hu⟩

private theorem WickSpatialNetwork.connect {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {S T : Finset X} {u v : ℝ} {a b : X} (ha : a ∈ S) (hb : b ∈ T)
    (hS : WickSpatialNetwork S u) (hT : WickSpatialNetwork T v) :
    ∃ U, S ∪ T ⊆ U ∧ WickSpatialNetwork U (u + Real.sqrt (dist a b) + v) := by
  have hcard : ({a, b} : Finset X).card ≤ 4 :=
    (Finset.card_insert_le a {b}).trans (by simp)
  have hE : WickSpatialNetwork {a, b} (Real.sqrt (dist a b)) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair]
      using WickSpatialNetwork.block {a, b} hcard
  have hL := WickSpatialNetwork.join (S := S) (T := {a, b}) ⟨a, by simp [ha]⟩ hS hE
  have hi : ((S ∪ {a, b}) ∩ T).Nonempty := ⟨b, by simp [hb]⟩
  refine ⟨(S ∪ {a, b}) ∪ T, ?_, .join hi hL hT⟩
  exact Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right

/-- One selected line joins two children at constant one in the cost. -/
theorem wickSpatialLength_union_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S T : Finset X) {a b : X} (ha : a ∈ S) (hb : b ∈ T) :
    wickSpatialLength (S ∪ T) ≤
      wickSpatialLength S + wickSpatialLength T + Real.sqrt (dist a b) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, ⟨A, hSA, hA⟩, hu⟩ := exists_lt_of_csInf_lt (wickSpatialCosts_nonempty S)
    (lt_add_of_pos_right (wickSpatialLength S) (half_pos hε))
  obtain ⟨v, ⟨B, hTB, hB⟩, hv⟩ := exists_lt_of_csInf_lt (wickSpatialCosts_nonempty T)
    (lt_add_of_pos_right (wickSpatialLength T) (half_pos hε))
  obtain ⟨U, hU, hN⟩ := hA.connect (hSA ha) (hTB hb) hB
  exact (csInf_le (wickSpatialCosts_bddBelow (S ∪ T))
    ⟨U, (Finset.union_subset_union hSA hTB).trans hU, hN⟩).trans (by linarith)

private theorem steinerLength_le_card_mul_sqrt_diam {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : Finset X) (hS : S.Nonempty) :
    referenceUV_steinerLength S ≤ (S.card - 1 : ℕ) * Real.sqrt (Metric.diam (S : Set X)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a S ha ih =>
    by_cases h : S.Nonempty
    · obtain ⟨b, hb⟩ := h
      have h : S.Nonempty := ⟨b, hb⟩
      have hU : S ∪ {a} = insert a S := by ext x; simp
      have hd : Metric.diam (S : Set X) ≤ Metric.diam ((insert a S : Finset X) : Set X) :=
        Metric.diam_mono (Finset.subset_insert _ _) (insert a S).finite_toSet.isBounded
      have hab : dist b a ≤ Metric.diam ((insert a S : Finset X) : Set X) :=
        Metric.dist_le_diam_of_mem (insert a S).finite_toSet.isBounded
          (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _)
      have hcard : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Finset.card_pos.mpr h)
      calc
        _ ≤ referenceUV_steinerLength S + 0 + Real.sqrt (dist b a) := by
          rw [← hU, ← referenceUV_steinerLength_singleton a]
          exact referenceUV_steinerLength_union_le S {a} hb (Finset.mem_singleton_self a)
        _ ≤ (S.card - 1 : ℕ) * Real.sqrt (Metric.diam ((insert a S : Finset X) : Set X)) +
            Real.sqrt (Metric.diam ((insert a S : Finset X) : Set X)) := by
          exact add_le_add ((add_zero _).le.trans ((ih h).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by positivity))))
            (Real.sqrt_le_sqrt hab)
        _ = _ := by
          rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
          calc
            _ = ((↑(S.card - 1) : ℝ) + ↑(1 : ℕ)) *
                Real.sqrt (Metric.diam ((insert a S : Finset X) : Set X)) := by
              simp only [Nat.cast_one, add_mul, one_mul]
            _ = _ := by rw [← Nat.cast_add, hcard]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      change referenceUV_steinerLength ({a} : Finset X) ≤ _
      rw [referenceUV_steinerLength_singleton]
      positivity

private theorem WickSpatialNetwork.steinerLength_le {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] {S : Finset X} {u : ℝ} (h : WickSpatialNetwork S u) (hS : S.Nonempty) :
    referenceUV_steinerLength S ≤ 3 * u := by
  induction h with
  | block S hcard =>
    refine (steinerLength_le_card_mul_sqrt_diam S hS).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card - 1 ≤ 3 by omega))
      (Real.sqrt_nonneg _)
  | @join S T u v hi _ _ ihS ihT =>
    obtain ⟨a, ha, hb⟩ := hi.imp fun _ h => Finset.mem_inter.mp h
    have h := referenceUV_steinerLength_union_le S T ha hb
    rw [dist_self, Real.sqrt_zero, add_zero] at h
    linarith [ihS ⟨a, ha⟩, ihT ⟨a, hb⟩]

/-- The spatial cost retains the full Steiner length up to a fixed
factor. The comparison is independent of arity and flow depth. -/
theorem steinerLength_le_three_wickSpatialLength {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : Finset X) (hS : S.Nonempty) :
    referenceUV_steinerLength S ≤ 3 * wickSpatialLength S := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp
    (show referenceUV_steinerLength S / 3 ≤ wickSpatialLength S from ?_) |>.trans_eq
      (mul_comm _ _)
  apply le_csInf (wickSpatialCosts_nonempty S)
  rintro u ⟨T, hST, hu⟩
  have hT := hS.mono hST
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    ((referenceUV_steinerLength_mono hT hST).trans ((hu.steinerLength_le hT).trans_eq (mul_comm _ _)))

private theorem WickSpatialNetwork.image_cost {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [DecidableEq X] [DecidableEq Y]
    {K : NNReal} {f : X → Y} (hf : LipschitzWith K f)
    {S : Finset X} {u : ℝ} (h : WickSpatialNetwork S u) :
    ∃ v, WickSpatialNetwork (S.image f) v ∧ v ≤ Real.sqrt K * u := by
  induction h with
  | block S hS =>
    refine ⟨_, .block _ (Finset.card_image_le.trans hS), ?_⟩
    rw [← Real.sqrt_mul K.coe_nonneg, Finset.coe_image]
    exact Real.sqrt_le_sqrt (hf.diam_image_le _ S.finite_toSet.isBounded)
  | @join S T u v hi _ _ hu hv =>
    obtain ⟨a, ha⟩ := hi
    obtain ⟨u', hu', hule⟩ := hu
    obtain ⟨v', hv', hvle⟩ := hv
    have hi' : (S.image f ∩ T.image f).Nonempty := by
      exact ⟨f a, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem f (Finset.mem_inter.mp ha).1,
         Finset.mem_image_of_mem f (Finset.mem_inter.mp ha).2⟩⟩
    rw [Finset.image_union]
    exact ⟨_, .join hi' hu' hv', (add_le_add hule hvle).trans_eq (mul_add _ _ _).symm⟩

/-- A Lipschitz map scales the spatial cost by at most the square
root of its Lipschitz constant. This also controls the scale change
for already present jets, for which the sampling row is absent. -/
theorem wickSpatialLength_image_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [DecidableEq X] [DecidableEq Y]
    {K : NNReal} {f : X → Y} (hf : LipschitzWith K f) (S : Finset X) :
    wickSpatialLength (S.image f) ≤ Real.sqrt K * wickSpatialLength S := by
  have hb (u : ℝ) (hu : u ∈ wickSpatialCosts S) :
      wickSpatialLength (S.image f) ≤ Real.sqrt K * u := by
    obtain ⟨T, hST, hT⟩ := hu
    obtain ⟨v, hv, hle⟩ := hT.image_cost hf
    exact (csInf_le (wickSpatialCosts_bddBelow (S.image f))
      ⟨T.image f, Finset.image_subset_image hST, hv⟩).trans hle
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (K : ℝ)) with hz | hz
  · obtain ⟨u, hu⟩ := wickSpatialCosts_nonempty S
    simpa only [← hz, zero_mul] using hb u hu
  · rw [← div_le_iff₀' hz]
    exact le_csInf (wickSpatialCosts_nonempty S) fun u hu => (div_le_iff₀' hz).2 (hb u hu)

/-- Isometric changes of coordinates preserve the spatial cost. -/
theorem wickSpatialLength_image_isometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ᵢ Y) (S : Finset X) :
    wickSpatialLength (S.image e) = wickSpatialLength S := by
  apply le_antisymm
  · simpa using wickSpatialLength_image_le e.isometry.lipschitzWith S
  · have h := wickSpatialLength_image_le e.symm.isometry.lipschitzWith (S.image e)
    have he : (S.image e).image e.symm = S := by
      rw [Finset.image_image]
      simp [Function.comp_def]
    simpa [he] using h

end TiltedIsing.Impl.RG.Packet3
