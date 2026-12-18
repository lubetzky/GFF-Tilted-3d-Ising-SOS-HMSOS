-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedActivityNode

/-! # Physical disjoint pattern collections

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Collections consist of direction-labelled patterns on
the honeycomb quotient. The damping is charged to their total tile
count, and each pattern is rooted at one of its actual triangles.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The real nonnegative thin physical activity (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def periodicMarkedThinActivity {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  (periodicMixedThinCoefficient (ρ P) (periodicHmsosDefectActivity (ρ P) β)
    (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P).toReal

/-- The real nonnegative fat physical activity (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def periodicMarkedFatActivity {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  (periodicMixedFatCoefficient (ρ P) (periodicHmsosDefectActivity (ρ P) β)
    (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P).toReal

/-- The enhanced thin-plus-fat physical activity of eq. (4.10) [`eq:disjoint-collection-budget`]. -/
def periodicMarkedEnhancedActivity {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (A : ℝ) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  periodicMarkedThinActivity ρ β hR P * Real.exp (A * P.card / 2) +
    periodicMarkedFatActivity ρ β hR P

/-- Source collections with pairwise disjoint triangle supports (eq. (4.10) [`eq:disjoint-collection-budget`]). -/
def periodicMarkedDisjointCollections {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :=
  (((periodicMarkedPatterns ρ).filter (fun P => P ⊆ U)).powerset).filter
    (fun F => ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q →
      Disjoint (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q))

/-- Endpoint support is monotone in the actual tiles. -/
theorem periodicPatternSupport_mono {n Θ₁ Θ₂ : ℕ+}
    {P U : Finset (PeriodicTile n Θ₁ Θ₂)} (h : P ⊆ U) :
    periodicPatternSupport n Θ₁ Θ₂ P ⊆ periodicPatternSupport n Θ₁ Θ₂ U := by
  intro v hv
  obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨e,h he,hv⟩

/-- Each physical tile has at most two endpoint triangles. -/
theorem periodicPatternSupport_card_le {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (periodicPatternSupport n Θ₁ Θ₂ U).card ≤ 2 * U.card := by
  apply Finset.card_biUnion_le.trans
  calc
    (∑ e ∈ U, ({e.1,quotientNeighbor (diagonalLattice n Θ₁ Θ₂) e.1 e.2} : Finset _).card) ≤
        ∑ _e ∈ U, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
    _ = _ := by simp [Nat.mul_comm]

/-- Two patterns with disjoint triangle supports have disjoint tile sets. -/
theorem periodicMarked_disjoint_of_supports {n Θ₁ Θ₂ : ℕ+}
    {P Q : Finset (PeriodicTile n Θ₁ Θ₂)}
    (h : Disjoint (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q)) :
    Disjoint P Q := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact (Finset.disjoint_left.mp h) (a := e.1)
    (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩) (Finset.mem_biUnion.mpr ⟨e,hf,by simp⟩)

/-- Disjoint collections use at most the tile mass of U. -/
theorem periodicMarkedDisjointCollections_size {n Θ₁ Θ₂ : ℕ+}
    {ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂}
    {U : Finset (PeriodicTile n Θ₁ Θ₂)} {F : Finset (Finset (PeriodicTile n Θ₁ Θ₂))}
    (hF : F ∈ periodicMarkedDisjointCollections ρ U) : ∑ P ∈ F, P.card ≤ U.card := by
  obtain ⟨hF,hd⟩ := Finset.mem_filter.mp hF
  have hsub := Finset.mem_powerset.mp hF
  have he : (F.biUnion id).card = ∑ P ∈ F, P.card := Finset.card_biUnion
    (fun P hP Q hQ hn => periodicMarked_disjoint_of_supports (hd P hP Q hQ hn))
  rw [← he]
  apply Finset.card_le_card
  intro e he
  obtain ⟨P,hP,he⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp (hsub hP)).2 he

/-- Rooting the damped pattern weights costs at most two roots per tile
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). This finite counting helper allows arbitrary nonnegative weights. -/
theorem periodicMarked_dampedSum_le {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (d : Finset (PeriodicTile n Θ₁ Θ₂) → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hd : ∀ P, 0 ≤ d P)
    (haroot : ∀ v, (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P), d P) ≤ a) :
    (∑ P ∈ (periodicMarkedPatterns ρ).filter (fun P => P ⊆ U), d P) ≤ 2 * U.card * a := by
  let S := (periodicMarkedPatterns ρ).filter (fun P => P ⊆ U)
  let V := periodicPatternSupport n Θ₁ Θ₂ U
  have hroot (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ∈ S) : d P ≤ ∑ v ∈ V,
      if v ∈ periodicPatternSupport n Θ₁ Θ₂ P then d P else 0 := by
    have hp : P.Nonempty := periodicMarkedPatterns_nonempty ρ (Finset.mem_filter.mp hP).1
    obtain ⟨e,he⟩ := hp
    have hv : e.1 ∈ periodicPatternSupport n Θ₁ Θ₂ P :=
      Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
    have hvU := periodicPatternSupport_mono (Finset.mem_filter.mp hP).2 hv
    apply le_trans _ (Finset.single_le_sum (fun v _ => by split_ifs; exact hd P; rfl) hvU)
    simp [hv]
  calc
    _ ≤ ∑ P ∈ S, ∑ v ∈ V, if v ∈ periodicPatternSupport n Θ₁ Θ₂ P then d P else 0 :=
      Finset.sum_le_sum hroot
    _ = ∑ v ∈ V, ∑ P ∈ S, if v ∈ periodicPatternSupport n Θ₁ Θ₂ P then d P else 0 := Finset.sum_comm
    _ ≤ ∑ v ∈ V, a := by
      apply Finset.sum_le_sum
      intro v _
      apply le_trans _ (haroot v)
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro P hP
        obtain ⟨hP,hv⟩ := Finset.mem_filter.mp hP
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP).1,hv⟩
      · intro P _ _
        exact hd P
    _ = V.card * a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast periodicPatternSupport_card_le U) ha

/-- The exact physical collection inequality, with its defined supremum,
eq. (4.10) [`eq:disjoint-collection-budget`]. Activity smallness is proved independently, not assumed. -/
theorem periodicMarked_disjointCollectionBudget {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (A ζ : ℝ) (hζ : 0 ≤ ζ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∑ F ∈ periodicMarkedDisjointCollections ρ U,
      ∏ P ∈ F, periodicMarkedEnhancedActivity ρ β hR A P) ≤
      Real.exp ((ζ + 2 * periodicMarkedActivitySup ρ β hR A ζ) * U.card) := by
  let w := periodicMarkedEnhancedActivity ρ β hR A
  let d := fun P => w P * Real.exp (-ζ * P.card)
  let S := (periodicMarkedPatterns ρ).filter (fun P => P ⊆ U)
  let V := periodicPatternSupport n Θ₁ Θ₂ U
  let a := periodicMarkedActivitySup ρ β hR A ζ
  have hw (P) : 0 ≤ w P := by dsimp [w,periodicMarkedEnhancedActivity,periodicMarkedThinActivity,periodicMarkedFatActivity]; positivity
  have hd (P) : 0 ≤ d P := mul_nonneg (hw P) (Real.exp_nonneg _)
  have haroot (v) : periodicMarkedRootActivity ρ β hR A ζ v ≤ a :=
    le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self v)
  have ha : 0 ≤ a := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    apply le_trans _ (haroot v)
    exact Finset.sum_nonneg (fun P _ => hd P)
  have hr (v) : (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P), d P) ≤ a := by
    convert haroot v using 1
    unfold periodicMarkedRootActivity
    dsimp only [d,w,periodicMarkedEnhancedActivity,periodicMarkedThinActivity,periodicMarkedFatActivity]
    congr 1
    ext P
    simp only [Finset.mem_filter]
  have hsum := periodicMarked_dampedSum_le ρ U d a ha hd hr
  have hsplit (F) : (∏ P ∈ F, w P) =
      Real.exp (ζ * ∑ P ∈ F, (P.card : ℝ)) * ∏ P ∈ F, d P := by
    simp_rw [d,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
    rw [mul_left_comm,← Real.exp_add]
    simp
  have hcomp (F) (hF : F ∈ periodicMarkedDisjointCollections ρ U) :
      (∏ P ∈ F, w P) ≤ Real.exp (ζ * U.card) * ∏ P ∈ F, d P := by
    rw [hsplit]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun P _ => hd P)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hζ
    exact_mod_cast periodicMarkedDisjointCollections_size hF
  calc
    _ ≤ ∑ F ∈ periodicMarkedDisjointCollections ρ U,
        Real.exp (ζ * U.card) * ∏ P ∈ F, d P := Finset.sum_le_sum hcomp
    _ = Real.exp (ζ * U.card) * ∑ F ∈ periodicMarkedDisjointCollections ρ U, ∏ P ∈ F, d P :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (ζ * U.card) * ∑ F ∈ S.powerset, ∏ P ∈ F, d P := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro F _ _
      exact Finset.prod_nonneg fun P _ => hd P
    _ = Real.exp (ζ * U.card) * ∏ P ∈ S, (1 + d P) := by rw [Finset.prod_one_add]
    _ ≤ Real.exp (ζ * U.card) * Real.exp (∑ P ∈ S, d P) :=
      mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum S hd) (Real.exp_nonneg _)
    _ ≤ Real.exp (ζ * U.card) * Real.exp (2 * U.card * a) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [a]; ring

end
end TiltedIsing.Impl.RG
