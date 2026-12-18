-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumProductionSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffMajorant

/-! # One-sided absolute vacuum cutoffs on complete signed labels -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5VacuumColor

/-- The complete centered label inside a vacuum color at a positive word. -/
abbrev Label (d : Item5VacuumColor) (e : PosWord) :=
  Item5CenteredUnmarkedAddress d.2.family (e.1 :: e.2)

/-- A vacuum label is selected when both its color and its complete centered
row lie in the common cutoff. -/
@[expose] noncomputable def labelWindow (D : KernelChart) (j : ℕ) (e : PosWord)
    (d : Item5VacuumColor) (F : Item5Cutoff) : Finset (d.Label e) :=
  if d ∈ (F.1.lattice j).vacuum then
    Item5CenteredUnmarkedAddress.window ((F.1.lattice j).internal (vacuumPairs d.2))
      (Item5CenteredState.selection D j)
  else ∅

theorem labelWindow_mono (D : KernelChart) (j : ℕ) (e : PosWord) (d : Item5VacuumColor)
    {F G : Item5Cutoff} (h : Item5Cutoff.Included F G) :
    d.labelWindow D j e F ⊆ d.labelWindow D j e G := by
  unfold labelWindow
  by_cases hd : d ∈ (F.1.lattice j).vacuum
  · rw [ite_eq_left hd, ite_eq_left (((h.1 j).2.2.1) hd)]
    unfold Item5CenteredUnmarkedAddress.window
    exact Finset.sigma_mono Finset.Subset.rfl fun _ =>
      Finset.sigma_mono Finset.Subset.rfl fun _ =>
        Finset.product_subset_product_left ((h.1 j).2.2.2 _)
  · rw [ite_eq_right hd]
    exact Finset.empty_subset _

end Item5VacuumColor

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The recursive children of one unmarked complete vacuum label. The
ordered allocation and the sibling and occurrence factorials are in the
signed row coefficient. -/
noncomputable def vacuumLabelRows (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord)
    (d : Item5VacuumColor) (a : d.Label e) : Item5AddressFamily :=
  a.addressChildren (D := D) (fun i : Fin (j + 1) => B.history i.val) (B.source j)
    d.2.mask (B.paired j).value
    (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0)
    (B.addressRemainder j)

/-- Group the one-sided signed vacuum addresses first by color and then
by their complete centered labels. -/
noncomputable def addressVacuumRows (B : Item5PrimitivePrefix D) (j : ℕ)
    (e : PosWord) : Item5AddressFamily :=
  .bind (fun F => (F.1.lattice j).vacuum) fun d : Item5VacuumColor =>
    .bind (Item5VacuumColor.labelWindow D j e d) (B.vacuumLabelRows j e d)

theorem vacuumLabelRows_nested (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord)
    (d : Item5VacuumColor) (a : d.Label e) : (B.vacuumLabelRows j e d a).Nested :=
  a.nested_addressChildren (D := D) _ _ _ _ _ _ (B.nested_addressRemainder j)

/-- The finite value at one label is its complete signed Wick row
with the actual moving child inputs and all original factorials. -/
theorem vacuumLabelRows_value (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) (d : Item5VacuumColor) (a : d.Label e) (F : Item5Cutoff) :
    let H : Hist j := fun i => B.history i.val
    let V := B.centeredPrefix F.1 j
    ((B.vacuumLabelRows j e d a).restrict F).value =
      a.coefficient d.2.mask (B.paired j).value (fun f _ => V.component H (B.source j) f)
        (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0) := by
  intro H V
  let l (i : Fin _) : JetLeg := (Fin.cast d.2.vacuum i).elim0
  let x (i : Fin _) : Pt := (Fin.cast d.2.vacuum i).elim0
  let earlier (s : Item5RemainderSlot) := (B.addressRemainder j s).restrict F
  have he (s : Item5RemainderSlot) : (earlier s).value = s.read V :=
    (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid j s F)).trans
      (B.value_expandRemainder F.1 hValid j s)
  have hr := a.restrict_addressChildren (D := D) H (B.source j) d.2.mask
    (B.paired j).value l x (B.addressRemainder j) F
  exact (congrArg Item5FiniteExpansion.value hr).trans
    (a.value_expandChildren V H (B.source j) d.2.mask (B.paired j).value l x earlier he)

/-- A finite absolute cutoff cap provides one summable majorant for all
moving vacuum colors and their complete labels at the fixed source word. -/
theorem exists_vacuumLabelMajorant_of_cutoffMass (B : Item5PrimitivePrefix D)
    (j : ℕ) (e : PosWord) {K : ENNReal}
    (hmass : ∀ F : Item5Cutoff,
      (B.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) :
    ∃ M : (Σ d : Item5VacuumColor, d.Label e) → ENNReal,
      (∑' v, M v) ≤ K ∧
      ∀ F (d : Item5VacuumColor) (a : d.Label e), a ∈ d.labelWindow D j e F →
        ‖((B.vacuumLabelRows j e d a).restrict F).value‖ₑ ≤ M ⟨d, a⟩ := by
  let I := Σ d : Item5VacuumColor, d.Label e
  let C (v : I) (F : Item5Cutoff) : Finset Unit :=
    if v.2 ∈ v.1.labelWindow D j e F then Finset.univ else ∅
  let A (v : I) := Item5AddressFamily.bind (C v) (fun _ => B.vacuumLabelRows j e v.1 v.2)
  have hA (v : I) : (A v).Nested := by
    refine Item5AddressFamily.nested_bind _ _ (fun F G h => ?_) fun _ => ?_
    · by_cases hv : v.2 ∈ v.1.labelWindow D j e F
      · rw [show C v F = Finset.univ from ite_eq_left hv,
          show C v G = Finset.univ from ite_eq_left (v.1.labelWindow_mono D j e h hv)]
      · rw [show C v F = ∅ from ite_eq_right hv]
        exact Finset.empty_subset _
    · exact B.vacuumLabelRows_nested j e v.1 v.2
  let w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal := fun _ _ _ => 1
  have hsum (F : Item5Cutoff) :
      (∑' v : I, (A v).cutoffMass F w) ≤ K := by
    rw [ENNReal.tsum_sigma']
    have ht (d : Item5VacuumColor) :
        (∑' a : d.Label e, (A ⟨d, a⟩).cutoffMass F w) =
          ∑ a ∈ d.labelWindow D j e F, (B.vacuumLabelRows j e d a).cutoffMass F w := by
      rw [tsum_eq_sum (s := d.labelWindow D j e F)]
      · exact Finset.sum_congr rfl fun a ha => by
          simp only [A, C, Item5AddressFamily.cutoffMass_bind, ha, ite_true, Fintype.sum_unique]
      · intro a ha
        simp only [A, C, Item5AddressFamily.cutoffMass_bind, ha, ite_false, Finset.sum_empty]
    simp only [ht]
    rw [tsum_eq_sum (s := (F.1.lattice j).vacuum)]
    · simpa only [addressVacuumRows, Item5AddressFamily.cutoffMass_bind] using hmass F
    · intro d hd
      simp only [Item5VacuumColor.labelWindow, hd, ite_false, Finset.sum_empty]
  obtain ⟨hcap, hbound, _⟩ := Item5AddressFamily.supportedMass_le_of_bounded_cutoffs A hA
    (fun _ => 1) K (fun F => by
      simpa only [Item5AddressFamily.cutoffMass, w, one_mul, mul_one] using hsum F)
  refine ⟨fun v => ∑' a : (A v).Supported, ‖(A v).coefficient a.val‖ₑ,
    by simpa only [one_mul] using hcap, ?_⟩
  intro F d a ha
  have hv : C ⟨d, a⟩ F = Finset.univ := ite_eq_left ha
  have hv' : ((A ⟨d, a⟩).restrict F).value =
      ((B.vacuumLabelRows j e d a).restrict F).value := by
    simp only [A, Item5AddressFamily.restrict_bind, Item5FiniteExpansion.value_bind,
      hv, Fintype.sum_unique]
  rw [← hv']
  exact hbound F ⟨d, a⟩

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
