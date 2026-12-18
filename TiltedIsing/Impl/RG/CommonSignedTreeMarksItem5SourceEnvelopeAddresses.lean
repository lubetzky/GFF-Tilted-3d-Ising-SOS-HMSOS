-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass

/-! # Comparison on the same recursive source addresses -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5AddressFamily

/-- A comparison at the original occurrences. It retains the common
selection and the tags and connecting segments of each occurrence. -/
structure Dominated (A B : Item5AddressFamily) where
  equiv : A.Ix ≃ B.Ix
  selected (F : Item5Cutoff) (i : A.Ix) : equiv i ∈ B.select F ↔ i ∈ A.select F
  bound (i : A.Ix) : ‖A.coefficient i‖ₑ ≤ ‖B.coefficient (equiv i)‖ₑ
  tags (i : A.Ix) : B.ordinaryEndpoints (equiv i) = A.ordinaryEndpoints i
  wick (i : A.Ix) : B.wickLinks (equiv i) = A.wickLinks i
  endpoint (i : A.Ix) : B.endpointLinks (equiv i) = A.endpointLinks i

namespace Dominated

/-- Absolute domination transports through every nonnegative weight of
the tag list and recorded segments, including an endpoint restriction. -/
theorem cutoffMass_le {A B : Item5AddressFamily} (h : Dominated A B) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    A.cutoffMass F w ≤ B.cutoffMass F w := by
  classical
  have he : (A.select F).map h.equiv.toEmbedding = B.select F := by
    ext j
    obtain ⟨i, rfl⟩ := h.equiv.surjective j
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, h.equiv.injective.eq_iff, exists_eq_right]
    exact (h.selected F i).symm
  rw [cutoffMass, cutoffMass, ← he, Finset.sum_map]
  apply Finset.sum_le_sum
  intro i _
  simp only [Equiv.toEmbedding_apply, h.tags, h.wick, h.endpoint]
  exact mul_le_mul_left (h.bound i) _

/-- The original address with all its data unchanged. -/
def refl (A : Item5AddressFamily) : Dominated A A :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ => le_rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Comparison of a terminal leaf on its single original address. -/
def single {z Z : ℂ} (h : ‖z‖ₑ ≤ ‖Z‖ₑ) : Dominated (.single z) (.single Z) :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ => h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Both sides of the comparison bear the same additional endpoint tag. -/
def atOrdinaryEndpoint {A B : Item5AddressFamily} (h : Dominated A B) (s : Option ℕ) :
    Dominated (A.atOrdinaryEndpoint s) (B.atOrdinaryEndpoint s) :=
  ⟨h.equiv, h.selected, h.bound, fun i => congrArg (s :: ·) (h.tags i), h.wick, h.endpoint⟩

/-- Both sides record the same complete Wick links. -/
def withWickLinks {A B : Item5AddressFamily} (h : Dominated A B) (ls : List Item5WickLink) :
    Dominated (A.withWickLinks ls) (B.withWickLinks ls) :=
  ⟨h.equiv, h.selected, h.bound, h.tags, fun i => congrArg (ls ++ ·) (h.wick i), h.endpoint⟩

/-- Comparison with the same scalar factor on both sides. -/
def scale {A B : Item5AddressFamily} (h : Dominated A B) (z : ℂ) :
    Dominated (A.scale z) (B.scale z) :=
  ⟨h.equiv, h.selected, fun i => by
    change ‖z * A.coefficient i‖ₑ ≤ ‖z * B.coefficient (h.equiv i)‖ₑ
    rw [enorm_mul, enorm_mul]
    exact mul_le_mul_right (h.bound i) ‖z‖ₑ,
    h.tags, h.wick, h.endpoint⟩

/-- Comparison under the same outer selection. -/
def bind {ι : Type} (P : Item5Cutoff → Finset ι) {A B : ι → Item5AddressFamily}
    (h : ∀ i, Dominated (A i) (B i)) :
    Dominated (Item5AddressFamily.bind P A) (Item5AddressFamily.bind P B) where
  equiv := Equiv.sigmaCongrRight fun i => (h i).equiv
  selected F i := by
    rcases i with ⟨i, a⟩
    change (⟨i, (h i).equiv a⟩ : Σ i, (B i).Ix) ∈ (P F).sigma (fun i => (B i).select F) ↔
      (⟨i, a⟩ : Σ i, (A i).Ix) ∈ (P F).sigma (fun i => (A i).select F)
    simp only [Finset.mem_sigma, (h i).selected]
  bound i := (h i.1).bound i.2
  tags i := (h i.1).tags i.2
  wick i := (h i.1).wick i.2
  endpoint i := (h i.1).endpoint i.2

/-- Comparison of the independent child occurrences with their original
addresses and concatenated tag and path lists. -/
noncomputable def product {ι : Type} [Fintype ι] {A B : ι → Item5AddressFamily}
    (h : ∀ i, Dominated (A i) (B i)) :
    Dominated (Item5AddressFamily.product A) (Item5AddressFamily.product B) where
  equiv := Equiv.piCongrRight fun i => (h i).equiv
  selected F i := by
    classical
    change (fun j => (h j).equiv (i j)) ∈ Fintype.piFinset (fun j => (B j).select F) ↔
      i ∈ Fintype.piFinset (fun j => (A j).select F)
    exact (Fintype.mem_piFinset (f := fun j => (h j).equiv (i j))).trans
      ((forall_congr' fun j => (h j).selected F (i j)).trans
        (Fintype.mem_piFinset (f := fun j => i j)).symm)
  bound i := by
    change ‖∏ j, (A j).coefficient (i j)‖ₑ ≤ ‖∏ j, (B j).coefficient ((h j).equiv (i j))‖ₑ
    simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    exact Finset.prod_le_prod fun j _ => by simpa only [ofReal_norm] using (h j).bound (i j)
  tags i := by
    change (List.map (fun j => (B j).ordinaryEndpoints ((h j).equiv (i j))) (Finset.univ : Finset ι).toList).flatten =
      (List.map (fun j => (A j).ordinaryEndpoints (i j)) (Finset.univ : Finset ι).toList).flatten
    simp only [fun j => (h j).tags (i j)]
  wick i := by
    change (List.map (fun j => (B j).wickLinks ((h j).equiv (i j))) (Finset.univ : Finset ι).toList).flatten =
      (List.map (fun j => (A j).wickLinks (i j)) (Finset.univ : Finset ι).toList).flatten
    simp only [fun j => (h j).wick (i j)]
  endpoint i := by
    change (List.map (fun j => (B j).endpointLinks ((h j).equiv (i j))) (Finset.univ : Finset ι).toList).flatten =
      (List.map (fun j => (A j).endpointLinks (i j)) (Finset.univ : Finset ι).toList).flatten
    simp only [fun j => (h j).endpoint (i j)]

end Dominated

end TiltedIsing.Impl.RG.Packet3.Item5AddressFamily
