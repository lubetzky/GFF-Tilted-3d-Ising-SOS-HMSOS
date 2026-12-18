-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationSigns
import Mathlib.Tactic

/-!
# Empty integrated inputs in the marked tree formula

Source Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: an input with no integrated occurrences
has no possible incident tree edge. We prove this for the actual endpoint-
compatible marking carrier, and hence for the replica determinant projection.
-/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- If a vertex has no integrated occurrence, no eligible marked edge can
have that vertex as an endpoint. -/
theorem compatibleHistory_endpoints_ne (es : List (ForestPair V)) {q : ℕ}
    (b w : Fin q → V) (h : ContractionHistory q es.length)
    (hc : ContractionHistoryCompatible es b w h) (v : V)
    (hb : ∀ i, b i ≠ v) (hw : ∀ j, w j ≠ v) :
    ∀ e ∈ es, e.1.1 ≠ v ∧ e.1.2 ≠ v := by
  induction es generalizing q with
  | nil => simp
  | cons e es ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      obtain ⟨hedge, hc⟩ := hc
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rcases Sym2.eq_iff.mp hedge with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨h₁ ▸ hb i, h₂ ▸ hw j⟩
        · exact ⟨h₂ ▸ hw j, h₁ ▸ hb i⟩
      · exact ih _ _ h hc (fun a => hb (i.succAbove a))
          (fun a => hw (j.succAbove a)) f hf

/-- The partition isolating one vertex from all other vertices. -/
@[expose] def wickIsolatePartition (v : V) : Setoid V where
  r i j := i = v ↔ j = v
  iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

/-- Every spanning tree on at least two vertices has an incident edge at an
empty vertex, and therefore has no compatible occurrence marking there. -/
theorem not_compatibleHistory_of_empty_vertex [Nontrivial V]
    {S : Finset (ForestPair V)} (hS : S ∈ wickSpanningTrees (V := V))
    {q : ℕ} (b w : Fin q → V) (v : V)
    (hb : ∀ i, b i ≠ v) (hw : ∀ j, w j ≠ v)
    (h : ContractionHistory q S.toList.length) :
    ¬ ContractionHistoryCompatible S.toList b w h := by
  intro hc
  have hep := compatibleHistory_endpoints_ne S.toList b w h hc v hb hw
  have hP := (forestEdgeSetGraph_le_partition_iff S (wickIsolatePartition v)).mpr (by
    intro e he
    obtain ⟨h₁, h₂⟩ := hep e (Finset.mem_toList.mpr he)
    change e.1.1 = v ↔ e.1.2 = v
    simp [h₁, h₂])
  have hconn := (Finset.mem_filter.mp hS).2
  obtain ⟨u, hu⟩ := exists_ne v
  have hr : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).reachableSetoid v u := by
    rw [hconn]
    trivial
  exact hu ((hP hr).mp rfl)

/-- The replica projection vanishes when any vertex has no integrated
occurrences and there are at least two vertices. -/
theorem gaussianReplicaConnectedMoment_eq_zero_of_empty_vertex [Nontrivial V]
    {q : ℕ} (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) (v : V)
    (hb : ∀ i, b i ≠ v) (hw : ∀ j, w j ≠ v) :
    gaussianReplicaConnectedMoment b w C₀ = 0 := by
  rw [gaussianReplicaConnectedMoment_signed_tree_expansion]
  apply Finset.sum_eq_zero
  intro S hS
  apply Finset.sum_eq_zero
  intro h hh
  exact False.elim ((not_compatibleHistory_of_empty_vertex hS b w v hb hw h)
    (Finset.mem_filter.mp hh).2)

/-- The one-vertex, empty-integrated-input replica expectation is one, as
is the ordinary Gaussian expectation of the unit. -/
theorem gaussianReplicaConnectedMoment_empty_singleton [Subsingleton V]
    (b w : Fin 0 → V) (C₀ : Matrix (Fin 0) (Fin 0) ℂ) :
    gaussianReplicaConnectedMoment b w C₀ = 1 := by
  let : Subsingleton (Setoid V) := ⟨fun P Q => by
    apply Setoid.ext
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp⟩
  let : Unique (Setoid V) := ⟨⟨⊤⟩, fun _ => Subsingleton.elim _ _⟩
  simp only [gaussianReplicaConnectedMoment, Fintype.sum_unique, wickPartitionCoefficient,
    Matrix.det_isEmpty, Complex.real_smul, mul_one]
  rw [Subsingleton.elim (default : Setoid V) ⊤, IncidenceAlgebra.mu_self]
  norm_num

end TiltedIsing.Impl.RG
