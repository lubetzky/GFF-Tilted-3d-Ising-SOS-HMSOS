-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteExpansion

/-! # Cutoff-independent addresses for finite signed expansions -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The common degree, range and complete centered-row cutoff, together
with the relative placement cutoff for the bilinear read. -/
abbrev Item5Cutoff := Item5JointWindow × Finset (Fin 2 → Pt)

/-- A contraction line retains its shell and both centered positions. -/
structure Item5WickLink where
  shell : ℕ
  black : Pt
  white : Pt

/-- A family with fixed occurrences and coefficients. Only selection of
occurrences is allowed to depend on the common cutoff. -/
structure Item5AddressFamily where
  Ix : Type
  select : Item5Cutoff → Finset Ix
  coefficient : Ix → ℂ
  ordinaryEndpoints : Ix → List (Option ℕ)
  wickLinks : Ix → List Item5WickLink
  endpointLinks : Ix → List (Pt × Pt)

namespace Item5AddressFamily

/-- Restrict the occurrence family to a single common cutoff. -/
def restrict (A : Item5AddressFamily) (F : Item5Cutoff) : Item5FiniteExpansion :=
  ⟨A.Ix, A.select F, A.coefficient⟩

/-- A terminal coefficient occurs once on every cutoff. -/
def single (z : ℂ) : Item5AddressFamily :=
  ⟨Unit, fun _ => Finset.univ, fun _ => z, fun _ => [], fun _ => [], fun _ => []⟩

/-- Label an untouched interaction endpoint. The initial endpoint is
labelled by `none`, and a prescribed local interaction by its shell. -/
def atOrdinaryEndpoint (s : Option ℕ) (A : Item5AddressFamily) : Item5AddressFamily :=
  { A with ordinaryEndpoints := fun i => s :: A.ordinaryEndpoints i }

/-- Record the Wick lines of the current vertex, preserving occurrence
multiplicity when two lines have the same lattice sites. -/
def withWickLinks (links : List Item5WickLink) (A : Item5AddressFamily) : Item5AddressFamily :=
  { A with wickLinks := fun i => links ++ A.wickLinks i }

/-- Record the internal links of an initial endpoint at shell zero. -/
def withEndpointLinks (links : List (Pt × Pt)) (A : Item5AddressFamily) : Item5AddressFamily :=
  { A with endpointLinks := fun i => links ++ A.endpointLinks i }

/-- A scalar factor only changes coefficients. -/
def scale (z : ℂ) (A : Item5AddressFamily) : Item5AddressFamily :=
  { A with coefficient := fun i => z * A.coefficient i }

/-- Select an outer occurrence and then its inner occurrence, on the
same cutoff. The resulting address retains both choices. -/
def bind {ι : Type} (window : Item5Cutoff → Finset ι)
    (A : ι → Item5AddressFamily) : Item5AddressFamily :=
  ⟨Σ i, (A i).Ix, fun F => (window F).sigma (fun i => (A i).select F),
    fun i => (A i.1).coefficient i.2,
    fun i => (A i.1).ordinaryEndpoints i.2, fun i => (A i.1).wickLinks i.2,
    fun i => (A i.1).endpointLinks i.2⟩

/-- The ordered children have independently selected addresses. -/
noncomputable def product {ι : Type} [Fintype ι]
    (A : ι → Item5AddressFamily) : Item5AddressFamily := by
  classical
  exact ⟨∀ i, (A i).Ix, fun F => Fintype.piFinset (fun i => (A i).select F),
    fun f => ∏ i, (A i).coefficient (f i),
    fun f => (Finset.univ.toList.map fun i => (A i).ordinaryEndpoints (f i)).flatten,
    fun f => (Finset.univ.toList.map fun i => (A i).wickLinks (f i)).flatten,
    fun f => (Finset.univ.toList.map fun i => (A i).endpointLinks (f i)).flatten⟩

@[simp] theorem restrict_single (z : ℂ) (F : Item5Cutoff) :
    (single z).restrict F = Item5FiniteExpansion.single z := rfl

@[simp] theorem restrict_atOrdinaryEndpoint (s : Option ℕ) (A : Item5AddressFamily)
    (F : Item5Cutoff) : (A.atOrdinaryEndpoint s).restrict F = A.restrict F := rfl

@[simp] theorem restrict_withWickLinks (links : List Item5WickLink) (A : Item5AddressFamily)
    (F : Item5Cutoff) : (A.withWickLinks links).restrict F = A.restrict F := rfl

@[simp] theorem restrict_withEndpointLinks (links : List (Pt × Pt)) (A : Item5AddressFamily)
    (F : Item5Cutoff) : (A.withEndpointLinks links).restrict F = A.restrict F := rfl

@[simp] theorem restrict_scale (z : ℂ) (A : Item5AddressFamily) (F : Item5Cutoff) :
    (scale z A).restrict F = Item5FiniteExpansion.scale z (A.restrict F) := rfl

@[simp] theorem restrict_bind {ι : Type} (window : Item5Cutoff → Finset ι)
    (A : ι → Item5AddressFamily) (F : Item5Cutoff) :
    (bind window A).restrict F = Item5FiniteExpansion.bind (window F) (fun i => (A i).restrict F) :=
  rfl

@[simp] theorem restrict_product {ι : Type} [Fintype ι] (A : ι → Item5AddressFamily)
    (F : Item5Cutoff) :
    (product A).restrict F = Item5FiniteExpansion.product (fun i => (A i).restrict F) := rfl

/-- An address is supported when some common cutoff selects it. This
retains the component restrictions of the actual centered evaluator. -/
def Supported (A : Item5AddressFamily) := {i : A.Ix // ∃ F, i ∈ A.select F}

/-- The selected addresses as a finite subset of the supported family. -/
noncomputable def supportedWindow (A : Item5AddressFamily) (F : Item5Cutoff) : Finset A.Supported := by
  classical
  exact (A.select F).subtype _

theorem sum_supportedWindow (A : Item5AddressFamily) (F : Item5Cutoff) :
    (∑ i ∈ A.supportedWindow F, A.coefficient i.val) = (A.restrict F).value := by
  classical
  unfold supportedWindow Item5FiniteExpansion.value restrict
  exact Finset.sum_subtype_of_mem A.coefficient (fun _ hi => ⟨F, hi⟩)

end Item5AddressFamily

end TiltedIsing.Impl.RG.Packet3
