-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepPhysicalPatternMonomial
import Mathlib.Tactic

/-! # Physical field and source coordinates of the finite matching adapter

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Fields are extended linearly by zero away from the
represented physical vertices; sources are finite sums over graph edges.
On every edge of an encoded insertion they have the original values.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Dual physical field on a finite graph's represented vertices. -/
noncomputable def firstBulkGraphField {n : ℕ} (b u : Fin n ↪ HexCoord)
    (v : HexVertex) : GeneratorSpace (n+n) :=
  (∑ i, if v = blackVertex (b i) then whiteVector (windowIndex n i) else 0) +
    ∑ j, if v = whiteVertex (u j) then blackVector (windowIndex n j) else 0

/-- Physical black vertices are white slots in the inverse-kernel convention. -/
theorem firstBulkGraphField_black {n : ℕ} (b u : Fin n ↪ HexCoord) (i : Fin n) :
    firstBulkGraphField b u (blackVertex (b i)) = whiteVector (windowIndex n i) := by
  have he (j : Fin n) : blackVertex (b i) = blackVertex (b j) ↔ i = j := by
    constructor
    · intro h
      exact b.injective (congrArg Prod.fst h)
    · rintro rfl
      rfl
  simp only [firstBulkGraphField,he]
  have hne (j : Fin n) : blackVertex (b i) ≠ whiteVertex (u j) := by
    intro h
    have hh := congrArg Prod.snd h
    simp [blackVertex,whiteVertex] at hh
  simp [hne]

/-- Physical white vertices are black slots in the inverse-kernel convention. -/
theorem firstBulkGraphField_white {n : ℕ} (b u : Fin n ↪ HexCoord) (j : Fin n) :
    firstBulkGraphField b u (whiteVertex (u j)) = blackVector (windowIndex n j) := by
  have he (i : Fin n) : whiteVertex (u j) = whiteVertex (u i) ↔ j = i := by
    constructor
    · intro h
      exact u.injective (congrArg Prod.fst h)
    · rintro rfl
      rfl
  simp only [firstBulkGraphField,he]
  have hne (i : Fin n) : whiteVertex (u j) ≠ blackVertex (b i) := by
    intro h
    have hh := congrArg Prod.snd h
    simp [blackVertex,whiteVertex] at hh
  simp [hne]

/-- The physical source on coordinate edges, independently of interaction
supports (Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def firstBulkGraphSource {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (a : WindowEdge G → ℂ) (e : HexCoord × HexCoord) : ℂ :=
  ∑ d : WindowEdge G, if firstBulkGraphEdge b u d.val = e then a d else 0

/-- A represented physical source has exactly its original graph value. -/
theorem firstBulkGraphSource_edge {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (a : WindowEdge G → ℂ) (d : WindowEdge G) :
    firstBulkGraphSource G b u a (firstBulkGraphEdge b u d.val) = a d := by
  unfold firstBulkGraphSource
  have he (e : WindowEdge G) : firstBulkGraphEdge b u e.val = firstBulkGraphEdge b u d.val ↔ e = d := by
    constructor
    · intro h
      exact Subtype.ext (firstBulkGraphEdge_injective b u h)
    · rintro rfl
      rfl
  simp [he]

/-- The augmented source retains precisely the physical graph value. -/
theorem firstBulkAugmentedSource_edge {n : ℕ} (G : FiniteBipartiteGraph n)
    (a : WindowEdge G → ℂ) (d : WindowEdge G) :
    augmentedWindowSource G a (augmentedWindowEdge d.val) = a d := by
  unfold augmentedWindowSource
  have he (e : WindowEdge G) : augmentedWindowEdge e.val = augmentedWindowEdge d.val ↔ e = d := by
    constructor
    · intro h
      exact Subtype.ext (augmentedWindowEdge_injective h)
    · rintro rfl
      rfl
  simp [he]

/-- The dual pair in the auxiliary algebra is the original physical pair. -/
theorem firstBulkGraphField_pair {n : ℕ} (b u : Fin n ↪ HexCoord) (e : Fin n × Fin n) :
    ExteriorAlgebra.ι ℂ (firstBulkGraphField b u (whiteVertex (u e.2))) *
      ExteriorAlgebra.ι ℂ (firstBulkGraphField b u (blackVertex (b e.1))) =
        ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
          (pair (windowIndex n e.1) (windowIndex n e.2)) := by
  rw [firstBulkGraphField_white,firstBulkGraphField_black,firstBulkDualGeneratorMap_pair]
  rfl

end TiltedIsing.Impl.RG
