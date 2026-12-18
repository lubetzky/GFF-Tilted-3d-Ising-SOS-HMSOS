-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalCoefficients
import Mathlib.Tactic

/-! # Encoding actual planar patterns in a physical finite graph

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The finite graph is only a
representation of the physical edges. The encoding is computed from
the original RG pattern, and its coefficients are pushed forward by sum.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Physical black–white endpoints of a finite graph edge. -/
def firstBulkGraphEdge {n : ℕ} (b u : Fin n ↪ HexCoord)
    (e : Fin n × Fin n) : HexCoord × HexCoord := (b e.1,u e.2)

theorem firstBulkGraphEdge_injective {n : ℕ} (b u : Fin n ↪ HexCoord) :
    Function.Injective (firstBulkGraphEdge b u) := by
  intro e f h
  exact Prod.ext (b.injective (congrArg Prod.fst h)) (u.injective (congrArg Prod.snd h))

/-- A physical finite representation contains all original pattern edges.
This is a condition on a choice of finite coordinates, not on coefficients. -/
def FirstBulkGraphContainsPattern {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern) : Prop :=
  ∀ e ∈ (firstNodePattern P).edges, ∃ d ∈ G.edges, firstBulkGraphEdge b u d = e

/-- The graph edges belonging to the original physical pattern. -/
noncomputable def firstBulkGraphPatternEdges {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern) : Finset (Fin n × Fin n) :=
  G.edges.filter (fun e => firstBulkGraphEdge b u e ∈ (firstNodePattern P).edges)

/-- The encoded physical pattern, before adjoining auxiliary vertices. -/
noncomputable def firstBulkGraphPattern {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern)
    (hP : FirstBulkGraphContainsPattern G b u P) : BipartitePattern G := by
  refine ⟨firstBulkGraphPatternEdges G b u P,?_,Finset.filter_subset _ _,?_,?_⟩
  · have hn : (firstNodePattern P).edges.Nonempty := by
      obtain ⟨e,he⟩ := P.nonempty
      exact ⟨firstNodeOrientEdge e,Finset.mem_image.mpr ⟨e,P.2.1.mem_toFinset.mpr he,rfl⟩⟩
    obtain ⟨e,he⟩ := hn
    obtain ⟨d,hd,hde⟩ := hP e he
    exact ⟨d,Finset.mem_filter.mpr ⟨hd,hde ▸ he⟩⟩
  · intro e he f hf h
    have hh := (firstNodePattern P).black_unique _ (Finset.mem_filter.mp he).2
      _ (Finset.mem_filter.mp hf).2 (congrArg b h)
    exact firstBulkGraphEdge_injective b u hh
  · intro e he f hf h
    have hh := (firstNodePattern P).white_unique _ (Finset.mem_filter.mp he).2
      _ (Finset.mem_filter.mp hf).2 (congrArg u h)
    exact firstBulkGraphEdge_injective b u hh

/-- Encoding followed by physical evaluation returns every original edge. -/
theorem firstBulkGraphPattern_image {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern)
    (hP : FirstBulkGraphContainsPattern G b u P) :
    (firstBulkGraphPattern G b u P hP).val.image (firstBulkGraphEdge b u) =
      (firstNodePattern P).edges := by
  change (G.edges.filter (fun e => firstBulkGraphEdge b u e ∈ (firstNodePattern P).edges)).image
    (firstBulkGraphEdge b u) = (firstNodePattern P).edges
  ext e
  constructor
  · rintro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hd).2
  · intro he
    obtain ⟨d,hd,hde⟩ := hP e he
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hde ▸ he⟩,hde⟩

/-- Inclusion of a physical pattern into the auxiliary complete graph. -/
noncomputable def firstBulkAugmentPattern {n : ℕ} (G : FiniteBipartiteGraph n)
    (P : BipartitePattern G) : BipartitePattern (completeWindowGraph (n+n)) := by
  refine ⟨P.val.image augmentedWindowEdge,?_,by simp [completeWindowGraph],?_,?_⟩
  · exact P.property.1.image _
  · intro e he f hf h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    have h' : d.1 = q.1 := by
      apply Fin.ext
      exact congrArg (fun i : Fin (n+n) => i.val) h
    exact congrArg augmentedWindowEdge (P.property.2.2.1 d hd q hq h')
  · intro e he f hf h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    have h' : d.2 = q.2 := by
      apply Fin.ext
      exact congrArg (fun i : Fin (n+n) => i.val) h
    exact congrArg augmentedWindowEdge (P.property.2.2.2 d hd q hq h')

/-- No auxiliary edge is introduced by pattern encoding. -/
theorem firstBulkAugmentPattern_physical {n : ℕ} (G : FiniteBipartiteGraph n)
    (P : BipartitePattern G) : IsPhysicalWindowPattern G (firstBulkAugmentPattern G P) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
  exact ⟨⟨d,P.property.2.1 hd⟩,rfl⟩

/-- The exact original admissible coefficients in physical graph coordinates.
The sum handles every original presentation; it never chooses a coefficient
by inverting the encoding (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def firstBulkCanonicalGraphCoefficients
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (P : Finset RGPlanarPattern) {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (hP : ∀ p ∈ P, FirstBulkGraphContainsPattern G b u p) :
    BipartitePattern (completeWindowGraph (n+n)) → ℂ :=
  firstBulkPushforwardCoefficient
    (fun p : P => firstBulkAugmentPattern G (firstBulkGraphPattern G b u p.val (hP p.val p.property)))
    (fun p : P => (F.planarCoefficient β ξ p.val : ℂ))

/-- The support requirement for matching recovery follows from construction
for the original admissible coefficients. -/
theorem firstBulkCanonicalGraphCoefficients_supported
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (P : Finset RGPlanarPattern) {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (hP : ∀ p ∈ P, FirstBulkGraphContainsPattern G b u p) :
    WindowSupportedCoefficients G (firstBulkCanonicalGraphCoefficients F β ξ P G b u hP) := by
  exact firstBulkPushforwardCoefficient_supported G _ _
    (fun p => firstBulkAugmentPattern_physical G _)

end TiltedIsing.Impl.RG
