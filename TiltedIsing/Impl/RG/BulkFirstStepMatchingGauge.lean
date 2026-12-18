-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import Mathlib.Tactic

/-! # Vertex gauge for the exact plane matching observable

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The interaction polynomial is independent
of the source. A source shift on all edges incident to a vertex therefore
multiplies the actual matching observable and its integral by `exp t`.
The physical window must contain the vertex's full star to represent this
shift. This is a typing condition on a finite representation of a local
source shift, not a smallness or nonvanishing hypothesis.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory

/-- The source shift at a black or white physical window vertex. -/
def firstBulkWindowGaugeShift {n : ℕ} (G : FiniteBipartiteGraph n)
    (a : WindowEdge G → ℂ) (v : Fin n ⊕ Fin n) (t : ℂ) : WindowEdge G → ℂ :=
  fun e => a e + if Sum.inl e.val.1 = v ∨ Sum.inr e.val.2 = v then t else 0

/-- A finite physical graph contains every edge incident to the chosen
black or white vertex. The condition concerns the geometry alone. -/
def FirstBulkWindowFullStar {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) : Fin n ⊕ Fin n → Prop
  | .inl i => ∀ q, honeycomb.Adj (blackVertex (b i)) (whiteVertex q) →
      ∃ j, u j = q ∧ (i,j) ∈ G.edges
  | .inr j => ∀ p, honeycomb.Adj (blackVertex p) (whiteVertex (u j)) →
      ∃ i, b i = p ∧ (i,j) ∈ G.edges

/-- Every complete matching occupies exactly one represented edge at
a vertex whose full star lies in the physical window. -/
theorem firstBulkWindowRecord_unique_incident {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (v : Fin n ⊕ Fin n)
    (hv : FirstBulkWindowFullStar G b u v) (M : Dimers.PlaneHoneycombMatching) :
    ∃! e : WindowEdge G, e ∈ planeWindowRecord G b u M ∧
      (Sum.inl e.val.1 = v ∨ Sum.inr e.val.2 = v) := by
  cases v with
  | inl i =>
    obtain ⟨r,hr⟩ := (honeycomb_adj_black_iff _ _).mp (M.adjacent (blackVertex (b i)))
    obtain ⟨j,hj,he⟩ := hv (honeycombNeighborCoord (b i) r)
      ((honeycomb_adj_black_iff _ _).mpr ⟨r,rfl⟩)
    let e : WindowEdge G := ⟨(i,j),he⟩
    have hem : e ∈ planeWindowRecord G b u M := by
      apply (mem_planeWindowRecord G b u M e).mpr
      change M.mate (blackVertex (b i)) = whiteVertex (u j)
      rw [hj]
      exact hr
    refine ⟨e,⟨hem,Or.inl rfl⟩,?_⟩
    intro f hf
    have hi : f.val.1 = i := by simpa using hf.2
    exact (planeWindowRecord_partial G b u M).1 f hf.1 e hem hi
  | inr j =>
    obtain ⟨r,hr⟩ := (honeycomb_adj_white_iff _ _).mp (M.adjacent (whiteVertex (u j)))
    have ha : honeycomb.Adj
        (blackVertex (honeycombWhiteNeighborCoord (u j) r)) (whiteVertex (u j)) := by
      rw [← hr]
      exact (M.adjacent (whiteVertex (u j))).symm
    obtain ⟨i,hi,he⟩ := hv (honeycombWhiteNeighborCoord (u j) r) ha
    let e : WindowEdge G := ⟨(i,j),he⟩
    have hem : e ∈ planeWindowRecord G b u M := by
      apply (mem_planeWindowRecord G b u M e).mpr
      change M.mate (blackVertex (b i)) = whiteVertex (u j)
      rw [hi,← hr,M.involutive]
    refine ⟨e,⟨hem,Or.inr rfl⟩,?_⟩
    intro f hf
    have hj : f.val.2 = j := by simpa using hf.2
    exact (planeWindowRecord_partial G b u M).2 f hf.1 e hem hj

/-- The exact source sum gains `t` once at a complete-matching vertex. -/
theorem firstBulkWindowRecordSource_gauge {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (v : Fin n ⊕ Fin n)
    (hv : FirstBulkWindowFullStar G b u v) (M : Dimers.PlaneHoneycombMatching)
    (a : WindowEdge G → ℂ) (t : ℂ) :
    windowRecordSource G (firstBulkWindowGaugeShift G a v t) (planeWindowRecord G b u M) =
      windowRecordSource G a (planeWindowRecord G b u M) + t := by
  obtain ⟨e,he,hunique⟩ := firstBulkWindowRecord_unique_incident G b u v hv M
  have hs : (∑ f : WindowEdge G,
      if f ∈ planeWindowRecord G b u M ∧
        (Sum.inl f.val.1 = v ∨ Sum.inr f.val.2 = v) then t else 0) = t := by
    rw [Finset.sum_eq_single e]
    · exact if_pos he
    · intro f _ hfe
      exact if_neg (fun hf => hfe (hunique f hf))
    · simp
  unfold windowRecordSource firstBulkWindowGaugeShift
  have hsplit (f : WindowEdge G) :
      (if f ∈ planeWindowRecord G b u M then
        a f + if Sum.inl f.val.1 = v ∨ Sum.inr f.val.2 = v then t else 0 else 0) =
      (if f ∈ planeWindowRecord G b u M then a f else 0) +
      (if f ∈ planeWindowRecord G b u M ∧
        (Sum.inl f.val.1 = v ∨ Sum.inr f.val.2 = v) then t else 0) := by
    split_ifs <;> simp_all
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib,hs]

/-- The full matching observable retains its vertex gauge factor, for
arbitrary interaction coefficients and complex sources (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstBulkWindowMatchingObservable_gauge {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (v : Fin n ⊕ Fin n)
    (hv : FirstBulkWindowFullStar G b u v)
    (c : BipartitePattern (completeWindowGraph (n+n)) → ℂ)
    (a : WindowEdge G → ℂ) (t : ℂ) (M : Dimers.PlaneHoneycombMatching) :
    windowPatternSourceObservable G c (firstBulkWindowGaugeShift G a v t)
        (planeWindowRecord G b u M) =
      Complex.exp t * windowPatternSourceObservable G c a (planeWindowRecord G b u M) := by
  unfold windowPatternSourceObservable
  rw [firstBulkWindowRecordSource_gauge G b u v hv M a t,Complex.exp_add]
  ring

/-- Integrating the exact matching observable preserves the same gauge
factor; no division by the generating function is used. -/
theorem firstBulkWindowMatchingIntegral_gauge {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (v : Fin n ⊕ Fin n)
    (hv : FirstBulkWindowFullStar G b u v)
    (c : BipartitePattern (completeWindowGraph (n+n)) → ℂ)
    (a : WindowEdge G → ℂ) (t : ℂ) (μ : Measure Dimers.PlaneHoneycombMatching) :
    (∫ M, windowPatternSourceObservable G c (firstBulkWindowGaugeShift G a v t)
        (planeWindowRecord G b u M) ∂μ) =
      Complex.exp t * ∫ M, windowPatternSourceObservable G c a (planeWindowRecord G b u M) ∂μ := by
  simp_rw [firstBulkWindowMatchingObservable_gauge G b u v hv c a t]
  exact integral_const_mul _ _

/-!
## Helper exact matching gauge factor

```lean
theorem firstBulkWindowMatchingIntegral_gauge {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (v : Fin n ⊕ Fin n)
    (hv : FirstBulkWindowFullStar G b u v)
    (c : BipartitePattern (completeWindowGraph (n+n)) → ℂ)
    (a : WindowEdge G → ℂ) (t : ℂ) (μ : Measure Dimers.PlaneHoneycombMatching) :
    (∫ M, windowPatternSourceObservable G c (firstBulkWindowGaugeShift G a v t)
        (planeWindowRecord G b u M) ∂μ) =
      Complex.exp t * ∫ M, windowPatternSourceObservable G c a (planeWindowRecord G b u M) ∂μ
```

* Theorem 5.13 [`thm:bulk-first-step`]: arbitrary `c,a,μ` give the original exact matching
  observable; no effective coefficient is assumed locally gauge covariant.
* Vertex: `v` ranges over both colors; `hv` says the finite representation
  contains all three incident physical edges, needed to represent the shift.
* Gauge parameter: every complex `t`, with no logarithm or division.
* Conclusion: the exact integral gains the factor `Complex.exp t`.
* Scope: this is a helper for the gauge consequence. It does not identify
  the canonical first-integration action with this matching observable and
  is not the declaration of either requested source node.
-/

end TiltedIsing.Impl.RG
