-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
public import TiltedIsing.Impl.RG.TorusFirstTreesSourceSaturation
import TiltedIsing.Impl.RG.TorusFirstTreesBulkIndex

/-! # Physical incidence in centred ultraviolet rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- A source orbit occurring at an input puts its physical black endpoint
in the quotient support of that input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_sourceOrbit_black_mem_support
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T S) {e : RGTorusEdgeOrbit T}
    (he : e ∈ torusFirstTreesInputSourceEdges p) :
    e.1.val ∈ torusFirstTreesInputSupport p := by
  have h : e.1.val ∈ rgTorusEdgeOrbitSupport e := Finset.mem_insert_self _ _
  cases p with
  | inl P =>
    exact Finset.mem_biUnion.mpr ⟨e, he, h⟩
  | inr f =>
    have hf : e = f.val := Finset.mem_singleton.mp he
    subst e
    exact h

/-- The edge set of a planar input projects to the source-edge set of its
physical quotient input, including the separate free-source branch. -/
theorem lastModeUV_projectInput_sourceEdges
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesPlanarInput) (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = Sum.map id Subtype.val q) :
    p.edges.image (rgPlanarEdgeOrbit T) = torusFirstTreesInputSourceEdges q := by
  cases p with
  | inl P =>
    cases q with
    | inl Q =>
      have hp : torusFirstTrees_projectPlanarPattern T P hi = Q := Sum.inl.inj hq
      exact (torusFirstStep_projectPlanarPattern_edges T P hi).symm.trans
        (congrArg Subtype.val hp)
    | inr f => cases hq
  | inr e =>
    cases q with
    | inl P => cases hq
    | inr f =>
      change ({e.val} : Finset (HexVertex × HexVertex)).image (rgPlanarEdgeOrbit T) = {f.val}
      rw [Finset.image_singleton, Sum.inr.inj hq]

/-- The exact torus factor is unchanged by turning off amplitudes on
edges absent from its list of source occurrences. -/
theorem lastModeUV_torusSourceFactor_congr
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T S) {A B : RGTorusEdgeOrbit T → ℂ}
    (h : ∀ e ∈ torusFirstTreesInputSourceEdges p, A e = B e) :
    torusFirstTreesInputSourceFactor A p = torusFirstTreesInputSourceFactor B p := by
  cases p with
  | inl P =>
    exact Finset.prod_congr rfl fun e he => congrArg Complex.exp (h e he)
  | inr e =>
    exact congrArg (fun z => Complex.exp z - 1) (h e.val (Finset.mem_singleton_self _))

/-- The analogous congruence on a planar input uses its original edges.
For a free input it compares the two source increments directly. -/
theorem lastModeUV_planarSourceFactor_congr
    (p : TorusFirstTreesPlanarInput) (E : Finset TorusFirstTreesPlanarSourceEdge)
    {A B : E → ℂ}
    (h : ∀ e ∈ p.edges, torusFirstTreesPlanarSource E A e = torusFirstTreesPlanarSource E B e) :
    p.sourceFactor E A = p.sourceFactor E B := by
  cases p with
  | inl P =>
    exact Finset.prod_congr rfl fun e he => congrArg Complex.exp (h e he)
  | inr e =>
    exact congrArg (fun z => Complex.exp z - 1) (h e.val (Finset.mem_singleton_self _))

/-- If the projected input misses all physical black source marks, its
torus increment vanishes, as does the original planar increment on every
period lift of the input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_sourceFactors_eq_zeroInput_of_noMark
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesPlanarInput) (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = Sum.map id Subtype.val q)
    (E : Finset TorusFirstTreesPlanarSourceEdge) (A : E → ℂ)
    (hmiss : ∀ f : E, (rgPlanarEdgeOrbit T f.val.val).1.val ∉ torusFirstTreesInputSupport q) :
    torusFirstTreesInputSourceFactor (torusFirstTreesProjectedSource T E A) q =
      torusFirstTreesInputSourceFactor (torusFirstTreesProjectedSource T E 0) q ∧
    ∀ d : rgPeriodLattice T.basis,
      (lastModeUVTranslateInput d.val p).sourceFactor E A =
        (lastModeUVTranslateInput d.val p).sourceFactor E 0 := by
  have hnone (e : RGTorusEdgeOrbit T) (he : e ∈ torusFirstTreesInputSourceEdges q) (f : E) :
      rgPlanarEdgeOrbit T f.val.val ≠ e :=
    fun hf => hmiss f (hf ▸ lastModeUV_sourceOrbit_black_mem_support q he)
  constructor
  · refine lastModeUV_torusSourceFactor_congr q fun e he => ?_
    unfold torusFirstTreesProjectedSource
    apply Finset.sum_congr rfl
    intro f _
    rw [ite_eq_right (hnone e he f), ite_eq_right (hnone e he f)]
  · intro d
    let p' := lastModeUVTranslateInput d.val p
    let hi' := lastModeUVTranslateInput_injOn T d p hi
    have hq' : p'.project T hi' = Sum.map id Subtype.val q :=
      (lastModeUVTranslateInput_project T d p hi).trans hq
    refine lastModeUV_planarSourceFactor_congr p' E fun e he => ?_
    have he' : rgPlanarEdgeOrbit T e ∈ torusFirstTreesInputSourceEdges q := by
      rw [← lastModeUV_projectInput_sourceEdges p' q hi' hq']
      exact Finset.mem_image_of_mem _ he
    unfold torusFirstTreesPlanarSource
    apply Finset.sum_congr rfl
    intro f _
    have hf : f.val.val ≠ e := fun h => hnone (rgPlanarEdgeOrbit T e) he' f (congrArg _ h)
    rw [ite_eq_right hf, ite_eq_right hf]

end TiltedIsing.Impl.Transfer
