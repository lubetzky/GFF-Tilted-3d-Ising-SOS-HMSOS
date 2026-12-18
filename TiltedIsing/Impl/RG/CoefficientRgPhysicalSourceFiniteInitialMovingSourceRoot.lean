-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingActiveMark

/-! # Rooting the ultraviolet derivative at the marked input edge -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge

/-- Both incidences of an active source edge belong to its original
input support, for interaction inputs and free-source inputs alike
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_edgeSupport_subset_inputSupport
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {i : TorusFirstTreesInput T J}
    {e : RGTorusEdgeOrbit T} (he : e ∈ torusFirstTreesInputSourceEdges i) :
    rgTorusEdgeOrbitSupport e ⊆ torusFirstTreesInputSupport i := by
  cases i with
  | inl P =>
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩
  | inr f =>
    have h : e = f.val := Finset.mem_singleton.mp he
    subst e
    exact Finset.Subset.refl _

/-- A one-edge derivative vanishes unless the marked triangle belongs
to the union of the original input supports. This lets the rooted
summation select its input root before summing the exterior outputs
(the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingSiteTuple_deriv_eq_zero_of_not_mem_inputFootprint
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (input : Fin r → TorusFirstTreesInput T J) (base : TorusFirstTreesInput T J → ℂ)
    (e : RGTorusEdgeOrbit T) (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (hr : root ∈ rgTorusEdgeOrbitSupport e)
    (hno : root ∉ Finset.univ.biUnion fun j => torusFirstTreesInputSupport (input j))
    (U : Finset (Fin (2*d))) :
    deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW
      out input base (fun f => if f = e then t else 0) U) 0 = 0 := by
  simp only [torusFirstTreesMovingSiteTupleCoefficient]
  rw [(torusFirstTreesMovingSiteTuple_hasDerivAt_singleMark w y fast slow rB rW out input
    (fun j => base (input j)) e U).deriv]
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro h
  exact hno (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, torusFirstTrees_edgeSupport_subset_inputSupport h.1 hr⟩)

end TiltedIsing.Impl.RG
