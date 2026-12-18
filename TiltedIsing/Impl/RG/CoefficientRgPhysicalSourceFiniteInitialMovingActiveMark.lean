-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingMark
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialChartFibre

/-! # Active moving marks on the common lift

The common lift preserves both the chosen source edge and the distinction
between interaction and bare-source vertices (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped Classical

/-- The marked quotient orbit occurs in the projected vertex exactly when
its physical edge occurs in the lifted vertex. -/
theorem MovingSourceInputProjectsInChart.mark_mem_iff
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {S : Set HexVertex}
    {p : RGPlanarPattern ⊕ FirstSourceEdge} {q : TorusFirstTreesInput T J}
    (h : MovingSourceInputProjectsInChart S p q)
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (e : FirstSourceEdge) (heS : (torusFirstStepSourceEdge e).1 ∈ S) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) ∈ torusFirstTreesInputSourceEdges q ↔
      p.elim (fun P => e ∈ movingSourcePatternEdges P) (fun f => e = f) := by
  cases p with
  | inl P =>
    obtain ⟨hP, hi, rfl⟩ := h
    exact torusFirstStep_projectedMark_mem_iff T P e hS hP heS hi
  | inr f =>
    obtain ⟨hfS, hf, rfl⟩ := h
    rw [torusFirstTreesInputSourceEdges, Finset.mem_singleton]
    exact torusFirstStep_projectedSourceOrbit_eq_iff T hS e f heS hfS

/-- The chart preserves which vertices can occur at an ordinary slot. -/
theorem MovingSourceInputProjectsInChart.isLeft_iff
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {S : Set HexVertex}
    {p : RGPlanarPattern ⊕ FirstSourceEdge} {q : TorusFirstTreesInput T J}
    (h : MovingSourceInputProjectsInChart S p q) : q.isLeft ↔ p.isLeft := by
  cases p <;> obtain ⟨_, _, rfl⟩ := h <;> rfl

/-- The derivative of the exact moving tuple in one orbit direction is
the sum of the original signed coefficient over its active marked slots. -/
theorem torusFirstTreesMovingSiteTuple_hasDerivAt_singleMark
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (q : Fin r → TorusFirstTreesInput T J) (coef : Fin r → ℂ)
    (E : RGTorusEdgeOrbit T) (U : Finset (Fin (2*d))) :
    let G := torusFirstTreesMovingSiteCovariance T y fast
    let X v := torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (q v)) (coef v)
    let z := (monomialBasis d).coord U (gaussianCovarianceJointCumulant G X)
    HasDerivAt (fun t : ℂ => (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun v =>
      torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (q v))
        (coef v * torusFirstTreesInputSourceFactor (fun f => if f = E then t else 0) (q v)))))
      (∑ v : Fin r, if E ∈ torusFirstTreesInputSourceEdges (q v) ∧
        ∀ j ≠ v, (q j).isLeft then z else 0) 0 := by
  intro G X z
  let a (f : RGTorusEdgeOrbit T) : ℂ := if f = E then 1 else 0
  have h := torusFirstTreesMovingSiteTuple_hasDerivAt_zero w y fast slow rB rW out q coef a U
  dsimp only at h
  have ha (t : ℂ) (f : RGTorusEdgeOrbit T) : t * a f = if f = E then t else 0 := by
    by_cases hf : f = E <;> simp [a, hf]
  simp_rw [ha] at h
  change HasDerivAt _ ((∑ v : Fin r, (∏ j ∈ Finset.univ.erase v,
    torusFirstTreesInputSourceFactor 0 (q j)) *
    ∑ f ∈ torusFirstTreesInputSourceEdges (q v), a f) * z) 0 at h
  convert h using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [a]
  rw [torusFirstTrees_singleMark_slotFactor]
  split <;> simp

/-- On a common lift the active slot index in the moving derivative
is exactly the physical one. The two sets of slots are identified
before any summation over lifts or orders. -/
theorem MovingSourceInputProjectsInChart.activeMarkSlots_eq
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {S : Set HexVertex}
    {r : ℕ} {p : Fin r → RGPlanarPattern ⊕ FirstSourceEdge}
    {q : Fin r → TorusFirstTreesInput T J}
    (h : ∀ j, MovingSourceInputProjectsInChart S (p j) (q j))
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (e : FirstSourceEdge) (heS : (torusFirstStepSourceEdge e).1 ∈ S) :
    (Finset.univ.filter fun v => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) ∈
      torusFirstTreesInputSourceEdges (q v) ∧ ∀ j ≠ v, (q j).isLeft) =
    Finset.univ.filter fun v => (p v).elim (fun P => e ∈ movingSourcePatternEdges P)
      (fun f => e = f) ∧ ∀ j ≠ v, (p j).isLeft := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, (h v).mark_mem_iff hS e heS]
  simp_rw [fun j => (h j).isLeft_iff]

end TiltedIsing.Impl.RG
