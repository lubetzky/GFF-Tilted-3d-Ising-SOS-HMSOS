-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
import Mathlib.Tactic

/-! # Root the incident torus allocations at the first physical source -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal Classical

/-- The black endpoint of any incident orbit is in the full physical input
footprint, for an original interaction and for a free source edge. -/
theorem torusFirstTreesInputSupport_mem_of_sourceOrbit
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    (e : RGTorusEdgeOrbit T) (he : e ∈ torusFirstTreesInputSourceEdges p) :
    e.1.val ∈ torusFirstTreesInputSupport p := by
  rcases p with P | a
  · exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self _ _⟩
  · have h : e = a.val := Finset.mem_singleton.mp he
    subst e
    exact Finset.mem_insert_self _ _

/-- Sum a native tuple estimate on the incident allocation carrier using
the first physical source. No volume factor or source-image enumeration is
needed on the torus. Both factorials survive, including the unary order. -/
theorem vacuumTreeSplit_torusAllocated_mass_le_of_tupleBounds
    (T : RGTorusShape) {E : Finset CoefficientRgEdge} {m k : ℕ}
    (word : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (line : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ x y, line x y = line y x) {η : ℝ} (hη : 0 < η)
    (G d : ℝ≥0∞) (hline : ∀ x, (∑' y, line x y) ≤ G)
    (hactivity : ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) (torusFirstTreesInputSupport p)
      else 0) ≤ d)
    (hbranch : 4 * (G*d / ENNReal.ofReal η) ≤ 1/4) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let U := {p : Fin (k+1) → TorusFirstTreesInput T J // VacuumTorusAllocationIncident word owner p}
    ∀ (I : U → Type*) (row : (p : U) → I p → ℂ),
      (∀ p : U, (∑' h : I p, ENNReal.ofReal ‖row p h‖) ≤
        firstTreePatternTupleWeight torusFirstTreesInputSupport activity line p.val /
          ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞)) →
      (∑' i : Σ p : U, I p, ENNReal.ofReal ‖row i.1 i.2‖) ≤
        d * (1/4)^k / ((m+1).factorial : ℝ≥0∞) := by
  intro J U I row hrow
  let rootEdge := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (word 0).val)
  let x := rootEdge.1.val
  let mass (p : Fin (k+1) → TorusFirstTreesInput T J) :=
    firstTreePatternTupleWeight torusFirstTreesInputSupport activity line p /
      ((k+1).factorial : ℝ≥0∞) * (if x ∈ torusFirstTreesInputSupport (p (owner 0)) then 1 else 0)
  have hm (p : U) : x ∈ torusFirstTreesInputSupport (p.val (owner 0)) :=
    torusFirstTreesInputSupport_mem_of_sourceOrbit _ rootEdge (p.property.1 0)
  have h (p : U) : (∑' j : I p, ENNReal.ofReal ‖row p j‖) ≤
      mass p.val / ((m+1).factorial : ℝ≥0∞) := by
    simpa only [mass, if_pos (hm p), mul_one] using hrow p
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' p : U, mass p.val / ((m+1).factorial : ℝ≥0∞) := ENNReal.tsum_le_tsum h
    _ ≤ ∑' p : Fin (k+1) → TorusFirstTreesInput T J, mass p / ((m+1).factorial : ℝ≥0∞) :=
      ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun p => mass p / ((m+1).factorial : ℝ≥0∞))
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      apply mul_le_mul_of_nonneg_right _ bot_le
      refine (vacuumTreeSplit_fixedOwner_rootedOrder_le k (owner 0) torusFirstTreesInputSupport
        activity line hsymm η hη G d hline hactivity x).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hbranch k) bot_le

end TiltedIsing.Impl.RG.Packet3

