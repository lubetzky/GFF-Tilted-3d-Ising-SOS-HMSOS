-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshAtom
import TiltedIsing.Impl.Reference.PositionQuadraticMeshWord
import Mathlib.Tactic

/-! # Reading a restored quadratic contact atom -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A restored quadratic Dirac atom integrates the pinned mesh test
against its amplitude, with one Haar area. -/
theorem nativePositionQuadraticMeshRead_pairAtom (c L T : ℝ) [Fact (0 < T)] (w : ℤˣ)
    (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L)
    (a : ℂ) (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2)) (α : ℂ) :
    let K := nativePositionQuadraticMeshRead c L w axis
    K (nativeSuccessorPairedJetWord c L T a β dirs
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) α)) =
      (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a K β
        (fun i => (dirs i).map ![(1,0),(0,1)]) 0 * α := by
  intro K
  have h := (nativePositionQuadraticMeshRead_pairedWord_eq_pinned c L T a w axis hMode β dirs
    (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) α)).2
  dsimp only at h
  rw [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', ← mul_assoc] at h
  exact h

/-- The diagonal mass or slope mesh of a restored canonical atom is
its amplitude times the corresponding finite-volume readout factor. -/
theorem nativePositionQuadraticMeshRead_canonicalPairAtom
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (w : ℤˣ) (χ : Bool) (axis contact : Option (Fin 2)) (α : ℂ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let dirs := nativePositionQuadraticContactDirs (contact.map fun i => (1, i))
    nativePositionQuadraticMeshRead c L w axis
      (nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors χ) dirs
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) α)) =
      (if χ = decide (w = 1) ∧ axis = contact then
        if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I else ((s * Q.sqrtDisc : ℝ) : ℂ)
       else 0) * α := by
  intro c s T Q a dirs
  rw [nativePositionQuadraticMeshRead_pairAtom c L T w axis hMode a
    (nativePositionLocalPairColors χ) dirs α]
  exact congrArg (· * α) (nativePositionQuadraticMeshRead_canonicalAtom D hL hMode w χ axis contact)

/-- A diagonal quadratic mesh has zero read on the other exterior
degrees. The proof stays on the retained coordinates of the mesh. -/
theorem nativePositionQuadraticMeshRead_pairedJetWord_eq_zero_of_degree_ne
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (j : ℕ) (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,w) ∈ lowShellModes c L j)
    (hf : f ≠ 2) (a : ℂ) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativePositionQuadraticMeshRead c L w axis (nativeSuccessorPairedJetWord c L T a β dirs U) = 0 := by
  simpa using nativePositionQuadraticMeshRead_of_maskedPairCoords c L T j w axis hMode
    (Finset.univ : Finset Unit) (fun _ => nativeSuccessorPairedJetWord c L T a β dirs U) 0 0
    (fun u hu _ _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton, zero_mul]
      exact nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs U
        (by rw [hu]; exact fun h => hf h.symm))

/-- A quadratic atom of either exterior order is invisible to a diagonal
mesh if neither of those orders supplies the tested chirality. -/
theorem nativePositionQuadraticMeshRead_pairAtom_eq_zero_of_colors
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (w : ℤˣ) (axis : Option (Fin 2)) (β : Fin 2 → Bool × Bool)
    (hForward : ¬ (β 0 = (decide (w = 1), true) ∧ β 1 = (decide (w = 1), false)))
    (hReverse : ¬ (β 0 = (decide (w = 1), false) ∧ β 1 = (decide (w = 1), true)))
    (dirs : Fin 2 → List (Fin 2)) (α : ℂ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    nativePositionQuadraticMeshRead c L w axis
      (nativeSuccessorPairedJetWord c L T a β dirs
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) α)) = 0 := by
  intro c s T Q a
  rw [nativePositionQuadraticMeshRead_pairAtom c L T w axis hMode a β dirs α]
  let d : Fin 2 → List (ℝ × ℝ) := fun i => (dirs i).map ![(1,0),(0,1)]
  let X := ExteriorAlgebra.ιMulti ℂ 2 (fun i => nativeOrdinaryOccurrenceJet c L T a (β i) (d i) 0)
  have hProbe (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      (T : ℂ)^2 * nativeSourceProbe c L n w w X = 0 := by
    change (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c L T a (nativeSourceProbe c L n w w) β d 0 = 0
    simpa only [ite_eq_right hForward, ite_eq_right hReverse, mul_zero] using
      nativePositionSourceProbe_pairJet_area D hL n (hMode n hn) w β d 0
  have h00 := hProbe (0,0) (by simp)
  have h01 := hProbe (0,-1) (by simp)
  have h10 := hProbe (-1,0) (by simp)
  have h11 := hProbe (-1,-1) (by simp)
  change ((T : ℂ)^2 * nativePositionQuadraticMeshRead c L w axis X) * α = 0
  rcases axis with _ | axis
  · simp only [nativePositionQuadraticMeshRead, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, mul_left_comm ((T : ℂ)^2), mul_add, h00, h01, h10, h11, add_zero, mul_zero, zero_mul]
  · fin_cases axis <;>
      simp [nativePositionQuadraticMeshRead, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.add_apply, smul_eq_mul, mul_left_comm ((T : ℂ)^2), mul_sub, mul_add, h00, h01, h10, h11]

end TiltedIsing.Impl.Reference.Packet7R1
