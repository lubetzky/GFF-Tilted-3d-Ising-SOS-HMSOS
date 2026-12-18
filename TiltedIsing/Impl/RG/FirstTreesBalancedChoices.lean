-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesFieldRoles
public import TiltedIsing.Impl.RG.TruncatedExpectationPhysical
import Mathlib.Tactic

/-! # Balanced role choices are the actual physical-source cumulants

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The canonical role enumeration
transports the original input words to the three-block carrier.
The theorem identifies the actual normalized Berezin cumulants before
any bound or external-coefficient extraction.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Actual source vector of an occurrence with its chosen role. The
physical labels may repeat across different occurrences. -/
@[expose] noncomputable def firstTreeRoleVectors {N m d : ℕ}
    (role : Fin N → FirstTreeFieldRole) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (i : Fin N) : GeneratorSpace m × GeneratorSpace d :=
  match role i with
  | .fastBlack => (blackVector (b i),0)
  | .fastWhite => (whiteVector (w i),0)
  | .external => (0,e i)

/-- The role-labelled original vectors become exactly the physical black/white/external source vectors after the canonical
balanced enumeration. -/
theorem firstTreeRoleVectors_canonical {N m d : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) :
    firstTreeRoleVectors role b w e ∘ firstTreeBalancedRoleEnum role h =
      gaussianPhysicalSourceVectors
        (fun i => b (firstTreeBalancedRoleEnum role h
          (Fin.castAdd (firstTreeRoleCount role .external)
            (Fin.castAdd (firstTreeRoleCount role .fastBlack) i))))
        (fun i => w (firstTreeBalancedRoleEnum role h
          (Fin.castAdd (firstTreeRoleCount role .external)
            (Fin.natAdd (firstTreeRoleCount role .fastBlack) i))))
        (fun i => e (firstTreeBalancedRoleEnum role h
          (Fin.natAdd (firstTreeRoleCount role .fastBlack+firstTreeRoleCount role .fastBlack) i))) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, firstTreeRoleVectors,
        firstTreeBalancedRoleEnum_black, gaussianPhysicalSourceVectors, Fin.append_left]
    · simp only [Function.comp_apply, firstTreeRoleVectors,
        firstTreeBalancedRoleEnum_white, gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, firstTreeRoleVectors,
      firstTreeBalancedRoleEnum_external, gaussianPhysicalSourceVectors, Fin.append_right]

section Cumulant
variable {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
variable (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
variable (role : Fin N → FirstTreeFieldRole)
variable (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
variable (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d)

/-- Equality of the original role-labelled complete-vertex Berezin
cumulant and its canonical balanced physical-source representation.
Original generator order and all fermionic signs are unchanged. -/
theorem firstTreeBalancedChoice_cumulant :
    gaussianCovarianceJointCumulant C (a.insertion (firstTreeRoleVectors role b w e)) =
      gaussianCovarianceJointCumulant C
        ((firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)).insertion
          (gaussianPhysicalSourceVectors
            (fun i => b (firstTreeBalancedRoleEnum role h
              (Fin.castAdd (firstTreeRoleCount role .external)
                (Fin.castAdd (firstTreeRoleCount role .fastBlack) i))))
            (fun i => w (firstTreeBalancedRoleEnum role h
              (Fin.castAdd (firstTreeRoleCount role .external)
                (Fin.natAdd (firstTreeRoleCount role .fastBlack) i))))
            (fun i => e (firstTreeBalancedRoleEnum role h
              (Fin.natAdd (firstTreeRoleCount role .fastBlack+firstTreeRoleCount role .fastBlack) i))))) := by
  rw [← firstTreeRoleVectors_canonical]
  congr 1
  funext i
  exact (firstTreeOccurrenceRelabel_insertion a (firstTreeBalancedRoleEnum role h)
    (firstTreeRoleVectors role b w e) i).symm

end Cumulant

end TiltedIsing.Impl.RG
