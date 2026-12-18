-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatchWords
public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
import Mathlib.Tactic

/-! # Actual cross-input covariance and every balanced retained choice

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The covariance below is the selected-matrix contraction
of the actual fast Fourier kernel. All inputs have their own matrices
and sizes; overlap between inputs is allowed. Its Gram identity,
endpoint incidence and separate-colour injectivity are proved here.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Enumeration of the actual input/dimer pairs, retaining repetitions
of the same physical coordinate in different inputs. -/
noncomputable def firstTreePatchEnum (n : V → ℕ) :
    Fin (Fintype.card (Σ i : V, Fin (n i))) ≃ (Σ i : V, Fin (n i)) :=
  (Fintype.equivFin _).symm

/-- Finite covariance label of an original complete-word occurrence. -/
noncomputable def firstTreePatchSlotIndex (n : V → ℕ)
    (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    Fin (Fintype.card (Σ i : V, Fin (n i))) :=
  (firstTreePatchEnum n).symm (firstTreeInputSlotLabel (firstTreePatchWord n) j).1

/-- White-row coordinates of the complete input family. -/
noncomputable def firstTreePatchRows {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (j : Fin (Fintype.card (Σ i : V, Fin (n i)))) : ℤ × ℤ :=
  (firstTreePatchWhitePosition (S (firstTreePatchEnum n j).1)
    (firstTreePatchEnum n j).2).1

/-- Actual selected-matrix black forms of the complete input family. -/
noncomputable def firstTreePatchForms {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (j : Fin (Fintype.card (Σ i : V, Fin (n i)))) : CorrectGramBlackForm :=
  firstNodePatchForm (S (firstTreePatchEnum n j).1) D.weights (firstTreePatchEnum n j).2

/-- Actual transformed covariance between all inputs. No Gram vectors
enter this definition. -/
noncomputable def firstTreePatchCovariance {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff) :
    Matrix (Fin (Fintype.card (Σ i : V, Fin (n i))))
      (Fin (Fintype.card (Σ i : V, Fin (n i)))) ℂ :=
  firstTreeFastCovariance D (firstTreePatchRows S) (firstTreePatchForms S D)

/-- Entries are precisely the cross-input selected-matrix contractions. -/
theorem firstTreePatchCovariance_apply {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (i j : Fin (Fintype.card (Σ i : V, Fin (n i)))) :
    firstTreePatchCovariance S D i j =
      ∑ k, selectedPatchMatrix (S (firstTreePatchEnum n j).1) D.weights k
        (firstTreePatchEnum n j).2 * firstIntegrationFastKernel D
          (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black k) -
            firstTreePatchRows S i) :=
  firstNodePatchForm_covariance _ _ _ _

theorem firstTreeChoiceRole_black_colour {N : ℕ} (colour : Fin N → Bool)
    (E : Finset (Fin N)) (i : Fin N)
    (hi : firstTreeChoiceRole colour E i = .fastBlack) : colour i = true := by
  by_cases h : i ∈ E
  · simp only [firstTreeChoiceRole,if_pos h] at hi
    cases hc : colour i <;> simp_all
  · simp [firstTreeChoiceRole,h] at hi

theorem firstTreeChoiceRole_white_colour {N : ℕ} (colour : Fin N → Bool)
    (E : Finset (Fin N)) (i : Fin N)
    (hi : firstTreeChoiceRole colour E i = .fastWhite) : colour i = false := by
  by_cases h : i ∈ E
  · simp only [firstTreeChoiceRole,if_pos h] at hi
    cases hc : colour i <;> simp_all
  · simp [firstTreeChoiceRole,h] at hi

/-- Every balanced retained choice of every transformed-fat input family
has the physical support-tree bound. The covariance, Gram factors and
complete words are the actual ones, not positive replacement weights.
The only Gram premise is the reusable representation of the fixed
cutoff (supplied by `correctGramNode`). -/
theorem firstTreePatchChoice_le_supportProducts {r : ℕ} {n t : Fin (r+1) → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (a : ℝ) (ha : 0 ≤ a) (Cg u₀ : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    {d : ℕ}
    (e : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))) → GeneratorSpace d)
    (E : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))))
    (hbalance : firstTreeRoleCount
      (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) E)
      .fastWhite = firstTreeRoleCount
      (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) E)
      .fastBlack) (U : Finset (Fin (2*d))) :
    let role := firstTreeChoiceRole
      (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) E
    let family := firstTreeInputWordFamily (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    let u := fun j => W (firstTreePatchRows S (idx j))
    let v := fun j => B (firstTreePatchForms S D (idx j))
    ENNReal.ofReal ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (firstTreePatchCovariance S D)
        (family.insertion (firstTreeRoleVectors role idx idx e)))‖ ≤
      ENNReal.ofReal (firstTreeRoleExternalCost role hbalance family e u v U) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (firstTreeFastEndpointEdges D a)
            (firstTreePatchSupport (S (firstTreeLabelledParent T j)))
            (firstTreePatchSupport (S j.succ)) := by
  dsimp only
  let role := firstTreeChoiceRole
    (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) E
  let position := fun j => firstTreePatchLabelPosition S
    (firstTreeInputSlotLabel (firstTreePatchWord n) j)
  apply firstTreeRoleCoefficient_le_supportProducts role hbalance
    (firstTreePatchCovariance S D) (firstTreeInputWordFamily (firstTreePatchWord n))
    (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) e
    (fun j => W (firstTreePatchRows S (firstTreePatchSlotIndex n j)))
    (fun j => B (firstTreePatchForms S D (firstTreePatchSlotIndex n j)))
    (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun i j _ _ => hgram.1 _ _) U position
    (fun i => firstTreePatchSupport (S i)) (firstTreePatchEdges D a)
    (firstTreePatchEdges_symm D a)
  · intro i hi j hj hij
    apply firstTreePatchSlotPosition_injOn S true
      (firstTreeChoiceRole_black_colour _ E i hi)
      (firstTreeChoiceRole_black_colour _ E j hj) hij
  · intro i hi j hj hij
    apply firstTreePatchSlotPosition_injOn S false
      (firstTreeChoiceRole_white_colour _ E i hi)
      (firstTreeChoiceRole_white_colour _ E j hj) hij
  · exact firstTreePatchSlotPosition_mem S
  · intro i j hi hj
    have hcᵢ := firstTreeChoiceRole_black_colour _ E i hi
    have hcⱼ := firstTreeChoiceRole_white_colour _ E j hj
    change ENNReal.ofReal ‖correctGramCovariance D
      (firstTreePatchForms S D (firstTreePatchSlotIndex n j))
      (firstTreePatchRows S (firstTreePatchSlotIndex n i))‖ ≤ _
    dsimp only [firstTreePatchForms,firstTreePatchRows,firstTreePatchSlotIndex]
    rw [(firstTreePatchEnum n).apply_symm_apply,
      (firstTreePatchEnum n).apply_symm_apply]
    simpa only [position,firstTreePatchLabelPosition,hcᵢ,hcⱼ,
      Bool.false_eq_true,if_true,if_false] using
      firstTreePatchCovariance_edge
        (S (firstTreeInputSlotLabel (firstTreePatchWord n) j).1.1) D a ha
        (firstTreeInputSlotLabel (firstTreePatchWord n) j).1.2
        (firstTreePatchWhitePosition
          (S (firstTreeInputSlotLabel (firstTreePatchWord n) i).1.1)
          (firstTreeInputSlotLabel (firstTreePatchWord n) i).1.2)

end TiltedIsing.Impl.RG
