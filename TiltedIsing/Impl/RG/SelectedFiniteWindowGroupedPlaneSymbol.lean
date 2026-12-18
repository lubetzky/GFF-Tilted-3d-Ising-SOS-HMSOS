-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLeafDirections
public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum

/-! # Transport of the plane symbol through signed word fibres -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters

private theorem hasSum_planeColourLeaf_of_setwise {I : Type*} [Countable I] {f : ℕ}
    (D : AdaptedInfraredCutoffData) (col : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (row : I → VM f 0) (v : VM f 0) (hMass : (∑' i, (row i).variation univ) < ⊤)
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (β : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) :
    HasSum (fun i => planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D col (row i) dirs β p)
      (planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D col v dirs β p) := by
  classical
  by_cases h : ∀ x, planeColourOfLabel D (β x) = col x
  · simp only [planeColourLeaf, if_pos h, planeLatticeLeaf, planeLeafSymbolTerm]
    let P := packet7C3Parameters D
    let μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane :=
      Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (β x) • p x)) finZeroElim
    let φ := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P (planeHalf_pos D) μ
    have hφ : Measurable φ := measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P (planeHalf_pos D) μ
    have hφbound (y : Pos f 0) : ‖φ y‖ ≤ 1 := (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P (planeHalf_pos D) μ y).le
    exact (receivingWord_hasSum_integral_of_setwise row v hMass.ne hSet φ hφ hφbound).mul_left _
  · simpa only [planeColourLeaf, if_neg h] using (hasSum_zero : HasSum (fun _ : I => (0 : ℂ)) 0)

private theorem hasSum_planeLabelTerm_of_setwise {I : Type*} [Countable I] {f : ℕ}
    (D : AdaptedInfraredCutoffData) (col : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (row : I → VM f 0) (v : VM f 0) (hMass : (∑' i, (row i).variation univ) < ⊤)
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) :
    HasSum (fun i => planeLabelTerm D (fun _ : I => f) (fun _ => col) (fun _ => dirs) row N i β p)
      (planeLabelTerm D (fun _ : Unit => f) (fun _ => col) (fun _ => dirs) (fun _ => v) N () β p) := by
  classical
  by_cases h : f = N
  · subst N
    simp only [planeLabelTerm, dite_true, Fin.cast_eq_self]
    apply hasSum_sum
    intro π _
    exact (hasSum_planeColourLeaf_of_setwise D col dirs row v hMass hSet (β ∘ π) (p ∘ π)).mul_left _
  · simpa only [planeLabelTerm, dite_eq_right h] using (hasSum_zero : HasSum (fun _ : I => (0 : ℂ)) 0)

/-- Grouping the signed plane rows by their ordered colours and receiver
jets preserves their plane symbol. The tests on each fibre are bounded
measurable Fourier phases. -/
theorem planeLeafSymbolInv_of_signedReceivingFibres
    {I : Type} [Countable I] (D : AdaptedInfraredCutoffData)
    (f : I → ℕ) (hf : ∀ i, Even (f i)) (hpos : ∀ i, 0 < f i)
    (col : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hd : ∀ i k, (dirs i k).length ≤ 2) (row : ∀ i, VM (f i) 0)
    (v : ∀ q : SectorWord 0, VM q.1 0) (j : ℕ) (c : ℕ → ℂ) (K : JetKernel D.shell.p) :
    let tag (i : I) : SelectedScalarInputWord :=
      ⟨⟨f i,hf i,hpos i⟩,fun k => (col i k,receiverJet (dirs i k) (hd i k))⟩
    let castRow (q : SelectedScalarInputWord) (i : {i // tag i = q}) : VM q.1.val 0 :=
      cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) i.property) (row i.val)
    let V (q : SelectedScalarInputWord) := v ⟨q.1.val,q.2,Fin.elim0⟩
    (∀ q, (∑' i, (castRow q i).variation univ) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun i => castRow q i E) (V q E)) →
    PlaneLeafSymbolInv D f col dirs row j c K →
    PlaneLeafSymbolInv D (fun q : SelectedScalarInputWord => q.1.val) (fun q => Prod.fst ∘ q.2)
      (fun q => selectedPlaneDirections ∘ q.2) V j c K := by
  classical
  intro tag castRow V hMass hSet hInv N β p hp hConserve
  let d (i : I) := selectedPlaneDirections ∘ (tag i).2
  let input (i : I) := c (N+2) * planeLabelTerm D f col d row (N+2) i β p
  have hInput : HasSum input (K.symbol (N+1) β p) := by
    refine (hInv N β p hp hConserve).congr_fun fun i => ?_
    exact congrArg (_ * ·) (planeLabelTerm_receiverJet D f col dirs hd row (N+2) i β p)
  refine (hInput.tsum_fiberwise tag).congr_fun fun q => ?_
  have hRead := (hasSum_planeLabelTerm_of_setwise D (Prod.fst ∘ q.2) (selectedPlaneDirections ∘ q.2)
    (castRow q) (V q) (hMass q) (hSet q) (N+2) β p).mul_left (c (N+2))
  have hFibre : ∀ (i : {i // tag i = q}), input i.val =
      c (N+2) * planeLabelTerm D (fun _ : {i // tag i = q} => q.1.val)
        (fun _ => Prod.fst ∘ q.2) (fun _ => selectedPlaneDirections ∘ q.2) (castRow q) (N+2) i β p := by
    rintro ⟨i,h⟩
    subst q
    rfl
  exact ((hRead.congr_fun fun i => hFibre i).tsum_eq).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
