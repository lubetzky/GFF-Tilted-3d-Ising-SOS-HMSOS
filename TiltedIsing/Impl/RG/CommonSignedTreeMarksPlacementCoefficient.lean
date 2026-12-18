-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacementSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordMonomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass

/-! # Monomial coefficients on the actual allocation carrier -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

local instance placementCoefficientFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The underlying monomial coefficient on a complete placed child.
The zero multiplicity uses the actual compensated interaction. -/
@[expose] noncomputable def correctionChildCoefficient
    (T : Packet8NativeTrajectoryAt hb hx w d) (μ : FirstBulkSourceMultiIndex)
    (n : ℕ) (z : Fin n → JetLeg × Pt) : ℂ :=
  if μ = 0 then T.outerInput.value n (fun j => (z j).1) (fun j => (z j).2)
  else
    let v := fun j => (correctionSite (z j)).1
    let k := if 2 ≤ n ∧ ∀ j, (z j).1.2 = JetMultiIndex.zero then
      initialEndpoint_orderingSign v *
        infraredFermiPhase T.outer.shell.p (fun j => (z j).1.1) (fun j => (z j).2)
      else 0
    k * T.bulk (Finset.univ.image v) μ

/-- Every ordered correction input is its monomial coefficient times
the precise share of that monomial assigned to the word. -/
theorem input_eq_correctionChildCoefficient
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    (l : SourceWord) (n : ℕ) (z : Fin n → JetLeg × Pt) :
    input T l n (fun j => (z j).1) (fun j => (z j).2) =
      correctionChildCoefficient T (counts l.get) n z * sourceWordFactor l.get := by
  cases l with
  | nil =>
    have hz : counts (List.nil : SourceWord).get = 0 := by simp [counts]
    simp [input, correctionChildCoefficient, sourceWordFactor, hz]
  | cons e es =>
    have hn : counts (e :: es).get ≠ 0 := by
      intro h
      have hd := counts_degree (e :: es).get
      simp [h, firstBulkSourceDegree_zero] at hd
    change firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es) n
      (fun j => (z j).1) (fun j => (z j).2) = _
    rw [firstStepOrderedSourceEndpoint_eq_monomialShare_of_markedNorm T.bulk a c R hR hW]
    simp only [correctionChildCoefficient, if_neg hn]
    rfl

/-- On a complete placement, the product of input coefficients with
the actual allocation factor has one ordering share on the alphabet
of pairs of a child and an edge. -/
theorem allocatedInputProduct_eq_monomial
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (l : SourceWord) (owner : Fin l.length → Fin r) (z : Fin (q+q+n) → JetLeg × Pt) :
    (sourceAllocationFactor owner : ℂ) * jetKernelOneStepInputProduct f
      (fun v a x => input T (subword l owner v) (f.words v).length a x) z =
      let μ := (↑(List.ofFn fun k => (owner k, l.get k)) :
        Multiset (Fin r × CoefficientRgEdge)).toFinsupp
      ((∏ v ∈ μ.support, ((μ v).factorial : ℂ)) / (l.length.factorial : ℂ)) *
        ∏ v, correctionChildCoefficient T (counts (subword l owner v).get)
          (f.words v).length (z ∘ (f.words v).get) := by
  dsimp only
  unfold jetKernelOneStepInputProduct
  have hchild (v : Fin r) :
      input T (subword l owner v) (f.words v).length
        (fun j => (z ((f.words v).get j)).1) (fun j => (z ((f.words v).get j)).2) =
      correctionChildCoefficient T (counts (subword l owner v).get)
        (f.words v).length (z ∘ (f.words v).get) *
          sourceWordFactor (subword l owner v).get :=
    input_eq_correctionChildCoefficient T a c R hR hW _ _ _
  simp_rw [hchild]
  rw [Finset.prod_mul_distrib]
  let W := ∏ v, correctionChildCoefficient T (counts (subword l owner v).get)
    (f.words v).length (z ∘ (f.words v).get)
  calc
    _ = ((sourceAllocationFactor owner : ℂ) *
        ∏ v, sourceWordFactor (subword l owner v).get) * W := by
      dsimp only [W]
      ac_rfl
    _ = _ := congrArg (fun u => u * W) (sourceAllocationFactor_mul_prod_wordFactor l owner)

end TiltedIsing.Impl.RG.P188
