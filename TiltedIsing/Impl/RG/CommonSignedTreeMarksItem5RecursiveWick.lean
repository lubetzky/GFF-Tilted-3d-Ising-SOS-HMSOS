-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveChild

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBirth
import Mathlib.Tactic

/-! # Factoring an actual centered Wick address into recursive operands -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

variable {r q n : ℕ}
variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
variable {D : KernelChart} {j : ℕ}

/-- Fixed scalar at a complete centered Wick mark. All descendant queries
are in `childRequests`. The covariance uses only the orientation of the
component and the complete signed fibres at the original center. -/
noncomputable def wickFactor (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
  let orientation (h : Hist j) (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (i : Fin (r + 1)) :=
    (item5CenteredChild a mask ((Item5CenteredState.localState D).component h γ
      (subword e addr.1 i) (addr.2.2.2.1 i (Finset.mem_univ i))) i pos).1
  let C := item5CenteredCovariance g (orientation H Γ) pos
  let C' := item5CenteredCovariance g' (orientation H' Γ') pos
  (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a *
    (∏ i, ((subword e addr.1 i).length.factorial : ℂ)) *
    ((a.wickSign * (contractionHistorySign addr.2.1.2.val : ℂ)) *
      (∫ u in Set.Icc (fun _ : addr.2.1.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a addr.2.1 u C C' addr.2.2.2.2) *
      (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n)))

/-- A complete centered signed atom factors through only the original
incoming coefficient slots. Each unchanged sibling and the selected
marked child can now be substituted independently. -/
theorem coefficient_eq_wickFactor_mul_requests
    (addr : Item5CenteredAddress a e) (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let U (K : Item5CenteredState D) (h : Hist j)
        (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
        (f : SourceWord) (_ : Fin (r + 1)) (c : Item5InputComponent) := K.component h γ f c
    addr.coefficient mask g g' (U V H Γ) (U W H' Γ') l x =
      addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x *
        ∏ i, ((addr.childRequests (D := D) H H' Γ Γ' mask l x i).map
          (Item5ChildRequest.eval (fun s => s.read V) (fun s => s.read W)
            (fun s => s.read W - s.read V))).sum := by
  intro U
  let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
  let T (K : Item5CenteredState D) (h : Hist j)
      (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (i : Fin (r + 1)) :=
    K.component h γ (subword e addr.1 i) (addr.2.2.2.1 i (Finset.mem_univ i))
  have hOrientation (K : Item5CenteredState D) (h : Hist j)
      (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
      (fun i => (item5CenteredChild a mask (T K h γ i) i pos).1) =
        fun i => (item5CenteredChild a mask (T (Item5CenteredState.localState D) h γ i) i pos).1 := by
    funext i
    apply item5_centeredChild_orientation_congr
    exact K.component_slopeTag_eq _ h h γ γ _ _
  simp_rw [addr.sum_childRequests V W H H' Γ Γ' mask l x]
  unfold coefficient wickFactor
  dsimp only
  change _ * item5CenteredAtom a addr.2.1 mask g g' (T V H Γ) (T W H' Γ') pos addr.2.2.2.2 = _
  rw [item5_centeredAtom_eq_children_mul]
  simp only [hOrientation V H Γ, hOrientation W H' Γ', T, pos, childSlot]
  ring

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
