-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteUnitSource
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedInputLimit

/-! # Share the ordinary exhaustion with the factored unit column -/

public section

open Filter Topology

namespace TiltedIsing.Impl.RG.Packet3

variable {D : KernelChart}

private theorem Item5CenteredState.ordinaryField_eq_of_ordinary_eq {j : ℕ}
    (V W : Item5CenteredState D) (h : V.ordinary = W.ordinary)
    (H : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : LatticeWindow) (g : JetKernelOneStepPairingData D.p) :
    V.ordinaryField H Γ F g = W.ordinaryField H Γ' F g := by
  have hinput : V.ordinaryInput H = W.ordinaryInput H := by
    simp only [Item5CenteredState.ordinaryInput, h]
  have hcomp : V.component H Γ [] = W.component H Γ' [] := by
    funext c
    cases c <;> simp only [Item5CenteredState.component, Item5CenteredState.prepared,
      KernelChart.sourceInput, h, hinput]
  have hrow : V.unalternated H Γ F g [] = W.unalternated H Γ' F g [] := by
    have hword {r : ℕ} (owner : Fin ([] : SourceWord).length → Fin r) (i : Fin r) :
        subword [] owner i = [] := by
      simp [subword]
    funext n l x
    simp only [Item5CenteredState.unalternated, item5CenteredContraction, hword, hcomp]
  simp only [Item5CenteredState.ordinaryField, hinput, hrow]

namespace Item5PrimitivePrefix

/-- Factoring a local source changes only the sourced coefficients.
The ordinary remainder on each finite common cutoff is identical. -/
theorem withUnitSource_centeredOrdinary (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    ((B.withUnitSource k e v w).centeredPrefix F j).ordinary =
      (B.centeredPrefix F j).ordinary := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let U := B.withUnitSource k e v w
    let H : Hist j := fun i => B.history i.val
    change D.item5FiniteOrdinaryTrim F j ((U.centeredPrefix F j).ordinaryField
      H (U.source j) (F.lattice j) (B.paired j)) =
        D.item5FiniteOrdinaryTrim F j ((B.centeredPrefix F j).ordinaryField
          H (B.source j) (F.lattice j) (B.paired j))
    rw [Item5CenteredState.ordinaryField_eq_of_ordinary_eq _ _ ih]

private theorem withUnitSource_ordinaryPrefix_eq (B : Item5PrimitivePrefix D)
    (j k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    (B.withUnitSource k e v w).ordinaryPrefix j = B.ordinaryPrefix j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let H : Hist j := fun i => B.history i.val
    let next (K : JetKernel D.p) :=
      D.next (j := j) (fun i => B.history i.val)
        ((jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j (D.input H K))
    exact congrArg next ih

/-- Unit insertion also preserves the production ordinary remainder.
In particular its joined norm uses the bound on the original prefix. -/
theorem withUnitSource_ordinaryRemainder (B : Item5PrimitivePrefix D)
    (j k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    (B.withUnitSource k e v w).ordinaryRemainder j = B.ordinaryRemainder j := by
  cases j with
  | zero => rfl
  | succ j =>
    let H : Hist j := fun i => B.history i.val
    let trim (K : JetKernel D.p) := D.rem (j + 1)
      ((jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j (D.input H K))
    exact congrArg trim (B.withUnitSource_ordinaryPrefix_eq j k e v w)

/-- The unit-column production limit uses the very same ordinary
pointwise exhaustion as the unmodified expansion. -/
theorem tendsto_withUnitSource_ordinary_of_tendsto (B : Item5PrimitivePrefix D)
    (j k n : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (h : Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) :
    let U := B.withUnitSource k e v w
    Tendsto (fun F : Item5Cutoff => (U.centeredPrefix F.1 j).ordinary.value n l x)
      Item5Cutoff.exhaustion (𝓝 ((U.ordinaryRemainder j).value n l x)) := by
  intro U
  rw [B.withUnitSource_ordinaryRemainder j k e v w]
  exact h.congr fun F => (congrArg (fun K : JetKernel D.p => K.value n l x)
    (B.withUnitSource_centeredOrdinary F.1 j k e v w)).symm

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
