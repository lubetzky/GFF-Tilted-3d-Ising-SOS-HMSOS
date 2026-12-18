-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CarriedComponentsLemma
public import TiltedIsing.Impl.Sos.StackCoverExcess
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The Boltzmann weight of an actual two-step history, with the source's total excess
(Proposition 3.19 [`prop:sos-positive-expansion`]). -/
noncomputable def sosPositiveHistoryWeight (t : ℝ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-t * h.excess))

/-- The weight assigned to one independently admissible, isolated history component. -/
noncomputable def sosPositiveComponentWeight (t : ℝ)
    (X : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) : ENNReal :=
  sosPositiveHistoryWeight t (sosIndependentHistoryComponentHistory X)

/-- The Boltzmann weight of the canonical isolated history carried by one component of `h`. -/
noncomputable def sosPositiveCarriedComponentWeight (t : ℝ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : ENNReal :=
  ENNReal.ofReal (Real.exp (-t * sosComponentTotalExcess h C))

/-- Each stage of a two-step history has the sum of its isolated defect excesses. This follows
from the exact energy identity for `combineAxisDefectFamily` on each of the two sorting axes. -/
theorem sosPositiveHistory_excess_eq_sum_componentExcess
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (∑ C : (historyOverlapGraph h).ConnectedComponent,
      sosComponentTotalExcess h C) = h.excess := by
  have hOuterZ :
      (TiltedIsing.isingEnergy n h.intermediate : ℤ) -
          TiltedIsing.isingEnergy n φ.1 =
        ∑ d ∈ h.outerDefects,
          ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
            TiltedIsing.isingEnergy n φ.1) := by
    rw [h.intermediateIsPatch]
    exact combineAxisDefectFamily_energy φ h.outerDefects h.outerSeparated
  have hOuter :
      (∑ a : HistoryOuterDefect h, (axisTorusDefectExcess a.1 : ℝ)) =
        (TiltedIsing.isingEnergy n h.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1 := by
    have hsum :
        (∑ a : HistoryOuterDefect h, (axisTorusDefectExcess a.1 : ℝ)) =
          ∑ d ∈ h.outerDefects,
            ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n φ.1) := by
      have huniv : (Finset.univ : Finset (HistoryOuterDefect h)) =
          h.outerDefects.attach := by
        ext a
        simp [HistoryOuterDefect]
      rw [huniv]
      calc
        (∑ d ∈ h.outerDefects.attach, (axisTorusDefectExcess d.1 : ℝ)) =
            ∑ d ∈ h.outerDefects.attach,
              ((TiltedIsing.isingEnergy n d.1.configuration : ℝ) -
                TiltedIsing.isingEnergy n φ.1) := by
          apply Finset.sum_congr rfl
          intro d hd
          exact axisTorusDefectExcess_eq d.1
        _ = ∑ d ∈ h.outerDefects,
              ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
                TiltedIsing.isingEnergy n φ.1) :=
          Finset.sum_attach h.outerDefects (fun d =>
            (TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n φ.1)
    exact hsum.trans (by exact_mod_cast hOuterZ.symm)
  have hInnerZ :
      (TiltedIsing.isingEnergy n h.finalSurface : ℤ) -
          TiltedIsing.isingEnergy n h.intermediate =
        ∑ d ∈ h.innerDefects,
          ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
            TiltedIsing.isingEnergy n h.intermediate) := by
    rw [h.finalIsPatch]
    exact combineAxisDefectFamily_energy
      (⟨h.intermediate, h.intermediatePeriodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
      h.innerDefects h.innerSeparated
  have hInner :
      (∑ g : HistoryInnerDefect h, (axisTorusDefectExcess g.1 : ℝ)) =
        (TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n h.intermediate := by
    have hsum :
        (∑ g : HistoryInnerDefect h, (axisTorusDefectExcess g.1 : ℝ)) =
          ∑ d ∈ h.innerDefects,
            ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n h.intermediate) := by
      have huniv : (Finset.univ : Finset (HistoryInnerDefect h)) =
          h.innerDefects.attach := by
        ext g
        simp [HistoryInnerDefect]
      rw [huniv]
      calc
        (∑ d ∈ h.innerDefects.attach, (axisTorusDefectExcess d.1 : ℝ)) =
            ∑ d ∈ h.innerDefects.attach,
              ((TiltedIsing.isingEnergy n d.1.configuration : ℝ) -
                TiltedIsing.isingEnergy n h.intermediate) := by
          apply Finset.sum_congr rfl
          intro d hd
          exact axisTorusDefectExcess_eq d.1
        _ = ∑ d ∈ h.innerDefects,
              ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
                TiltedIsing.isingEnergy n h.intermediate) :=
          Finset.sum_attach h.innerDefects (fun d =>
            (TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n h.intermediate)
    exact hsum.trans (by exact_mod_cast hInnerZ.symm)
  have hPartition :
      (∑ C : (historyOverlapGraph h).ConnectedComponent,
        sosComponentTotalExcess h C) =
        ∑ d : HistoryDefect h, sosHistoryMemberExcess h d := by
    classical
    let G := historyOverlapGraph h
    let e₀ : G.ConnectedComponent → HistoryDefect h → ℝ := fun C d =>
      if d ∈ C.supp then
        match d with
        | Sum.inl a => (axisTorusDefectExcess a.1 : ℝ)
        | Sum.inr _ => 0
      else 0
    let e₁ : G.ConnectedComponent → HistoryDefect h → ℝ := fun C d =>
      if d ∈ C.supp then
        match d with
        | Sum.inl _ => 0
        | Sum.inr g => (axisTorusDefectExcess g.1 : ℝ)
      else 0
    have hexpand (C : G.ConnectedComponent) :
        sosComponentTotalExcess h C =
          (∑ d : HistoryDefect h, e₀ C d) + ∑ d : HistoryDefect h, e₁ C d := by
      simp [G, sosComponentTotalExcess, sosComponentExcess, e₀, e₁]
    have hswap₀ :
        (∑ C : G.ConnectedComponent, ∑ d : HistoryDefect h, e₀ C d) =
          ∑ d : HistoryDefect h, ∑ C : G.ConnectedComponent, e₀ C d := by
      rw [Finset.sum_comm]
    have hswap₁ :
        (∑ C : G.ConnectedComponent, ∑ d : HistoryDefect h, e₁ C d) =
          ∑ d : HistoryDefect h, ∑ C : G.ConnectedComponent, e₁ C d := by
      rw [Finset.sum_comm]
    have hinner (d : HistoryDefect h) :
        (∑ C : G.ConnectedComponent, (e₀ C d + e₁ C d)) =
          sosHistoryMemberExcess h d := by
      let C₀ := G.connectedComponentMk d
      have hcomponent (C : G.ConnectedComponent) :
          d ∈ C.supp ↔ C₀ = C := by
        simp [C₀, G]
      calc
        (∑ C : G.ConnectedComponent, (e₀ C d + e₁ C d)) =
            ∑ C : G.ConnectedComponent,
              if C₀ = C then sosHistoryMemberExcess h d else 0 := by
          apply Finset.sum_congr rfl
          intro C hC
          rw [← hcomponent C]
          cases d <;> simp [e₀, e₁, sosHistoryMemberExcess]
        _ = sosHistoryMemberExcess h d := by simp
    calc
      (∑ C : G.ConnectedComponent, sosComponentTotalExcess h C) =
          (∑ C : G.ConnectedComponent, ∑ d : HistoryDefect h, e₀ C d) +
            ∑ C : G.ConnectedComponent, ∑ d : HistoryDefect h, e₁ C d := by
        simp_rw [hexpand, Finset.sum_add_distrib]
      _ = ∑ d : HistoryDefect h, ∑ C : G.ConnectedComponent, e₀ C d +
            ∑ d : HistoryDefect h, ∑ C : G.ConnectedComponent, e₁ C d := by
        rw [hswap₀, hswap₁]
      _ = ∑ d : HistoryDefect h,
            ((∑ C : G.ConnectedComponent, e₀ C d) +
              ∑ C : G.ConnectedComponent, e₁ C d) := by
        rw [← Finset.sum_add_distrib]
      _ = ∑ d : HistoryDefect h,
            ∑ C : G.ConnectedComponent, (e₀ C d + e₁ C d) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_add_distrib]
      _ = ∑ d : HistoryDefect h, sosHistoryMemberExcess h d := by
        apply Finset.sum_congr rfl
        intro d hd
        exact hinner d
  calc
    _ = ∑ d : HistoryDefect h, sosHistoryMemberExcess h d := hPartition
    _ = (∑ a : HistoryOuterDefect h, (axisTorusDefectExcess a.1 : ℝ)) +
        ∑ g : HistoryInnerDefect h, (axisTorusDefectExcess g.1 : ℝ) := by
          rw [Fintype.sum_sum_type]
          rfl
    _ = h.excess := by
          rw [hOuter, hInner]
          simp [twoStepHistory.excess]

/-- The total history weight is the product of the weights of its actual overlap components.
The component energy sum is obtained from exact outer and inner defect-family energy additivity. -/
theorem sosPositiveHistoryWeight_eq_components
    (t : ℝ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosPositiveHistoryWeight t h =
      ∏ C : (historyOverlapGraph h).ConnectedComponent,
        sosPositiveCarriedComponentWeight t h C := by
  classical
  unfold sosPositiveHistoryWeight sosPositiveCarriedComponentWeight
  rw [← sosPositiveHistory_excess_eq_sum_componentExcess h, Finset.mul_sum,
    Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- **Statement — insertion weight factorization** (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]).

Lean statement, verbatim:

```lean
theorem sosPositiveInsertion_weight
    (t : ℝ)
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      sosPositiveHistoryWeight t h =
        ∏ i ∈ I, sosPositiveComponentWeight t (X i)
```

* Source setting, one fixed reference: the implicit `φ` and `hφ` index the history carrier.
* Finite family quantifier: `I : Finset ι` and `X` enumerate the components.
* Pairwise disjoint footprint hypothesis: `hdisj` is the displayed source independence condition.
* Combined history conclusion: `∃ h : twoStepHistory ...` is the history supplied by
  `sosCarriedInsertion`.
* Product of component weights: the equality is proved from exact excess additivity and the
  exponential sum identity.
* This is an insertion/factorization helper for `st:sos-positive-grouping`, not that source
  node; it does not claim the unique decomposition or the expansion/budget estimates.
-/
theorem sosPositiveInsertion_weight
    (t : ℝ)
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      sosPositiveHistoryWeight t h =
        ∏ i ∈ I, sosPositiveComponentWeight t (X i) := by
  classical
  obtain ⟨h, _, _, _, _, _, hExcess⟩ := sosCarriedInsertion I X hdisj
  refine ⟨h, ?_⟩
  unfold sosPositiveHistoryWeight sosPositiveComponentWeight
  rw [hExcess]
  have harg : -t * (∑ i ∈ I,
      (sosIndependentHistoryComponentHistory (X i)).excess) =
        ∑ i ∈ I, (-t * (sosIndependentHistoryComponentHistory (X i)).excess) := by
    rw [Finset.mul_sum]
  rw [harg, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  · rfl
  · intro i hi
    exact (Real.exp_pos _).le

/-!
## Actual-history component energy and weight factorization

### `sosPositiveHistory_excess_eq_sum_componentExcess`

Lean statement, verbatim:

```lean
theorem sosPositiveHistory_excess_eq_sum_componentExcess
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (∑ C : (historyOverlapGraph h).ConnectedComponent,
      sosComponentTotalExcess h C) = h.excess
```

* Fixed periodic monotone reference and two-step history: the implicit `φ`, `hφ`, and explicit
  `h`.
* Sum over source history components: `C` ranges over the connected components of
  `historyOverlapGraph h`.
* Conclusion, total excess is the sum of component excesses: the displayed equality with
  `h.excess`.
* The stage identities are proved from the actual outer and inner `combineAxisDefectFamily_energy`
  equalities and `axisTorusDefectExcess_eq`; there are no extra premises.

### `sosPositiveHistoryWeight_eq_components`

Lean statement, verbatim:

```lean
theorem sosPositiveHistoryWeight_eq_components
    (t : ℝ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosPositiveHistoryWeight t h =
      ∏ C : (historyOverlapGraph h).ConnectedComponent,
        sosPositiveCarriedComponentWeight t h C
```

* Inverse temperature: `t : ℝ`.
* Fixed periodic monotone reference and history: `h`.
* Component product: the product ranges over all connected components of the actual defect
  overlap graph of `h`.
* Conclusion: the source Boltzmann weight factors exactly into component weights, using the
  preceding energy identity and `Real.exp_sum`.
* This is the product-weight clause needed by `st:sos-positive-grouping`, not its full
  collection-to-history bijection, coefficient expansion, or estimate.
-/

end
end TiltedIsing.Impl.Sos

end
