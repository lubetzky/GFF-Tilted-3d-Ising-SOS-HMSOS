-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementFixedRadius
public import TiltedIsing.Impl.Transfer.InterfaceDecodedPhysicalLimit

/-! # From physical cylinders to the three integer height atoms

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. A graph height equal to a prescribed integer is
tested by the two adjacent spins at its transition. There are six
spin tests for the three heights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

/-- The three lower fields are their vertical column-height graphs. -/
def InterfacePhysicalLowerGraphs (h : InterfacePhysicalHistory) : Prop :=
  IsGraphConfiguration h.sorting ∧ IsGraphConfiguration h.middle ∧
    IsGraphConfiguration h.reference

/-- A test on any fixed finite physical box inherits cylinder convergence.
The possible readings of all four spin fields form a finite partition. -/
theorem interfacePhysicalHistory_box_event_tendsto
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ) (W : Finset Cube)
    (E : Set InterfacePhysicalHistory)
    (hbox : ∀ x y : InterfacePhysicalHistory,
      (∀ c ∈ W, x.interface c = y.interface c ∧ x.sorting c = y.sorting c ∧
        x.middle c = y.middle c ∧ x.reference c = y.reference c) →
      (x ∈ E ↔ y ∈ E)) :
    Tendsto (fun n => Q n E) atTop (𝓝 (μ E)) := by
  let View := W → Bool × Bool × Bool × Bool
  let read (h : InterfacePhysicalHistory) : View :=
    fun c => (h.interface c, h.sorting c, h.middle c, h.reference c)
  let V : Finset View := Finset.univ.filter (fun v => v ∈ read '' E)
  let pattern (v : View) (c : Cube) : Bool × Bool × Bool × Bool :=
    if hc : c ∈ W then v ⟨c, hc⟩ else (false, false, false, false)
  let cell (v : View) := interfacePhysicalHistoryCylinder W (pattern v)
  have hcell (v : View) (h : InterfacePhysicalHistory) : h ∈ cell v ↔ read h = v := by
    constructor
    · intro hh
      funext c
      have hh' := hh c.1 c.2
      simpa [pattern, c.2, read] using hh'
    · intro he c hc
      simpa [pattern, hc, read] using congrFun he ⟨c, hc⟩
  have hE : E = ⋃ v ∈ (V : Set View), cell v := by
    ext h
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    constructor
    · intro hh
      exact ⟨read h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, hh, rfl⟩⟩,
        (hcell _ _).mpr rfl⟩
    · rintro ⟨v, hv, hc⟩
      obtain ⟨g, hg, he⟩ := (Finset.mem_filter.mp hv).2
      have hhg : read h = read g := ((hcell _ _).mp hc).trans he.symm
      exact (hbox h g (fun c hc => by
        simpa only [read, Prod.mk.injEq] using congrFun hhg ⟨c, hc⟩)).mpr hg
  have hdis : Set.PairwiseDisjoint (V : Set View) cell := by
    intro a _ b _ hne
    exact Set.disjoint_left.mpr fun h ha hb =>
      hne (((hcell _ _).mp ha).symm.trans ((hcell _ _).mp hb))
  have hsum (ρ : Measure InterfacePhysicalHistory) : ρ E = ∑ v ∈ V, ρ (cell v) := by
    rw [hE]
    exact measure_biUnion_finset hdis (fun v _ => measurableSet_interfacePhysicalHistoryCylinder W (pattern v))
  simp_rw [hsum]
  exact tendsto_finsetSum _ fun v _ => hloc W (pattern v)

private theorem interfaceGraph_transition_iff (σ : Cube → Bool) (hg : IsGraphConfiguration σ)
    (k : ℤ) :
    (σ (0, 0, k - 1) = true ∧ σ (0, 0, k) = false) ↔
      TiltedIsing.columnHeight σ 0 = k := by
  rw [hg (0, 0) (k - 1), hg (0, 0) k]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  change (k - 1 < TiltedIsing.columnHeight σ 0 ∧ ¬ k < TiltedIsing.columnHeight σ 0) ↔ _
  omega

/-- If the three lower fields are graph configurations, their joint
origin-height atoms inherit physical spin-cylinder convergence. -/
theorem interfaceOriginHeightAtoms_of_historyLocal
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ)
    (hQ : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), InterfacePhysicalLowerGraphs h)
    (hμ : ∀ᵐ h ∂μ, InterfacePhysicalLowerGraphs h)
    (t : ℤ × ℤ × ℤ) :
    Tendsto (fun n => Q n (interfaceOriginHeights ⁻¹' {t})) atTop
      (𝓝 (μ (interfaceOriginHeights ⁻¹' {t}))) := by
  let W : Finset Cube :=
    {(0, 0, t.1 - 1), (0, 0, t.1), (0, 0, t.2.1 - 1), (0, 0, t.2.1),
      (0, 0, t.2.2 - 1), (0, 0, t.2.2)}
  let E : Set InterfacePhysicalHistory := {h |
    (h.sorting (0, 0, t.1 - 1) = true ∧ h.sorting (0, 0, t.1) = false) ∧
    (h.middle (0, 0, t.2.1 - 1) = true ∧ h.middle (0, 0, t.2.1) = false) ∧
    (h.reference (0, 0, t.2.2 - 1) = true ∧ h.reference (0, 0, t.2.2) = false)}
  have ht := interfacePhysicalHistory_box_event_tendsto Q μ hloc W E (by
    intro x y hxy
    have h₁ := (hxy (0, 0, t.1 - 1) (by simp [W])).2.1
    have h₂ := (hxy (0, 0, t.1) (by simp [W])).2.1
    have h₃ := (hxy (0, 0, t.2.1 - 1) (by simp [W])).2.2.1
    have h₄ := (hxy (0, 0, t.2.1) (by simp [W])).2.2.1
    have h₅ := (hxy (0, 0, t.2.2 - 1) (by simp [W])).2.2.2
    have h₆ := (hxy (0, 0, t.2.2) (by simp [W])).2.2.2
    simp only [E, Set.mem_setOf_eq, h₁, h₂, h₃, h₄, h₅, h₆])
  have hEq (ρ : Measure InterfacePhysicalHistory)
      (hρ : ∀ᵐ h ∂ρ, InterfacePhysicalLowerGraphs h) :
      ρ E = ρ (interfaceOriginHeights ⁻¹' {t}) := by
    apply measure_congr
    filter_upwards [hρ] with h hh
    obtain ⟨hS, hH, hφ⟩ := hh
    apply propext
    change ((h.sorting (0, 0, t.1 - 1) = true ∧ h.sorting (0, 0, t.1) = false) ∧
      (h.middle (0, 0, t.2.1 - 1) = true ∧ h.middle (0, 0, t.2.1) = false) ∧
      (h.reference (0, 0, t.2.2 - 1) = true ∧ h.reference (0, 0, t.2.2) = false)) ↔
        (TiltedIsing.columnHeight h.sorting 0, TiltedIsing.columnHeight h.middle 0,
          TiltedIsing.columnHeight h.reference 0) = t
    rw [interfaceGraph_transition_iff _ hS, interfaceGraph_transition_iff _ hH,
      interfaceGraph_transition_iff _ hφ]
    exact ⟨fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2),
      fun h => ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩⟩
  rw [hEq μ hμ] at ht
  refine ht.congr' ?_
  filter_upwards [hQ] with n hn
  exact hEq (Q n) hn

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The conditional helper
`interfaceOriginHeightAtoms_of_historyLocal` takes physical cylinder
convergence and almost sure graph representations of the three lower
fields in finite and limiting volume. It yields probability convergence
at every prescribed triple `(S(0),H(0),φ(0))`.
-/

end TiltedIsing.Impl.Transfer
end
