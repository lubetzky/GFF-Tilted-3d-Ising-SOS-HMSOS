-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprint

/-! # Base components of a three-stage interface history

§3.3.3 [`sec:interface-components`]: the lower history components and the third-stage defects
are joined using footprints on the same final reference, in physical coordinates.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The retained excess of an individual lower-history defect, with its actual
reference at its own stage (§3.3.3 [`sec:interface-components`]). -/
def historyDefectExcess (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : HistoryDefect h → ℝ :=
  Sum.elim
    (fun a => (TiltedIsing.isingEnergy n a.val.configuration : ℝ) -
      TiltedIsing.isingEnergy n φ.1)
    (fun g => (TiltedIsing.isingEnergy n g.val.configuration : ℝ) -
      TiltedIsing.isingEnergy n h.intermediate)

/-- Sum of the retained excesses in a lower overlap component (§3.3.3 [`sec:interface-components`]). This is a finite sum over the actual unordered defect families. -/
def historyComponentExcess (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : ℝ :=
  ∑ d : HistoryDefect h, if d ∈ C.supp then historyDefectExcess h d else 0

/-- The base objects are lower overlap components and actual third-stage defects
over the lower history's SOS output (§3.3.3 [`sec:interface-components`]). -/
abbrev InterfaceBaseObject (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) :=
  (historyOverlapGraph h).ConnectedComponent ⊕ ↥F

/-- Assign the carried footprint `P_C` to a lower component, and the two-square
physical-column footprint `F_δ` on `φ` to a third-stage defect (§3.3.3 [`sec:interface-components`]).
In particular, the latter is based on `φ`, although the defect itself is over `S`. -/
def interfaceBaseAssignedFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) :
    InterfaceBaseObject h F → Set OrientedReferenceFace :=
  Sum.elim (historyFootprint h)
    (fun d => axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.val.support)))

/-- Retain the lower-component excess or the actual third-stage excess of a base
object (§3.3.3 [`sec:interface-components`]). -/
def interfaceBaseObjectExcess (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) :
    InterfaceBaseObject h F → ℝ :=
  Sum.elim (historyComponentExcess h)
    (fun d => (TiltedIsing.isingEnergy n d.val.configuration : ℝ) -
      TiltedIsing.isingEnergy n h.finalSurface)

/-- The base overlap graph joins distinct objects sharing an assigned reference
plaquette (§3.3.3 [`sec:interface-components`]). -/
def interfaceBaseOverlapGraph (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) :
    SimpleGraph (InterfaceBaseObject h F) where
  Adj a b := a ≠ b ∧
    (interfaceBaseAssignedFootprint h F a ∩ interfaceBaseAssignedFootprint h F b).Nonempty
  symm := ⟨by
    intro a b hab
    exact ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

/-- `sec:interface#base-footprint-components`, §3.3 [`sec:interface`]. A base component
is an actual connected component of the assigned-footprint overlap graph. Its data
are the union footprint `P` and the sum `E = E₁ + E₂ + E₃` of retained defect excesses.
The definitions are valid for every third-stage family; in particular they apply to
the nonempty separated supports of a source three-stage history. -/
def interfaceBaseFootprintComponents (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (C : (interfaceBaseOverlapGraph h F).ConnectedComponent) :
    Set OrientedReferenceFace × ℝ :=
  (⋃ d ∈ C.supp, interfaceBaseAssignedFootprint h F d,
    ∑ d : InterfaceBaseObject h F,
      if d ∈ C.supp then interfaceBaseObjectExcess h F d else 0)

/-- Every assigned base footprint uses faces of the same final reference. -/
theorem interfaceBaseAssignedFootprint_subset (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) (d : InterfaceBaseObject h F) :
    interfaceBaseAssignedFootprint h F d ⊆ orientedReferenceFaces φ.1 := by
  cases d with
  | inl C => exact historyFootprint_subset h C
  | inr d => exact fun _ hq => hq.1

/-- Every base component footprint lies on the final reference. -/
theorem interfaceBaseFootprintComponents_subset (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (C : (interfaceBaseOverlapGraph h F).ConnectedComponent) :
    (interfaceBaseFootprintComponents h F C).1 ⊆ orientedReferenceFaces φ.1 := by
  intro q hq
  obtain ⟨d, _, hqd⟩ := Set.mem_iUnion₂.mp hq
  exact interfaceBaseAssignedFootprint_subset h F d hqd

end
end TiltedIsing.Impl.Interface

/-!
## Statement

```lean
def interfaceBaseFootprintComponents (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (C : (interfaceBaseOverlapGraph h F).ConnectedComponent) :
    Set OrientedReferenceFace × ℝ
```

* Fixed final monotone reference and lower history: `φ hφ h`.
* Actual lower components: the left summand of `InterfaceBaseObject h F`.
* Third-stage defects over the lower SOS output: `F`, a finset of `AxisTorusDefect ... 2 h.finalSurface`.
* Lower assigned footprint `P_C`: the `historyFootprint h` branch of `interfaceBaseAssignedFootprint`.
* Physical-column footprint `F_δ` on the final reference: its direction-2 branch, evaluated on `φ.1` and on the third-stage defect's original physical-column support.
* Overlap graph and base components: `interfaceBaseOverlapGraph h F` and its `ConnectedComponent` binder `C`.
* Union footprint `P`: the first component of the displayed pair.
* Summed excess `E = E₁ + E₂ + E₃`: the second component; `historyComponentExcess` sums the first two stages, and `interfaceBaseObjectExcess` adds the third-stage energy difference.
* No extra hypotheses are required for a definition: the same formulas are defined for every family and therefore for every source admissible nonempty separated family.
-/
