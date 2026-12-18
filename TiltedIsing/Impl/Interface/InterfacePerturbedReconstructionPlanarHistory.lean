-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryEnergy
public import TiltedIsing.Impl.Interface.HistoryFootprint

/-! # Finite planar three-stage interface histories

The lower stages use the physical carrier. The vertical stage is
the unsorted bubble-free fiber in §3.3.2 [`sec:interface-first-fiber`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A vertical one-step defect is a finite physical modification of the
actual SOS output, with the support and no-bubble tests of §3.3.2 [`sec:interface-first-fiber`].
Its column magnetization is fixed by the sorting identity. -/
abbrev InterfaceFinitePlanarVerticalDefect (S : Cube → Bool) :=
  {I : SosFinitePlanarState S // tetris 2 I.1 = S ∧
    AdmissibleOneStep I.1 ∧ (axisDefectSupport 2 I.1 S).Nonempty ∧
    SqStarConnected (axisDefectSupport 2 I.1 S)}

/-- The planar history has the three sorting stages on actual spin fields.
The vertical family is unordered and has separated physical-column supports.
The full patch and no-bubble tests refer to the assembled interface. -/
structure InterfaceFinitePlanarHistory (φ : PlanarFootprintReference) where
  lower : SosFinitePlanarHistory φ
  vertical : Finset (InterfaceFinitePlanarVerticalDefect lower.finalState.1)
  separated : ∀ d ∈ vertical, ∀ e ∈ vertical, d ≠ e →
    ∀ x ∈ axisDefectSupport 2 d.1.1 lower.finalState.1,
    ∀ y ∈ axisDefectSupport 2 e.1.1 lower.finalState.1, ¬ (x = y ∨ SqStarAdj x y)
  interface : SosFinitePlanarState lower.finalState.1
  admissible : AdmissibleOneStep interface.1
  patch : (∀ d ∈ vertical, ∀ c,
      axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 lower.finalState.1 →
      interface.1 c = d.1.1 c) ∧
    (∀ c, (∀ d ∈ vertical, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 lower.finalState.1) →
      interface.1 c = lower.finalState.1 c)
  sorted : tetris 2 interface.1 = lower.finalState.1

namespace InterfaceFinitePlanarHistory

variable {φ : PlanarFootprintReference}

/-- Lower components and vertical defects are the two kinds of base objects
in the three-stage overlap graph (§3.3.3 [`sec:interface-components`]). -/
abbrev BaseObject (H : InterfaceFinitePlanarHistory φ) :=
  H.lower.overlapGraph.ConnectedComponent ⊕ ↥H.vertical

/-- A vertical defect is measured on its actual SOS reference, but its
footprint is read on the final reference (§3.3.3 [`sec:interface-components`]). -/
def assignedFootprint (H : InterfaceFinitePlanarHistory φ) :
    H.BaseObject → Set OrientedReferenceFace :=
  Sum.elim (fun C => ⋃ d ∈ C.supp, H.lower.assignedFootprint d)
    (fun d => axisReferenceFootprint 2 φ.spin
      (nbhd2 (axisDefectSupport 2 d.1.1.1 H.lower.finalState.1)))

/-- The physical overlap graph retains both kinds of base objects. -/
def overlapGraph (H : InterfaceFinitePlanarHistory φ) : SimpleGraph H.BaseObject where
  Adj x y := x ≠ y ∧ (H.assignedFootprint x ∩ H.assignedFootprint y).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The old footprint of a full three-stage component on the final planar reference. -/
def componentFootprint (H : InterfaceFinitePlanarHistory φ)
    (C : H.overlapGraph.ConnectedComponent) : Set OrientedReferenceFace :=
  ⋃ d ∈ C.supp, H.assignedFootprint d

/-- The absolute reference area can be infinite on the plane.
The history excess is the sum of the signed local bond changes. -/
def excess (H : InterfaceFinitePlanarHistory φ) : ℤ :=
  ∑' b : Bond, sosLocalityBondWeight H.interface.1 φ.spin b

/-- The complete interface differs from the original planar reference in
finitely many cubes, including the changes made in all three stages. -/
theorem interface_relative_finite (H : InterfaceFinitePlanarHistory φ) :
    {c | H.interface.1 c ≠ φ.spin c}.Finite := by
  apply (H.interface.2.union H.lower.finalState.2).subset
  intro c hc
  by_cases h : H.interface.1 c = H.lower.finalState.1 c
  · exact Or.inr (fun hr => hc (h.trans hr))
  · exact Or.inl h

/-- The complete relative area is the sum of the two lower excesses and
the actual vertical excess (§3.3 [`sec:interface`]). -/
theorem excess_eq_stages (H : InterfaceFinitePlanarHistory φ) :
    (H.excess : ℝ) = H.lower.excess +
      (∑' b : Bond, sosLocalityBondWeight H.interface.1 H.lower.finalState.1 b : ℤ) := by
  have hs {τ : Cube → Bool} (σ : SosFinitePlanarState τ) :
      Summable (sosLocalityBondWeight σ.1 τ) :=
    summable_of_ne_finset_zero (s := (planarHistory_bondWeight_finite σ).toFinset) fun b hb =>
      Function.notMem_support.mp (fun h => hb (by simpa only [Set.Finite.mem_toFinset] using h))
  have h₁ := hs H.lower.intermediate
  have h₂ := hs (τ := H.lower.intermediate.1) ⟨H.lower.finalState.1, H.lower.final_relative_finite⟩
  have h₃ := hs H.interface
  have he (b : Bond) :
      sosLocalityBondWeight H.interface.1 φ.spin b =
        (sosLocalityBondWeight H.lower.intermediate.1 φ.spin b +
          sosLocalityBondWeight H.lower.finalState.1 H.lower.intermediate.1 b) +
        sosLocalityBondWeight H.interface.1 H.lower.finalState.1 b := by
    unfold sosLocalityBondWeight
    omega
  unfold excess SosFinitePlanarHistory.excess SosFinitePlanarHistory.excess1
    SosFinitePlanarHistory.excess2
  rw [show (∑' b : Bond, sosLocalityBondWeight H.interface.1 φ.spin b) =
      ∑' b : Bond, ((sosLocalityBondWeight H.lower.intermediate.1 φ.spin b +
        sosLocalityBondWeight H.lower.finalState.1 H.lower.intermediate.1 b) +
        sosLocalityBondWeight H.interface.1 H.lower.finalState.1 b) from tsum_congr he,
    (h₁.add h₂).tsum_add h₃, h₁.tsum_add h₂, Int.cast_add, Int.cast_add]

end InterfaceFinitePlanarHistory

end
end TiltedIsing.Impl.Interface
