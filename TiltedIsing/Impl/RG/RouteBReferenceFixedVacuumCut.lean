-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumFastCutSigma
public import TiltedIsing.Impl.RG.RouteBReferenceShapeFibre
import all TiltedIsing.Impl.RG.RouteBReferenceShapeFibre
import all TiltedIsing.Impl.RG.RouteBReferenceCanonicalShape

/-! # The fixed fast cut on a complete vacuum allocation -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Changing the chirality or jet of a vacuum leg leaves its fast slot
and its vertex and source ordinals unchanged. -/
@[expose] def vacuumShapeWithLegs {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (legs : ∀ i, Fin (s.fields i) → SelectedPlaneLeg)
    (h : ∀ i k, (legs i k).1.2 = (s.legs i k).1.2) :
    SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) :=
  { s with
    legs := legs
    black := fun k => (h _ _).trans (s.black k)
    white := fun k => (h _ _).trans (s.white k)
    output := fun k => k.elim0 }

/-- A fixed choice of zero jets and chirality gives a base shape on each
allocation. All members of its label fibre reuse that shape's slot map,
source map and Gaussian occurrence family. -/
theorem vacuumShapeFibre_fixedCut {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin m → Fin (r + 1)) :
    let L := {legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg //
      ∀ i k, (legs i k).1.2 = d.color i k}
    let zero : L := ⟨fun i k => ((false, d.color i k), JetMultiIndex.zero), fun _ _ => rfl⟩
    let base := packet9RouteBScalarShapeOfWords d.even (fun i => by omega) zero.val
      owner (by exact packet9RouteBVacuumLegs_balanced d zero.val zero.property)
    ∀ a : L, ((packet9RouteBVacuumShapeFibreEquiv d owner) a).val =
      vacuumShapeWithLegs base a.val (fun i k => (a.property i k)) := by
  intro L zero base a
  let make := packet9RouteBScalarShapeOfWords d.even (fun i => by omega) a.val
    owner (packet9RouteBVacuumLegs_balanced d a.val a.property)
  unfold packet9RouteBVacuumShapeFibreEquiv
  change make = vacuumShapeWithLegs base a.val _
  exact packet9RouteBScalarShape_eq_of_words _ _ rfl (HEq.rfl) (HEq.rfl) (fun _ => rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
