-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryEnergy

/-! # Finite carried footprints on the intrinsic planar history carrier

Definition 3.14 [`def:history-footprint`]. The footprints use physical oriented faces and
retain every creating owner. Finiteness follows from finite changes and
reference ends; no periodic copy or chosen window enters the definitions.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Finite changes preserve all available sorting-fiber ends. -/
theorem planarHistory_state_ends {τ : Cube → Bool} (σ : SosFinitePlanarState τ)
    (i : Fin 3) (hτ : HasFiberEnds i τ) : HasFiberEnds i σ.1 :=
  sosSmallLocality_finiteChange_hasFiberEnds τ σ.1 {c | σ.1 c ≠ τ c} σ.2
    (fun _ hc => not_not.mp hc) i hτ

/-- A finite physical modification has finite actual transverse support. -/
theorem planarHistory_defectSupport_finite {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) (i : Fin 3) : (axisDefectSupport i σ.1 τ).Finite := by
  rw [axisDefectSupport_eq_changedCube_image]
  exact σ.2.image (axisPlanePoint i)

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- Finite outer footprints are computed in the planar reference. -/
theorem outerFootprint_finite (h : SosFinitePlanarHistory φ) (a : ↥h.outerDefects) :
    (h.outerFootprint a).Finite :=
  sosSmallLocality_axisReferenceFootprint_finite 0 φ.spin (φ.ends 0) _
    (sosSmallLocality_nbhd2_finite _ (planarHistory_defectSupport_finite a.1.1 0))

/-- Finite inner footprints use the ends inherited by the actual intermediate. -/
theorem innerFootprint_finite (h : SosFinitePlanarHistory φ) (g : ↥h.innerDefects) :
    (h.innerFootprint g).Finite :=
  sosSmallLocality_axisReferenceFootprint_finite 1 h.intermediate.1
    (planarHistory_state_ends h.intermediate 1 (φ.ends 1)) _
    (sosSmallLocality_nbhd2_finite _ (planarHistory_defectSupport_finite g.1.1 1))

/-- Each intermediate face is carried by itself or by one of the finitely
many outer footprints. All possible creating owners remain present. -/
theorem faceCarrier_finite (h : SosFinitePlanarHistory φ) (q : OrientedReferenceFace) :
    (h.faceCarrier q).Finite := by
  have hF : (⋃ a : ↥h.outerDefects, h.outerFootprint a).Finite :=
    Set.finite_iUnion (fun a => h.outerFootprint_finite a)
  apply ((Set.finite_singleton q).union hF).subset
  rintro r (hr | ⟨a, ha, _, hr⟩)
  · exact Or.inl hr.1
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hr⟩)

/-- The carried inner footprint is finite as a full union over all owners. -/
theorem carriedFootprint_finite (h : SosFinitePlanarHistory φ) (g : ↥h.innerDefects) :
    (h.carriedFootprint g).Finite :=
  (h.innerFootprint_finite g).biUnion (fun q _ => h.faceCarrier_finite q)

/-- Every labelled defect has a finite physical carried footprint. -/
theorem assignedFootprint_finite (h : SosFinitePlanarHistory φ) (d : h.Defect) :
    (h.assignedFootprint d).Finite := by
  cases d with
  | inl a => exact h.outerFootprint_finite a
  | inr g => exact h.carriedFootprint_finite g

/-- The footprint of a base connected component, with physical faces retained. -/
def componentFootprint (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) : Set OrientedReferenceFace :=
  ⋃ d ∈ C.supp, h.assignedFootprint d

/-- Each component has a finite physical footprint. -/
theorem componentFootprint_finite (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) : (h.componentFootprint C).Finite := by
  have hF : (⋃ d : h.Defect, h.assignedFootprint d).Finite :=
    Set.finite_iUnion (fun d => h.assignedFootprint_finite d)
  apply hF.subset
  intro q hq
  obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_iUnion.mpr ⟨d, hd⟩

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## Construction helpers

Namespace and implicit variables are those of the declarations above.

```lean
theorem assignedFootprint_finite (h: SosFinitePlanarHistory φ) (d: h.Defect):
 (h.assignedFootprint d).Finite
```

```lean
theorem componentFootprint_finite (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent): (h.componentFootprint C).Finite
```

* `φ` is the planar reference; `h` retains both unordered defect families.
* `d` retains the outer/inner direction label; `C` is an actual connected
 component of the carried-footprint overlap graph.
* Outer and inner footprints are the full dot-and-wall physical faces.
 Inner faces are based on the intermediate and carried through every owner.
* Conclusions assert finiteness of those exact sets, without a chosen
 torus realization or a window cutoff.
* These helpers do not assert uniform confinement for all histories of P.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `planarHistory_state_ends`

```lean
theorem planarHistory_state_ends {τ : Cube → Bool} (σ : SosFinitePlanarState τ)
    (i : Fin 3) (hτ : HasFiberEnds i τ) : HasFiberEnds i σ.1
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistory_defectSupport_finite`

```lean
theorem planarHistory_defectSupport_finite {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) (i : Fin 3) : (axisDefectSupport i σ.1 τ).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `outerFootprint_finite`

```lean
theorem outerFootprint_finite (h : SosFinitePlanarHistory φ) (a : ↥h.outerDefects) :
    (h.outerFootprint a).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `innerFootprint_finite`

```lean
theorem innerFootprint_finite (h : SosFinitePlanarHistory φ) (g : ↥h.innerDefects) :
    (h.innerFootprint g).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `faceCarrier_finite`

```lean
theorem faceCarrier_finite (h : SosFinitePlanarHistory φ) (q : OrientedReferenceFace) :
    (h.faceCarrier q).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `carriedFootprint_finite`

```lean
theorem carriedFootprint_finite (h : SosFinitePlanarHistory φ) (g : ↥h.innerDefects) :
    (h.carriedFootprint g).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentFootprint`

```lean
def componentFootprint (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) : Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
