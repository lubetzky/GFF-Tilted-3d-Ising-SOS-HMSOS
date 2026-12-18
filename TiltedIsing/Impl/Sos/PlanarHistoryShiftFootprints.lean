-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationEquiv

/-! # Full intrinsic carried footprints under physical translation

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The intrinsic history translation retains the
actual owner bijections and every creating-owner contribution. This is
the geometric ingredient for removing the common diagonal lift choice.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {φ : PlanarFootprintReference}

/-- Translate the actual unordered outer members of an intrinsic history. -/
def planarHistory_shift_outerEquiv (v : Cube) (h : SosFinitePlanarHistory φ) :
    h.OuterDefect ≃ (h.shift v).OuterDefect :=
  planarHistory_familyShiftEquiv v 0 φ.spin (φ.ends 0) h.outerDefects

/-- Translate the actual unordered inner members over their actual intermediate. -/
def planarHistory_shift_innerEquiv (v : Cube) (h : SosFinitePlanarHistory φ) :
    h.InnerDefect ≃ (h.shift v).InnerDefect :=
  planarHistory_familyShiftEquiv v 1 h.intermediate.1
    (planarHistory_state_ends h.intermediate 1 (φ.ends 1)) h.innerDefects

/-- The intrinsic outer footprint is the full inverse-translated footprint. -/
theorem planarHistory_shift_outerFootprint (v : Cube) (h : SosFinitePlanarHistory φ)
    (a : h.OuterDefect) :
    (h.shift v).outerFootprint (planarHistory_shift_outerEquiv v h a) =
      sosLocalityFaceShift v ⁻¹' h.outerFootprint a := by
  change axisReferenceFootprint 0 (sosLocalitySpinShift v φ.spin)
    (nbhd2 (axisDefectSupport 0 (sosLocalitySpinShift v a.1.1.1)
      (sosLocalitySpinShift v φ.spin))) = _
  rw [sosLocalitySpinShift_axisDefectSupport]
  exact sosLocality_axisReferenceFootprint_shift 0 v φ.spin _

/-- The intrinsic inner footprint is translated on its actual intermediate. -/
theorem planarHistory_shift_innerFootprint (v : Cube) (h : SosFinitePlanarHistory φ)
    (a : h.InnerDefect) :
    (h.shift v).innerFootprint (planarHistory_shift_innerEquiv v h a) =
      sosLocalityFaceShift v ⁻¹' h.innerFootprint a := by
  change axisReferenceFootprint 1 (sosLocalitySpinShift v h.intermediate.1)
    (nbhd2 (axisDefectSupport 1 (sosLocalitySpinShift v a.1.1.1)
      (sosLocalitySpinShift v h.intermediate.1))) = _
  rw [sosLocalitySpinShift_axisDefectSupport]
  exact sosLocality_axisReferenceFootprint_shift 1 v h.intermediate.1 _

/-- The complete intrinsic creating-owner face carrier commutes with translation. -/
theorem planarHistory_shift_faceCarrier (v : Cube) (h : SosFinitePlanarHistory φ)
    (q r : OrientedReferenceFace) :
    r ∈ (h.shift v).faceCarrier q ↔
      sosLocalityFaceShift v r ∈ h.faceCarrier (sosLocalityFaceShift v q) := by
  have hf (σ : Cube → Bool) (q : OrientedReferenceFace) :
      q ∈ orientedReferenceFaces (sosLocalitySpinShift v σ) ↔
        sosLocalityFaceShift v q ∈ orientedReferenceFaces σ := by
    change (_ ≠ _ ∧ _ = _) ↔ (_ ≠ _ ∧ _ = _)
    simp only [sosLocalitySpinShift, sosLocalityFaceShift, Equiv.coe_fn_mk, add_right_comm]
  have hadded (a : h.OuterDefect) :
      q ∈ orientedReferenceFaces (planarHistory_shift_outerEquiv v h a).1.1.1 \
        orientedReferenceFaces (planarHistory_referenceShift v φ).spin ↔
      sosLocalityFaceShift v q ∈ orientedReferenceFaces a.1.1.1 \ orientedReferenceFaces φ.spin := by
    change (q ∈ orientedReferenceFaces (sosLocalitySpinShift v a.1.1.1) ∧
      q ∉ orientedReferenceFaces (sosLocalitySpinShift v φ.spin)) ↔ _
    rw [hf, hf]
    rfl
  rw [SosFinitePlanarHistory.mem_faceCarrier_iff, SosFinitePlanarHistory.mem_faceCarrier_iff]
  constructor
  · rintro (hr | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨congrArg (sosLocalityFaceShift v) hr.1, (hf _ q).mp hr.2.1,
        (hf _ q).mp hr.2.2⟩
    · let b := (planarHistory_shift_outerEquiv v h).symm a
      have he : planarHistory_shift_outerEquiv v h b = a := Equiv.apply_symm_apply _ _
      rw [← he] at ha hr
      exact Or.inr ⟨b, (hadded b).mp ha, by
        rw [planarHistory_shift_outerFootprint] at hr
        exact hr⟩
  · rintro (hr | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨(sosLocalityFaceShift v).injective hr.1, (hf _ q).mpr hr.2.1,
        (hf _ q).mpr hr.2.2⟩
    · refine Or.inr ⟨planarHistory_shift_outerEquiv v h a, (hadded a).mpr ha, ?_⟩
      rw [planarHistory_shift_outerFootprint]
      exact hr

/-- Every carried inner footprint retains its entire all-owner union. -/
theorem planarHistory_shift_carriedFootprint (v : Cube) (h : SosFinitePlanarHistory φ)
    (a : h.InnerDefect) :
    (h.shift v).carriedFootprint (planarHistory_shift_innerEquiv v h a) =
      sosLocalityFaceShift v ⁻¹' h.carriedFootprint a := by
  ext r
  simp only [SosFinitePlanarHistory.carriedFootprint, Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨q, hq, hr⟩
    rw [planarHistory_shift_innerFootprint] at hq
    exact ⟨sosLocalityFaceShift v q, hq, (planarHistory_shift_faceCarrier v h q r).mp hr⟩
  · rintro ⟨q, hq, hr⟩
    let q' := (sosLocalityFaceShift v).symm q
    refine ⟨q', ?_, ?_⟩
    · rw [planarHistory_shift_innerFootprint]
      change sosLocalityFaceShift v q' ∈ h.innerFootprint a
      simpa only [q', Equiv.apply_symm_apply] using hq
    · apply (planarHistory_shift_faceCarrier v h q' r).mpr
      simpa only [q', Equiv.apply_symm_apply] using hr

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual finite-history transport

The statements below are verbatim in their enclosing namespace and
section-variable context. They are proved construction declarations;
source thresholds and source-node quantifiers are not replaced by helper
embedding hypotheses.

* `φ`, `ψ` are actual ended monotone planar references. `Q`, `P.tiles`
 denote the finite lozenge pattern. `hQφ`, `hQψ`, `hφ` place it in the
 containing tilings; `hconn` or `P.connected` is exactly connectedness
 of the induced honeycomb graph on its complete triangle support.
* `h`, `a`, `g`, `d`, `C` are actual complete histories, actual unordered
 stage members and actual carried-overlap components. Window and
 realization witnesses are absent from their counting carrier.
* `hR` is the source scale regime `2 ≤ historyRadius β`. Declarations
 named `of_radius` explicitly expose that construction regime. `hL`
 is the source long-row regime when comparing retained periodic rows.
* Finite windows and transverse embedding records are helper construction
 data; they are to be obtained smallness for the source node.
* `K` is the one integral diagonal displacement of a connected lifted
 pattern. `v` is a general physical translation; owner and transverse-slot
 displacements retain each actual sorting axis and face normal.
* `L`, `U`, `hbox` express the coordinate bounding box of actual
 prescribed physical reference faces. `hP` bounds complete assigned
 footprints. Intermediate normal dots and retained state orders supply
 the quantitative sandwiches; their conclusions bound actual changes.
* Every component-energy conclusion uses the physical isolated bond
 sums and the actual intermediate inner reference. Every slice/tube
 conclusion retains the full interval, center carrier and positive-area
 closure. Exact unions remove repeated incidences only at the set level.
* `summandIncluded` is exactly the nonempty connected enlarged graph
 with prescribed exact union. `summandThin` is exactly the source
 high-excess mass threshold, and fat is its complement.
* `SosPlanarHistoryPattern.extendable` is a property, not another
 reference counting label. `sosPlanarEnlargedParts` evaluates the
 literal full/thin/fat history sums in one auxiliary containing reference;
 `eq_literal` and `historyEquiv_data` eliminate that reference choice.

### `planarHistory_shift_outerEquiv`

```lean
def planarHistory_shift_outerEquiv (v: Cube) (h: SosFinitePlanarHistory φ):
 h.OuterDefect ≃ (h.shift v).OuterDefect
```

### `planarHistory_shift_innerEquiv`

```lean
def planarHistory_shift_innerEquiv (v: Cube) (h: SosFinitePlanarHistory φ):
 h.InnerDefect ≃ (h.shift v).InnerDefect
```

### `planarHistory_shift_outerFootprint`

```lean
theorem planarHistory_shift_outerFootprint (v: Cube) (h: SosFinitePlanarHistory φ)
 (a: h.OuterDefect):
 (h.shift v).outerFootprint (planarHistory_shift_outerEquiv v h a) =
 sosLocalityFaceShift v ⁻¹' h.outerFootprint a
```

### `planarHistory_shift_innerFootprint`

```lean
theorem planarHistory_shift_innerFootprint (v: Cube) (h: SosFinitePlanarHistory φ)
 (a: h.InnerDefect):
 (h.shift v).innerFootprint (planarHistory_shift_innerEquiv v h a) =
 sosLocalityFaceShift v ⁻¹' h.innerFootprint a
```

### `planarHistory_shift_faceCarrier`

```lean
theorem planarHistory_shift_faceCarrier (v: Cube) (h: SosFinitePlanarHistory φ)
 (q r: OrientedReferenceFace):
 r ∈ (h.shift v).faceCarrier q ↔
 sosLocalityFaceShift v r ∈ h.faceCarrier (sosLocalityFaceShift v q)
```

### `planarHistory_shift_carriedFootprint`

```lean
theorem planarHistory_shift_carriedFootprint (v: Cube) (h: SosFinitePlanarHistory φ)
 (a: h.InnerDefect):
 (h.shift v).carriedFootprint (planarHistory_shift_innerEquiv v h a) =
 sosLocalityFaceShift v ⁻¹' h.carriedFootprint a
```

-/
