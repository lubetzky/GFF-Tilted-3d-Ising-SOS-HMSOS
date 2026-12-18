-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicInnerCylinderBox
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicSliceImage
public import TiltedIsing.Impl.Interface.GraphSurfacePaths

/-! # Exact normal-dot recovery on an embedded transverse sheet

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A reference normal dot is the unique
transition on its complete sorted fiber. Matching its full physical face
orbit and its embedded transverse slot therefore recovers the actual
physical dot, without a height sample or additional face-test premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Every actual normal reference face is exactly the transition dot
of its complete graph fiber, including the positive occupied-side label. -/
theorem planarHistory_normalFace_eq_dot (i : Fin 3) (τ : Cube → Bool) (h : Square → ℤ)
    (hg : AxisHeightGraph i τ h) (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces τ) (hi : q.1.2 = i) :
    q = axisColumnDot i (axisPlanePoint i q.1.1) (h (axisPlanePoint i q.1.1)) := by
  let v := axisPlanePoint i q.1.1
  let k := cubeCoord q.1.1 i
  have he : axisColumnCube i v k = q.1.1 := by fin_cases i <;> rfl
  have hn : q.1.1 + TiltedIsing.unitVec i = axisColumnCube i v (k + 1) := by
    rw [axisColumnCube_succ, he]
  have ht : τ q.1.1 = decide (k < h v) := by rw [← he]; exact hg v k
  have hf : τ (q.1.1 + TiltedIsing.unitVec i) = decide (k + 1 < h v) := by
    rw [hn]; exact hg v (k + 1)
  have hne : decide (k < h v) ≠ decide (k + 1 < h v) := by
    have hh := hq.1
    change τ q.1.1 ≠ τ (q.1.1 + TiltedIsing.unitVec q.1.2) at hh
    rwa [hi, ht, hf] at hh
  have hk : k = h v - 1 := by
    by_cases ha : k < h v <;> by_cases hb : k + 1 < h v <;>
      simp only [ha, hb, decide_true, decide_false] at hne <;> first | contradiction | omega
  have htrue : τ q.1.1 = true := by rw [ht, hk]; simp
  have hs : q.2 = true := hq.2.symm.trans htrue
  apply Prod.ext
  · apply Prod.ext
    · exact he.symm.trans (congrArg (axisColumnCube i v) hk)
    · exact hi
  · exact hs

/-- Recover a reference normal dot from its actual orbit image in a
prescribed face mask when both physical transverse slots embed. -/
theorem planarHistory_normalDot_mem_of_orbitContainment {n Θ₁ Θ₂ : ℕ+}
    (i : Fin 3) (τ : Cube → Bool) (h : Square → ℤ) (hg : AxisHeightGraph i τ h)
    (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces τ)
    (V : Set Square)
    (hAV : ∀ r ∈ A, axisPlanePoint i r.1.1 ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (v : Square) (hv : v ∈ V)
    (himage : ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (axisColumnDot i v (h v))) :
    axisColumnDot i v (h v) ∈ A := by
  obtain ⟨r, hr, her⟩ := himage
  have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ i r (axisColumnDot i v (h v)) her
  have hi : r.1.2 = i := hl.1
  have hp : axisPlanePoint i r.1.1 = v := hV (hAV r hr) hv
    (by simpa only [axisColumnDot, axisColumnCube_plane] using hl.2.1)
  have he := planarHistory_normalFace_eq_dot i τ h hg r (hA hr) hi
  rw [hp] at he
  exact he ▸ hr

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryNormalDotRecovery

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_normalFace_eq_dot`

```lean
theorem planarHistory_normalFace_eq_dot (i: Fin 3) (τ : Cube → Bool) (h: Square → ℤ)
 (hg: AxisHeightGraph i τ h) (q: OrientedReferenceFace)
 (hq: q ∈ orientedReferenceFaces τ) (hi: q.1.2 = i):
 q = axisColumnDot i (axisPlanePoint i q.1.1) (h (axisPlanePoint i q.1.1))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_normalDot_mem_of_orbitContainment`

```lean
theorem planarHistory_normalDot_mem_of_orbitContainment {n Θ₁ Θ₂ : ℕ+}
 (i: Fin 3) (τ : Cube → Bool) (h: Square → ℤ) (hg: AxisHeightGraph i τ h)
 (A: Set OrientedReferenceFace) (hA: A ⊆ orientedReferenceFaces τ)
 (V: Set Square)
 (hAV: ∀ r ∈ A, axisPlanePoint i r.1.1 ∈ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
 (v: Square) (hv: v ∈ V)
 (himage: ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (axisColumnDot i v (h v))):
 axisColumnDot i v (h v) ∈ A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
