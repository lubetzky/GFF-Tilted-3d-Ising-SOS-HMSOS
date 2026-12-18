-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional

/-! # The rerooted translation preserves rootedness

Theorem 6.3 [`thm:interface-gff-complete`]; Lemma 6.15 [`lem:physical-reconstruction`]: the physical
histories are stationary under translation followed by the common rerooting that restores
`φ(0) = 0`.  A pure translation would send a rooted history with `φ(v) ≠ 0` to an unrooted one, so a
rooted law could not be stationary with nonzero mean slopes; this file checks that the rerooted
translation `interfacePhysicalHistoryShift` of `InterfacePhysicalHistoryCarrier` preserves rootedness.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Tetris

/-- The rerooted translation of a history whose reference has proper vertical ends over the new
origin column is again rooted: `φ'(0) = φ(v) - φ(v) = 0`. -/
theorem interfacePhysicalHistoryShift_rooted (v : ℤ × ℤ) (h : InterfacePhysicalHistory)
    (hends : HasEnds (fun z => h.reference (v.1, v.2, z))) :
    InterfacePhysicalHistoryRooted (interfacePhysicalHistoryShift v h) := by
  set k : ℤ := TiltedIsing.columnHeight h.reference v with hk
  have hroot : TiltedIsing.columnHeight
      (interfaceHistoryRerootField k (interfaceHistoryTranslateField v h.reference)) (0, 0) = 0 := by
    rw [← charge_column_eq_columnHeight]
    have hω : charge (fun z => h.reference (v.1, v.2, z)) = k := by
      rw [hk, ← charge_column_eq_columnHeight]
      rfl
    have hs := charge_shift (fun z => h.reference (v.1, v.2, z)) hends (-k)
    rw [hω] at hs
    have hcol : (fiber 2 (interfaceHistoryRerootField k
          (interfaceHistoryTranslateField v h.reference)) (0, 0, 0)) =
        fun z => h.reference (v.1, v.2, z - -k) := by
      funext z
      simp [fiber, setCubeCoord, interfaceHistoryRerootField, interfaceHistoryTranslateField]
    rw [hcol, hs]
    ring
  exact hroot

/-!
## Statement — `interfacePhysicalHistoryShift_rooted`

Source: Theorem 6.3 [`thm:interface-gff-complete`] (rooted by `φ(0)=0`, stationary under physical
translations followed by the common rerooting), Lemma 6.15 [`lem:physical-reconstruction`].

```lean
theorem interfacePhysicalHistoryShift_rooted (v : ℤ × ℤ) (h : InterfacePhysicalHistory)
    (hends : HasEnds (fun z => h.reference (v.1, v.2, z))) :
    InterfacePhysicalHistoryRooted (interfacePhysicalHistoryShift v h)
```

Premise `hends`: the reference column over `v` has the source's vertical ends (occupied far below,
vacant far above, Definition 2.1 [`def:tetris-charge`]); it holds for every column of every valid history (the reference is
a sorted surface). No constants.
-/

/-! ## The pure translation is incompatible with rooting and nonzero slopes

The former statement used the pure translation as the stationarity action. The next lemma shows
that this is contradictory: a law that is almost surely rooted by `φ(0) = 0`, invariant under pure
translation by `v` and has an integrable reference slope in direction `v` has zero mean slope there.
-/

open MeasureTheory in
/-- The pure translation of all four fields of a history. -/
def interfacePhysicalHistoryPureShift (v : ℤ × ℤ) (h : InterfacePhysicalHistory) :
    InterfacePhysicalHistory :=
  ⟨interfaceHistoryTranslateField v h.interface, interfaceHistoryTranslateField v h.sorting,
    interfaceHistoryTranslateField v h.middle, interfaceHistoryTranslateField v h.reference⟩

theorem measurable_interfacePhysicalHistoryPureShift (v : ℤ × ℤ) :
    Measurable (interfacePhysicalHistoryPureShift v) :=
  measurable_interfacePhysicalHistory_mk
    ((measurable_interfaceHistoryTranslateField v).comp measurable_interfacePhysicalHistory_interface)
    ((measurable_interfaceHistoryTranslateField v).comp measurable_interfacePhysicalHistory_sorting)
    ((measurable_interfaceHistoryTranslateField v).comp measurable_interfacePhysicalHistory_middle)
    ((measurable_interfaceHistoryTranslateField v).comp measurable_interfacePhysicalHistory_reference)

/-- The column height of a translated field at the origin column is the height of the original at
the translation vector. -/
theorem columnHeight_translateField_origin (v : ℤ × ℤ) (f : Cube → Bool) :
    TiltedIsing.columnHeight (interfaceHistoryTranslateField v f) (0, 0) =
      TiltedIsing.columnHeight f v := by
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  congr 1
  funext z
  simp [fiber, setCubeCoord, interfaceHistoryTranslateField]

open MeasureTheory in
/-- Under pure-translation invariance and almost sure rooting, the reference height at the
translation vector vanishes almost surely, so no nonzero mean slope is possible. -/
theorem interfacePurePhysicalShift_rooted_ae_zero
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (v : ℤ × ℤ)
    (hstat : MeasurePreserving (interfacePhysicalHistoryPureShift v) μ μ)
    (hroot : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory), InterfacePhysicalHistoryRooted h) :
    ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory), TiltedIsing.columnHeight h.reference v = 0 := by
  have hmap : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory),
      InterfacePhysicalHistoryRooted (interfacePhysicalHistoryPureShift v h) :=
    hstat.quasiMeasurePreserving.ae hroot
  filter_upwards [hmap] with h hh
  unfold InterfacePhysicalHistoryRooted at hh
  rw [← hh]
  exact (columnHeight_translateField_origin v h.reference).symm

open MeasureTheory in
/-- The pure-translation form of the stationarity clause is contradictory with almost sure rooting
and a nonzero reference mean slope: if `μ` is rooted and invariant under the pure translation by the
slope step `e_i`, the mean of `φ(e_i) - φ(0)` is `0`, whereas `thm:interface-gff-complete` asks for
`-θ_i` with `θ_i > 0`. -/
theorem interfacePurePhysicalShift_meanSlope_eq_zero
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (i : Fin 2) (θ : ℝ)
    (hstat : MeasurePreserving
      (interfacePhysicalHistoryPureShift (physicalSlopeBaseStep i)) μ μ)
    (hroot : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory), InterfacePhysicalHistoryRooted h)
    (hslope : ∫ x : ℤ × ℤ → ℤ, ((x (physicalSlopeBaseStep i) - x 0 : ℤ) : ℝ)
      ∂((μ.map (interfacePhysicalHistoryHeight 2) : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
        Measure (ℤ × ℤ → ℤ)) = -θ) : θ = 0 := by
  have hzero := interfacePurePhysicalShift_rooted_ae_zero μ (physicalSlopeBaseStep i) hstat hroot
  have hmeas : Measurable fun x : ℤ × ℤ → ℤ =>
      ((x (physicalSlopeBaseStep i) - x 0 : ℤ) : ℝ) :=
    measurable_from_top.comp
      ((measurable_pi_apply (physicalSlopeBaseStep i)).sub (measurable_pi_apply 0))
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_interfacePhysicalHistoryHeight 2).aemeasurable
      hmeas.aestronglyMeasurable] at hslope
  have hint : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory),
      ((interfacePhysicalHistoryHeight 2 h (physicalSlopeBaseStep i) -
        interfacePhysicalHistoryHeight 2 h 0 : ℤ) : ℝ) = 0 := by
    filter_upwards [hzero, hroot] with h h1 h2
    have e : interfacePhysicalHistoryHeight 2 h = TiltedIsing.columnHeight h.reference := by
      simp [interfacePhysicalHistoryHeight]
    rw [e, h1]
    have h2' : TiltedIsing.columnHeight h.reference (0, 0) = 0 := h2
    simp only [Prod.mk_zero_zero] at h2'
    simp [h2']
  rw [integral_congr_ae hint] at hslope
  simpa using hslope.symm

end TiltedIsing.Impl.Transfer

end

/-!
## Statement — the pure translation is contradictory (defect D2)

Source: Theorem 6.3 [`thm:interface-gff-complete`]; Lemma 6.15 [`lem:physical-reconstruction`]
("stationary under physical translations followed by this common rerooting").

```lean
theorem interfacePurePhysicalShift_meanSlope_eq_zero
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (i : Fin 2) (θ : ℝ)
    (hstat : MeasurePreserving
      (interfacePhysicalHistoryPureShift (physicalSlopeBaseStep i)) μ μ)
    (hroot : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory), InterfacePhysicalHistoryRooted h)
    (hslope : ∫ x : ℤ × ℤ → ℤ, ((x (physicalSlopeBaseStep i) - x 0 : ℤ) : ℝ)
      ∂((μ.map (interfacePhysicalHistoryHeight 2) : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
        Measure (ℤ × ℤ → ℤ)) = -θ) : θ = 0
```

Meaning: the stationarity clause of the former `InterfaceGffCompleteStatement`, which used the pure
translation `interfacePhysicalHistoryPureShift` (this file), the a.s. rooting clause and the mean-slope
clause `E[φ(e_i) - φ(0)] = -θ_i` with `θ_i > 0` were jointly unsatisfiable. The statement uses
the rerooted translation `interfacePhysicalHistoryShift`
(`InterfacePhysicalHistoryCarrier.lean`), which preserves rootedness
(`interfacePhysicalHistoryShift_rooted`, premise: the reference column over `v` has proper vertical
ends, which holds for valid histories). Constants: none. The same defect (pure reindexing of sites
acting on a rooted height coordinate) was removed from the joint carrier by deleting the height
coordinate (see `InterfaceJointCarrier.lean`).
-/
