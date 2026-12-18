-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCouplingConvergence
public import TiltedIsing.Impl.Transfer.PhysicalHmsosRootAverage
public import Mathlib.MeasureTheory.Constructions.Projective

/-! # Actual common-root stationarity

§6.2.3 [`sec:hmsos-rooting`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Physical translations act on the
whole compatible pair, and subtract the same reference height from both fields.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Physical base translation followed by the one common reference rerooting. -/
def hmsosPhysicalPairShift (v : HexCoord) (p : (HexCoord → ℤ) × (HexCoord → ℤ)) :
    (HexCoord → ℤ) × (HexCoord → ℤ) :=
  (fun z => p.1 (z+v)-p.1 v,fun z => p.2 (z+v)-p.1 v)

theorem hmsosPhysicalPairShift_continuous (v : HexCoord) : Continuous (hmsosPhysicalPairShift v) := by
  unfold hmsosPhysicalPairShift
  fun_prop

/-- The common-root pair is an explicit simultaneous vertical translate. -/
theorem hmsosPhysicalCommonRootPair_apply {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    hmsosPhysicalCommonRootPair H =
      (fun x => rootingT1Height H.val x-rootingT1Height H.val 0,
        fun x => H.val x-rootingT1Height H.val 0) := by
  have hr := physicalPalm_reference_translate ⟨H.val,H.property.1⟩
    (0,0,-rootingT1Height H.val 0)
  apply Prod.ext
  · funext x
    change rootingT1Height (physicalHmsosTranslate (0,0,-rootingT1Height H.val 0) H.val) x = _
    rw [hr]
    simp [physicalHmsosTranslate,sub_eq_add_neg]
  · funext x
    change physicalHmsosTranslate (0,0,-rootingT1Height H.val 0) H.val x = _
    simp [physicalHmsosTranslate,sub_eq_add_neg]

/-- The actual physical atom rerooting intertwines the common-root action. -/
theorem hmsosPhysicalCommonRootPair_reroot {n Θ₁ Θ₂ : ℕ+}
    (v : HexCoord) (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    hmsosPhysicalCommonRootPair (physicalHmsosReroot v H) =
      hmsosPhysicalPairShift v (hmsosPhysicalCommonRootPair H) := by
  have hr := physicalPalm_reference_translate ⟨H.val,H.property.1⟩ (-v.1,-v.2,-H.val v)
  have hf (x : HexCoord) : rootingT1Height (physicalHmsosReroot v H).val x =
      rootingT1Height H.val (x+v)-H.val v := by
    change rootingT1Height (physicalHmsosTranslate (-v.1,-v.2,-H.val v) H.val) x = _
    rw [hr]
    simp [physicalHmsosTranslate,sub_eq_add_neg]
    rfl
  rw [hmsosPhysicalCommonRootPair_apply,hmsosPhysicalCommonRootPair_apply]
  apply Prod.ext
  · funext x
    simp only [hmsosPhysicalPairShift,Prod.fst,hf,zero_add]
    ring
  · funext x
    simp only [hmsosPhysicalPairShift,Prod.fst,Prod.snd,hf,physicalHmsosReroot_apply,zero_add]
    ring

/-- The exact complete finite-volume physical law is stationary under
physical translations and common rerooting. -/
theorem hmsosPhysicalCommonRootMeasure_stationary (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (v : HexCoord) :
    (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map (hmsosPhysicalPairShift v) =
      hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂ := by
  have hm := (hmsosPhysicalPairShift_continuous v).measurable
  simp only [hmsosPhysicalCommonRootMeasure,Measure.map_smul _ hm.aemeasurable,
    Measure.map_sum hm.aemeasurable,Measure.map_dirac' hm]
  congr 1
  ext E hE
  simp only [Measure.sum_apply _ hE,Measure.smul_apply,smul_eq_mul]
  have hh := (physicalHmsosRerootEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) v).tsum_eq
    (fun H => ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H) *
      Measure.dirac (hmsosPhysicalCommonRootPair H) E)
  calc
    _ = ∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
        ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ (physicalHmsosReroot v H)) *
          Measure.dirac (hmsosPhysicalCommonRootPair (physicalHmsosReroot v H)) E := by
      apply tsum_congr
      intro H
      rw [physicalHmsosReroot_weight,hmsosPhysicalCommonRootPair_reroot]
    _ = _ := hh

/-- View the pair as the single field of pairs with the same finite windows. -/
def hmsosPhysicalPairFieldEquiv : ((HexCoord → ℤ) × (HexCoord → ℤ)) ≃ᵐ (HexCoord → ℤ × ℤ) where
  toFun p z := (p.1 z,p.2 z)
  invFun f := (fun z => (f z).1,fun z => (f z).2)
  left_inv := by intro p; rfl
  right_inv := by intro f; funext z; exact Prod.eta (f z)
  measurable_toFun := by
    change Measurable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => fun z => (p.1 z,p.2 z))
    fun_prop
  measurable_invFun := by
    change Measurable (fun f : HexCoord → ℤ × ℤ => (fun z => (f z).1,fun z => (f z).2))
    fun_prop

set_option backward.isDefEq.respectTransparency false in
/-- Equality on every finite physical window determines the entire pair law. -/
theorem hmsosPhysicalPairMeasure_eq_of_windows
    (μ ν : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (h : ∀ F : Finset HexCoord, μ.map (hmsosPhysicalPairWindow F) =
      ν.map (hmsosPhysicalPairWindow F)) : μ = ν := by
  apply Subtype.ext
  let e := hmsosPhysicalPairFieldEquiv
  let P := fun F : Finset HexCoord => ((μ.map (hmsosPhysicalPairWindow F)) : Measure ({z : HexCoord // z ∈ F} → ℤ × ℤ))
  have hμ : IsProjectiveLimit ((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map e) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) e.measurable]
    rfl
  have hν : IsProjectiveLimit ((ν : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map e) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) e.measurable]
    exact congrArg Subtype.val (h F).symm
  have hh := hμ.unique hν
  have hback := congrArg (fun m => m.map e.symm) hh
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at hback
  simp only [e.symm_comp_self,Measure.map_id] at hback
  convert hback using 1 <;> rfl

/-- The finite window needed to translate and commonly reroot a given window. -/
def hmsosPhysicalShiftWindowDomain (F : Finset HexCoord) (v : HexCoord) : Finset HexCoord :=
  insert v (F.image (fun z => z+v))

/-- Translation and common rerooting use only this enlarged finite window. -/
def hmsosPhysicalShiftWindow (F : Finset HexCoord) (v : HexCoord)
    (w : {z : HexCoord // z ∈ hmsosPhysicalShiftWindowDomain F v} → ℤ × ℤ) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ := fun z =>
  let a := w ⟨z.val+v,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩)⟩
  let b := (w ⟨v,Finset.mem_insert_self _ _⟩).1
  (a.1-b,a.2-b)

theorem hmsosPhysicalShiftWindow_continuous (F : Finset HexCoord) (v : HexCoord) :
    Continuous (hmsosPhysicalShiftWindow F v) := by
  unfold hmsosPhysicalShiftWindow
  fun_prop

/-- The compatible family implements every genuine physical translation. -/
theorem hmsosPhysicalShiftWindow_map
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (F : Finset HexCoord) (v : HexCoord) :
    (μ.map (hmsosPhysicalPairShift v)).map (hmsosPhysicalPairWindow F) =
      (μ.map (hmsosPhysicalPairWindow (hmsosPhysicalShiftWindowDomain F v))).map
        (hmsosPhysicalShiftWindow F v) := by
  apply Subtype.ext
  change ((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map _).map _ =
    ((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map _).map _
  rw [Measure.map_map (hmsosPhysicalPairWindow_continuous F).measurable
    (hmsosPhysicalPairShift_continuous v).measurable,
    Measure.map_map (hmsosPhysicalShiftWindow_continuous F v).measurable
      (hmsosPhysicalPairWindow_continuous _).measurable]
  rfl

/-- Genuine physical stationarity passes through the compatible finite
windows. Translated windows are applied separately, without imposing an
action on one fixed finite window. -/
theorem hmsosPhysicalLocalLimit_stationary_of_windowConvergence
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hlocal : ∀ F : Finset HexCoord,
      Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
        (hmsosPhysicalPairWindow F)) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow F)))) :
    ∀ v : HexCoord, MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure _) (μ : Measure _) := by
  intro v
  have hn (k : ℕ) : (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
      (hmsosPhysicalPairShift v) = hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k) :=
    Subtype.ext (hmsosPhysicalCommonRootMeasure_stationary β (n k) (Θ₁ k) (Θ₂ k) v)
  have hμ : μ.map (hmsosPhysicalPairShift v) = μ := by
    apply hmsosPhysicalPairMeasure_eq_of_windows
    intro F
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hlocal (hmsosPhysicalShiftWindowDomain F v)) (hmsosPhysicalShiftWindow_continuous F v)
    simp only [← hmsosPhysicalShiftWindow_map,hn] at ht
    exact tendsto_nhds_unique ht (hlocal F)
  exact ⟨(hmsosPhysicalPairShift_continuous v).measurable,congrArg Subtype.val hμ⟩

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosPhysicalPairShift_continuous`

```lean
theorem hmsosPhysicalPairShift_continuous (v: HexCoord): Continuous (hmsosPhysicalPairShift v)
```

### `hmsosPhysicalCommonRootPair_apply`

```lean
theorem hmsosPhysicalCommonRootPair_apply {n Θ₁ Θ₂ : ℕ+}
 (H: PhysicalHmsosRoot n Θ₁ Θ₂):
 hmsosPhysicalCommonRootPair H =
 (fun x => rootingT1Height H.val x-rootingT1Height H.val 0,
 fun x => H.val x-rootingT1Height H.val 0)
```

### `hmsosPhysicalCommonRootPair_reroot`

```lean
theorem hmsosPhysicalCommonRootPair_reroot {n Θ₁ Θ₂ : ℕ+}
 (v: HexCoord) (H: PhysicalHmsosRoot n Θ₁ Θ₂):
 hmsosPhysicalCommonRootPair (physicalHmsosReroot v H) =
 hmsosPhysicalPairShift v (hmsosPhysicalCommonRootPair H)
```

### `hmsosPhysicalCommonRootMeasure_stationary`

```lean
theorem hmsosPhysicalCommonRootMeasure_stationary (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (v: HexCoord):
 (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map (hmsosPhysicalPairShift v) =
 hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂
```

### `hmsosPhysicalPairMeasure_eq_of_windows`

```lean
theorem hmsosPhysicalPairMeasure_eq_of_windows
 (μ ν : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (h: ∀ F: Finset HexCoord, μ.map (hmsosPhysicalPairWindow F) =
 ν.map (hmsosPhysicalPairWindow F)): μ = ν
```

### `hmsosPhysicalShiftWindow_continuous`

```lean
theorem hmsosPhysicalShiftWindow_continuous (F: Finset HexCoord) (v: HexCoord):
 Continuous (hmsosPhysicalShiftWindow F v)
```

### `hmsosPhysicalShiftWindow_map`

```lean
theorem hmsosPhysicalShiftWindow_map
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (F: Finset HexCoord) (v: HexCoord):
 (μ.map (hmsosPhysicalPairShift v)).map (hmsosPhysicalPairWindow F) =
 (μ.map (hmsosPhysicalPairWindow (hmsosPhysicalShiftWindowDomain F v))).map
 (hmsosPhysicalShiftWindow F v)
```

### `hmsosPhysicalLocalLimit_stationary_of_windowConvergence`

```lean
theorem hmsosPhysicalLocalLimit_stationary_of_windowConvergence
 (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hlocal: ∀ F: Finset HexCoord,
 Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
 (hmsosPhysicalPairWindow F)) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow F)))):
 ∀ v: HexCoord, MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure _) (μ : Measure _)
```

-/
