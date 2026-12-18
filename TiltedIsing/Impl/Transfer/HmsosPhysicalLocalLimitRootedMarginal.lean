-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitApplication

/-! # The physical marginal rooted by its own height

Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Common reference rooting is undone after taking the
physical marginal. Every finite rooted window needs only its union
with the origin, so convergence follows from the same joint law.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The physical height rooted at its own origin. -/
def hmsosPhysicalRootedHeight (p : (HexCoord → ℤ) × (HexCoord → ℤ)) : HexCoord → ℤ :=
  fun z => p.2 z-p.2 0

theorem hmsosPhysicalRootedHeight_continuous : Continuous hmsosPhysicalRootedHeight := by
  unfold hmsosPhysicalRootedHeight
  fun_prop

/-- The original finite physical Gibbs law on height functions. -/
def hmsosPhysicalRootedHeightMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Measure (HexCoord → ℤ) :=
  (ENNReal.ofReal (physicalHmsosAtomPartition β n Θ₁ Θ₂))⁻¹ •
    Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
      ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H) • Measure.dirac H.val)

/-- Undoing the common root recovers each original physical atom exactly. -/
theorem hmsosPhysicalRootedHeight_atom {n Θ₁ Θ₂ : ℕ+} (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    hmsosPhysicalRootedHeight (hmsosPhysicalCommonRootPair H) = H.val := by
  funext z
  have hz := H.property.2
  simp only [hmsosPhysicalRootedHeight,hmsosPhysicalCommonRootPair,physicalPalmCommonRoot,
    physicalHmsosTranslate,Prod.fst,Prod.snd,sub_zero]
  change H.val z + -rootingT1Height H.val 0-(H.val 0 + -rootingT1Height H.val 0) = H.val z
  have hz0 : H.val (0 : HexCoord) = 0 := hz
  rw [hz0]
  ring

/-- The common-root law's rerooted physical marginal is the actual Gibbs law. -/
theorem hmsosPhysicalCommonRootMeasure_rootedHeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map hmsosPhysicalRootedHeight =
      hmsosPhysicalRootedHeightMeasure β n Θ₁ Θ₂ := by
  rw [hmsosPhysicalCommonRootMeasure,Measure.map_smul _ hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable,
    Measure.map_sum]
  · simp only [Measure.map_smul _ hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable,
      Measure.map_dirac,hmsosPhysicalRootedHeight_atom]
    rfl
  · exact hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable

/-- Rooted-height windows are continuous functions of the enlarged joint window. -/
def hmsosPhysicalRootedWindow (F : Finset HexCoord)
    (u : {z : HexCoord // z ∈ insert 0 F} → ℤ × ℤ) : {z : HexCoord // z ∈ F} → ℤ :=
  fun z => (u ⟨z.val,Finset.mem_insert_of_mem z.property⟩).2-(u ⟨0,Finset.mem_insert_self _ _⟩).2

theorem hmsosPhysicalRootedWindow_map (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (F : Finset HexCoord) :
    (μ.map (hmsosPhysicalPairWindow (insert 0 F))).map (hmsosPhysicalRootedWindow F) =
      (μ.map hmsosPhysicalRootedHeight).map (fun h => fun z : {z : HexCoord // z ∈ F} => h z.val) := by
  apply Subtype.ext
  change (((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map
    (hmsosPhysicalPairWindow (insert 0 F))).map (hmsosPhysicalRootedWindow F)) =
      (((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map hmsosPhysicalRootedHeight).map
        (fun h => fun z : {z : HexCoord // z ∈ F} => h z.val))
  rw [Measure.map_map (by unfold hmsosPhysicalRootedWindow; fun_prop)
    (hmsosPhysicalPairWindow_continuous _).measurable,
    Measure.map_map (by fun_prop) hmsosPhysicalRootedHeight_continuous.measurable]
  rfl

/-- Every admissible sequence has the same local limit after physical self-rooting. -/
theorem hmsosPhysicalJointLocalLimit_rootedMarginal
    (β θ₁ θ₂ : ℝ) (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hμ : HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ) :
    ∀ hβ : 0 < β,∀ n Θ₁ Θ₂ : ℕ → ℕ+,HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ F : Finset HexCoord,
        Tendsto (fun k => ((hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
          hmsosPhysicalRootedHeight).map (fun h => fun z : {z : HexCoord // z ∈ F} => h z.val)) atTop
          (𝓝 ((μ.map hmsosPhysicalRootedHeight).map
            (fun h => fun z : {z : HexCoord // z ∈ F} => h z.val))) := by
  intro hβ n Θ₁ Θ₂ hw F
  have hc : Continuous (hmsosPhysicalRootedWindow F) := by unfold hmsosPhysicalRootedWindow; fun_prop
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hμ hβ n Θ₁ Θ₂ hw (insert 0 F)) hc
  simpa only [hmsosPhysicalRootedWindow_map] using ht

/-- Finite-window convergence of the original physical Gibbs height laws. -/
def HmsosPhysicalRootedLocalLimit (β θ₁ θ₂ : ℝ) (ν : ProbabilityMeasure (HexCoord → ℤ)) : Prop :=
  ∀ hβ : 0 < β,∀ n Θ₁ Θ₂ : ℕ → ℕ+,HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    ∀ F : Finset HexCoord,
      Tendsto (fun k => ((hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
        hmsosPhysicalRootedHeight).map (fun h => fun z : {z : HexCoord // z ∈ F} => h z.val)) atTop
        (𝓝 (ν.map (fun h => fun z : {z : HexCoord // z ∈ F} => h z.val)))

/-- Self-rooted physical local limits are unique as whole height-field laws. -/
theorem hmsosPhysicalRootedLocalLimit_unique (β θ₁ θ₂ : ℝ) (hβ : 0 < β)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (μ ν : ProbabilityMeasure (HexCoord → ℤ))
    (hμ : HmsosPhysicalRootedLocalLimit β θ₁ θ₂ μ)
    (hν : HmsosPhysicalRootedLocalLimit β θ₁ θ₂ ν) : μ = ν := by
  obtain ⟨n,Θ₁,Θ₂,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hF (F : Finset HexCoord) : μ.map (F.restrict) = ν.map (F.restrict) :=
    tendsto_nhds_unique (hμ hβ n Θ₁ Θ₂ hw F) (hν hβ n Θ₁ Θ₂ hw F)
  apply Subtype.ext
  let P := fun F : Finset HexCoord => (μ.map F.restrict : Measure ({z : HexCoord // z ∈ F} → ℤ))
  have hm : IsProjectiveLimit (μ : Measure (HexCoord → ℤ)) P := fun _ => rfl
  have hn : IsProjectiveLimit (ν : Measure (HexCoord → ℤ)) P := by
    intro F
    exact congrArg Subtype.val (hF F).symm
  exact hm.unique hn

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

### `hmsosPhysicalRootedHeight_continuous`

```lean
theorem hmsosPhysicalRootedHeight_continuous: Continuous hmsosPhysicalRootedHeight
```

### `hmsosPhysicalRootedHeight_atom`

```lean
theorem hmsosPhysicalRootedHeight_atom {n Θ₁ Θ₂ : ℕ+} (H: PhysicalHmsosRoot n Θ₁ Θ₂):
 hmsosPhysicalRootedHeight (hmsosPhysicalCommonRootPair H) = H.val
```

### `hmsosPhysicalCommonRootMeasure_rootedHeight`

```lean
theorem hmsosPhysicalCommonRootMeasure_rootedHeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+):
 (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map hmsosPhysicalRootedHeight =
 hmsosPhysicalRootedHeightMeasure β n Θ₁ Θ₂
```

### `hmsosPhysicalRootedWindow_map`

```lean
theorem hmsosPhysicalRootedWindow_map (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (F: Finset HexCoord):
 (μ.map (hmsosPhysicalPairWindow (insert 0 F))).map (hmsosPhysicalRootedWindow F) =
 (μ.map hmsosPhysicalRootedHeight).map (fun h => fun z: {z: HexCoord // z ∈ F} => h z.val)
```

### `hmsosPhysicalJointLocalLimit_rootedMarginal`

```lean
theorem hmsosPhysicalJointLocalLimit_rootedMarginal
 (β θ₁ θ₂ : ℝ) (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hμ : HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ):
 ∀ hβ : 0 < β,∀ n Θ₁ Θ₂ : ℕ → ℕ+,HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
 ∀ F: Finset HexCoord,
 Tendsto (fun k => ((hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
 hmsosPhysicalRootedHeight).map (fun h => fun z: {z: HexCoord // z ∈ F} => h z.val)) atTop
 (𝓝 ((μ.map hmsosPhysicalRootedHeight).map
 (fun h => fun z: {z: HexCoord // z ∈ F} => h z.val)))
```

### `hmsosPhysicalRootedLocalLimit_unique`

```lean
theorem hmsosPhysicalRootedLocalLimit_unique (β θ₁ θ₂ : ℝ) (hβ : 0 < β)
 (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
 (μ ν : ProbabilityMeasure (HexCoord → ℤ))
 (hμ : HmsosPhysicalRootedLocalLimit β θ₁ θ₂ μ)
 (hν : HmsosPhysicalRootedLocalLimit β θ₁ θ₂ ν): μ = ν
```

-/
