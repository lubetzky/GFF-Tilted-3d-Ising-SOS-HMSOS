-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitHorizontalDensity

/-! # Identifying the unmarked marginal of the decorated limit

Construction helpers for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The diagonal-GFF statement
identifies the actual finite-volume reference law; uniqueness of
weak limits then identifies its marginal in the decorated limit.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Forget the complete marks, retaining every reference edge indicator. -/
def hmsosForgetDecoration (ω : HmsosCommonDiagonalData) : PhysicalPalmDiagonalData PUnit.{1} :=
  (ω.1, PUnit.unit)

theorem hmsosForgetDecoration_continuous : Continuous hmsosForgetDecoration :=
  continuous_fst.prodMk continuous_const

/-- Forgetting arbitrary finite-volume decorations gives exactly the
unmarked complete-fiber Gibbs law, with the same Boltzmann weights. -/
theorem hmsosForgetDecoration_finiteLaw
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (physicalPalmDiagonalLaw β hβ observe).map hmsosForgetDecoration =
      physicalPalmDiagonalLaw β hβ
        (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => (PUnit.unit : PUnit.{1})) := by
  apply Subtype.ext
  change (physicalPalmDiagonalMeasure β observe).map hmsosForgetDecoration =
    physicalPalmDiagonalMeasure β
      (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => (PUnit.unit : PUnit.{1}))
  have hm := hmsosForgetDecoration_continuous.measurable
  simp only [physicalPalmDiagonalMeasure, Measure.map_smul _ hm.aemeasurable,
    Measure.map_sum hm.aemeasurable, Measure.map_dirac' hm]
  rfl

/-- The decorated and unmarked limits of the same actual finite laws
have the same reference marginal. No matching-law identification is a
premise beyond the exact `HmsosDiagonalReferenceLimit` predicate. -/
theorem hmsosPhysicalLocalLimit_referenceMarginal
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) →
      HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe k)) atTop (𝓝 Q))
    (L : StationaryErgodicLozengeLaw) (hL : HmsosDiagonalReferenceLimit β θ₁ θ₂ L) :
    Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation := by
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ Q hQ hmsosForgetDecoration_continuous
  have he := hf.congr' (Filter.Eventually.of_forall fun k =>
    hmsosForgetDecoration_finiteLaw β hβ (observe k))
  exact tendsto_nhds_unique he (hL hβ n Θ₁ Θ₂ hw)

/-- Orientation `i` at the origin black triangle, as an actual edge
cylinder on the decorated diagonal carrier (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
def hmsosOrientationCylinder (i : Fin 3) : Set HmsosCommonDiagonalData :=
  {ω | ω.1 (blackVertex 0, lozengeNeighbor (blackVertex 0) i) = true}

theorem hmsosOrientationCylinder_isClopen (i : Fin 3) :
    IsClopen (hmsosOrientationCylinder i) := by
  exact (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply _).comp continuous_fst)

/-- The raw reference observation preserves each orientation event. -/
theorem hmsosDiagonalMatchingObservation_orientation
    (M : PlaneHoneycombMatching) (i : Fin 3) :
    (hmsosDiagonalMatchingObservation M : PhysicalPalmDiagonalData PUnit.{1}).1
        (blackVertex 0, lozengeNeighbor (blackVertex 0) i) = true ↔
      M.val (blackVertex 0) = i := by
  simp only [hmsosDiagonalMatchingObservation, decide_eq_true_eq, matchingSurface_image,
    Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, hm⟩
    have hp0 : p = 0 := by simpa [blackVertex] using hp
    subst p
    have he := congrArg (edgeOrientation (blackVertex 0)) hm
    exact (M.orientation_eq_edgeOrientation (blackVertex 0)).trans
      (he.trans (edgeOrientation_blackNeighbor 0 i))
  · intro h
    exact ⟨0, rfl, by simp [PeriodicHoneycombMatching.mate, h]⟩

/-- Each reference edge indicator depends on one discrete orientation
coordinate. In particular the reference observation is measurable. -/
theorem hmsosDiagonalMatchingObservation_continuous :
    Continuous hmsosDiagonalMatchingObservation := by
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro e
  let g : Fin 3 → Bool := fun i =>
    decide (e.1.2 = true ∧ lozengeNeighbor e.1 i = e.2)
  have he : (fun M : PlaneHoneycombMatching =>
      (hmsosDiagonalMatchingObservation M : PhysicalPalmDiagonalData PUnit.{1}).1 e) =
      fun M => g (M.val e.1) := by
    funext M
    change decide (e ∈ surfacePlaquetteImage (matchingSurface M)) =
      decide (e.1.2 = true ∧ lozengeNeighbor e.1 (M.val e.1) = e.2)
    congr 1
    apply propext
    rw [matchingSurface_image]
    constructor
    · rintro ⟨p, hp⟩
      have h₁ := congrArg Prod.fst hp
      have h₂ := congrArg Prod.snd hp
      exact ⟨by rw [← h₁]; rfl, by
        simpa only [← h₁, PeriodicHoneycombMatching.mate] using h₂⟩
    · rintro ⟨hc, hm⟩
      have hb : blackVertex e.1.1 = e.1 := by
        exact Prod.ext rfl (by simpa only [blackVertex] using hc.symm)
      exact ⟨e.1.1, Prod.ext hb (by simpa only [PeriodicHoneycombMatching.mate, hb] using hm)⟩
  change Continuous (fun M : PlaneHoneycombMatching =>
    (hmsosDiagonalMatchingObservation M : PhysicalPalmDiagonalData PUnit.{1}).1 e)
  rw [he]
  exact (continuous_of_discreteTopology : Continuous g).comp
    ((continuous_apply e.1).comp continuous_subtype_val)

/-- All three orientation densities of the decorated limit equal the
densities of its identified stationary reference law. -/
theorem hmsosPhysicalLocalLimit_orientationDensities_of_referenceMarginal
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ i : Fin 3, (Q : Measure _).real (hmsosOrientationCylinder i) =
      lozengeOrientationDensity L i := by
  intro i
  let E : Set (PhysicalPalmDiagonalData PUnit.{1}) :=
    {ω | ω.1 (blackVertex 0, lozengeNeighbor (blackVertex 0) i) = true}
  have hE : MeasurableSet E :=
    ((isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply _).comp continuous_fst)).2.measurableSet
  have hq := ProbabilityMeasure.map_apply_of_aemeasurable Q
    hmsosForgetDecoration_continuous.measurable.aemeasurable hE
  have hl := ProbabilityMeasure.map_apply_of_aemeasurable (hmsosLozengeProbabilityLaw L)
    hmsosDiagonalMatchingObservation_continuous.measurable.aemeasurable hE
  have he := congrArg (fun μ : ProbabilityMeasure (PhysicalPalmDiagonalData PUnit.{1}) => μ E) hmarg
  rw [hq, hl] at he
  have hpre : hmsosDiagonalMatchingObservation ⁻¹' E =
      {M | M.val (blackVertex 0) = i} := by
    ext M
    exact hmsosDiagonalMatchingObservation_orientation M i
  rw [hpre] at he
  have he' := congrArg (fun x : NNReal => (x : ENNReal)) he
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at he'
  have hr := congrArg ENNReal.toReal he'
  simpa only [lozengeOrientationDensity, Measure.real,
    hmsosForgetDecoration, E, hmsosOrientationCylinder, Set.preimage_setOf_eq,
    hmsosLozengeProbabilityLaw, ProbabilityMeasure.coe_mk, Prod.zero_eq_mk] using hr

/-- Conditional orientation-density step for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`].
The only additional global dependency is the exact diagonal-GFF statement.
It identifies the same finite complete-fiber reference laws and supplies
their prescribed orientation counts in the limit. -/
theorem hmsosPhysicalLocalLimit_orientationDensities_of_diagonalGff
    (hdiagonal : HmsosDiagonalGffStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ hβ : 0 < β,
      ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ observe : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) →
          HmsosCommonDecoration,
      ∀ Q : ProbabilityMeasure HmsosCommonDiagonalData,
        Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe k)) atTop (𝓝 Q) →
        ∃ L : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw L ∧ HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
          Q.map hmsosForgetDecoration =
            (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation ∧
          ∀ i : Fin 3, (Q : Measure _).real (hmsosOrientationCylinder i) =
            physicalFaceDensities θ₁ θ₂ i := by
  obtain ⟨β₀, hβ₀, hd⟩ := hdiagonal θ₁ θ₂ hθ₁ hθ₂
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ hβpos n Θ₁ Θ₂ hw observe Q hQ
  obtain ⟨L, hm, hl, hρ, _⟩ := hd β hβ
  have href := hmsosPhysicalLocalLimit_referenceMarginal β θ₁ θ₂ hβpos
    n Θ₁ Θ₂ hw observe Q hQ L hl
  exact ⟨L, hm, hl, href, fun i =>
    (hmsosPhysicalLocalLimit_orientationDensities_of_referenceMarginal Q L href i).trans
      (hρ i)⟩

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statements for this provider

These are construction or explicitly named conditional helpers, not a
registration of the parent physical-local-limit or physical-GFF theorem.
The docstring immediately above each declaration gives its tex location.

* Reference/family hypotheses: `φ` is the actual ended monotone reference;
  `σ`, `τ`, and admissible marks have their complete source meanings.
* Windows and coordinates: all displayed `A`, `z`, `c`, `k`, and other
  local data are universally quantified exactly in the Lean statement.
* Quotient hypotheses: equality is of a whole common-list class; no mark
  is quotiented or anchored independently of the rest of its list.
* Law hypotheses: each named `...Statement` or variance input is retained
  verbatim. Thresholds and witnesses occur in the displayed order.
* Convergence and physical-law conditions: where present, `hQ`, `hL`,
  Palm, gradient and displacement conditions are explicit. They are not
  silently discharged by a deterministic decoder identity.
* Conclusions: the final type of each displayed declaration is its exact
  proved conclusion. `..._of_...` declarations remain conditional helpers.

### `hmsosForgetDecoration_continuous`

```lean
theorem hmsosForgetDecoration_continuous : Continuous hmsosForgetDecoration
```

### `hmsosForgetDecoration_finiteLaw`

```lean
theorem hmsosForgetDecoration_finiteLaw
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (physicalPalmDiagonalLaw β hβ observe).map hmsosForgetDecoration =
      physicalPalmDiagonalLaw β hβ
        (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => (PUnit.unit : PUnit.{1}))
```

### `hmsosPhysicalLocalLimit_referenceMarginal`

```lean
theorem hmsosPhysicalLocalLimit_referenceMarginal
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) →
      HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe k)) atTop (𝓝 Q))
    (L : StationaryErgodicLozengeLaw) (hL : HmsosDiagonalReferenceLimit β θ₁ θ₂ L) :
    Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation
```

### `hmsosOrientationCylinder_isClopen`

```lean
theorem hmsosOrientationCylinder_isClopen (i : Fin 3) :
    IsClopen (hmsosOrientationCylinder i)
```

### `hmsosDiagonalMatchingObservation_orientation`

```lean
theorem hmsosDiagonalMatchingObservation_orientation
    (M : PlaneHoneycombMatching) (i : Fin 3) :
    (hmsosDiagonalMatchingObservation M : PhysicalPalmDiagonalData PUnit.{1}).1
        (blackVertex 0, lozengeNeighbor (blackVertex 0) i) = true ↔
      M.val (blackVertex 0) = i
```

### `hmsosDiagonalMatchingObservation_continuous`

```lean
theorem hmsosDiagonalMatchingObservation_continuous :
    Continuous hmsosDiagonalMatchingObservation
```

### `hmsosPhysicalLocalLimit_orientationDensities_of_referenceMarginal`

```lean
theorem hmsosPhysicalLocalLimit_orientationDensities_of_referenceMarginal
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ i : Fin 3, (Q : Measure _).real (hmsosOrientationCylinder i) =
      lozengeOrientationDensity L i
```

### `hmsosPhysicalLocalLimit_orientationDensities_of_diagonalGff`

```lean
theorem hmsosPhysicalLocalLimit_orientationDensities_of_diagonalGff
    (hdiagonal : HmsosDiagonalGffStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ hβ : 0 < β,
      ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ observe : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) →
          HmsosCommonDecoration,
      ∀ Q : ProbabilityMeasure HmsosCommonDiagonalData,
        Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe k)) atTop (𝓝 Q) →
        ∃ L : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw L ∧ HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
          Q.map hmsosForgetDecoration =
            (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation ∧
          ∀ i : Fin 3, (Q : Measure _).real (hmsosOrientationCylinder i) =
            physicalFaceDensities θ₁ θ₂ i
```

-/
