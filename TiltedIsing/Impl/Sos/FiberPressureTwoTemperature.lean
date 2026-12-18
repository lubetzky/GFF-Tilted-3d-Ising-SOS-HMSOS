-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FiberPressureNode

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The unrestricted outer HMSOS partition, indexed by the actual unique
outer defect families and intermediate states (Corollary 4.14 [`cor:sos-fiber-pressure`]; the proof of Corollary 4.14 [`cor:sos-fiber-pressure`]). -/
def sosHmsosFiberPartition (t : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) : ENNReal :=
  ∑' O : SosOuterHistoryLayer φ hφ,
    ENNReal.ofReal (Real.exp (-t *
      ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1)))

/-- The physical two-temperature history weight (Corollary 4.14 [`cor:sos-fiber-pressure`]). -/
def sosTwoTemperatureWeight (t₁ t₂ : ℝ) {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : ENNReal :=
  ENNReal.ofReal (Real.exp
    (-t₁ * ((TiltedIsing.isingEnergy n h.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1) -
      t₂ * ((TiltedIsing.isingEnergy n h.finalSurface : ℝ) - TiltedIsing.isingEnergy n h.intermediate)))

/-- Two-temperature comparison in Corollary 4.14 [`cor:sos-fiber-pressure`].
The one-step rate and threshold are absolute and precede all periods. -/
theorem sosFiberPressure_twoTemperature :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t₁ t₂ : ℝ,
      t₀ ≤ t₂ → t₀ ≤ t₁ - C * Real.exp (-t₂ / 64) →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosTwoTemperatureWeight t₁ t₂ h) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t₂ / 64) *
          (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) *
        sosHmsosFiberPartition (t₁ - C * Real.exp (-t₂ / 64)) φ hφ := by
  obtain ⟨C, t₀, hC, hb⟩ := sosBudget_actualLayerBounds
  refine ⟨C, t₀, hC, ?_⟩
  intro t₁ t₂ ht₂ _ n Θ₁ Θ₂ φ hφ
  let ε := C * Real.exp (-t₂ / 64)
  let W := periodicFiberPressureWindow n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  have hW : (W : Set (SosExpansionPlaquette φ hφ)) = Set.univ := by
    ext q
    cases q <;> simp [W, periodicFiberPressureWindow, quotientReferenceWindowAll]
  have hcard : (Set.univ : Set (SosExpansionPlaquette φ hφ)).ncard =
      periodicFiberPressureArea n Θ₁ Θ₂ := by
    rw [← hW, Set.ncard_coe_finset]
    exact (periodicFiberPressureWindow_card n Θ₁ Θ₂
      (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ)).1
  have hout (O : SosOuterHistoryLayer φ hφ) :
      sosOuterHistoryLayerAllowed φ hφ O Set.univ := fun _ => Set.subset_univ _
  have hin (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
      sosInnerHistoryLayerAllowed φ hφ Set.univ O I := by
    intro d
    exact (sosOuterPhysicalFootprint_window_iff (sosOuterSurfaceReference φ hφ)
      (historyCarriedFootprint (sosTwoStepHistoryAssemble O I) d)
      (historyCarriedFootprint_subset (sosTwoStepHistoryAssemble O I) d) Set.univ).mp
      (Set.subset_univ _)
  have hinner (O : SosOuterHistoryLayer φ hφ) :
      (∑' I : SosInnerHistoryLayer O,
        ENNReal.ofReal (Real.exp (-t₂ *
          ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) - TiltedIsing.isingEnergy n O.intermediate)))) ≤
      ENNReal.ofReal (Real.exp (ε * ((periodicFiberPressureArea n Θ₁ Θ₂ : ℝ) +
        ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1)))) := by
    have h := (hb t₂ ht₂ n Θ₁ Θ₂ φ hφ Set.univ).2 O (hout O)
    simpa only [if_pos (hin O _), hcard] using h
  let e := sosTwoStepHistoryLayerEquiv φ hφ
  rw [← e.symm.tsum_eq]
  change (∑' p : Σ O : SosOuterHistoryLayer φ hφ, SosInnerHistoryLayer O,
    sosTwoTemperatureWeight t₁ t₂ (sosTwoStepHistoryAssemble p.1 p.2)) ≤ _
  rw [ENNReal.tsum_sigma']
  calc
    _ = ∑' O : SosOuterHistoryLayer φ hφ,
        ENNReal.ofReal (Real.exp (-t₁ *
          ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1))) *
        ∑' I : SosInnerHistoryLayer O, ENNReal.ofReal (Real.exp (-t₂ *
          ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) - TiltedIsing.isingEnergy n O.intermediate))) := by
      apply tsum_congr
      intro O
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro I
      dsimp [e, sosTwoStepHistoryLayerEquiv, sosTwoStepHistoryAssemble, sosTwoTemperatureWeight]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    _ ≤ ∑' O : SosOuterHistoryLayer φ hφ,
        ENNReal.ofReal (Real.exp (-t₁ *
          ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1))) *
        ENNReal.ofReal (Real.exp (ε * ((periodicFiberPressureArea n Θ₁ Θ₂ : ℝ) +
          ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1)))) := by
      apply ENNReal.tsum_le_tsum
      intro O
      exact mul_le_mul_of_nonneg_left (hinner O) (by positivity)
    _ = _ := by
      simp_rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      have halg (a : ℝ) : -t₁ * a + ε * ((periodicFiberPressureArea n Θ₁ Θ₂ : ℝ) + a) =
          ε * (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ) + -(t₁ - ε) * a := by ring
      simp_rw [halg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [ENNReal.tsum_mul_left]
      rfl

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `sosHmsosFiberPartition`

```lean
def sosHmsosFiberPartition (t : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) : ENNReal
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosTwoTemperatureWeight`

```lean
def sosTwoTemperatureWeight (t₁ t₂ : ℝ) {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : ENNReal
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `cor:sos-fiber-pressure two-temperature clause`

```lean
theorem sosFiberPressure_twoTemperature :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t₁ t₂ : ℝ,
      t₀ ≤ t₂ → t₀ ≤ t₁ - C * Real.exp (-t₂ / 64) →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosTwoTemperatureWeight t₁ t₂ h) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t₂ / 64) *
          (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) *
        sosHmsosFiberPartition (t₁ - C * Real.exp (-t₂ / 64)) φ hφ
```

* Absolute one-step rate and threshold: `∃ C t₀` before both temperatures and all geometry.
* Large t₂ and shifted t₁: `t₀ ≤ t₂` and `t₀ ≤ t₁ - C * exp(-t₂/64)`.
* Physical energies E₁,E₂ are the two frozen Ising-energy differences in `sosTwoTemperatureWeight`.
* Complete outer HMSOS sum: `sosHmsosFiberPartition`; actual unordered defect families retain their intermediate states.
* Conclusion: the prefactor exp(ε(t₂)N₀) times the shifted outer partition.
-/
