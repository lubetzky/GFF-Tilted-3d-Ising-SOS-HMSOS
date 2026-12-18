-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FiberPressureNode
public import TiltedIsing.Impl.Sos.FiberConditioning
public import TiltedIsing.Impl.Sos.SosHistoryFiber

@[expose] public section
namespace TiltedIsing.Impl.Sos
open Filter Topology TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Both actual inverse-step distance restrictions, on the full history carrier
(the proof of Corollary 4.14 [`cor:sos-fiber-pressure`]). The slab bound is not part of this event. -/
def sosFiberCutoff (J : ℕ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : Prop :=
  T1FiberTruncation φ.1 h.intermediate J ∧
    T2FiberTruncation h.intermediate h.finalSurface J

private theorem tiltedCarrier_mono {M N : ℕ} (hMN : M ≤ N)
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N := by
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  refine ⟨hσ.1, ?_, ?_⟩
  · intro c hc
    apply hσ.2.1 c
    unfold TiltedIsing.InBottomSlab at hc ⊢
    linarith
  · intro c hc
    apply hσ.2.2 c
    unfold TiltedIsing.InTopSlab at hc ⊢
    linarith

/-- Every actual history eventually belongs to both source inverse-step cutoffs. -/
theorem sosFiberCutoff_eventually (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ∀ᶠ J in atTop, sosFiberCutoff J h := by
  obtain ⟨Mφ, hMφ⟩ := φ.2
  obtain ⟨MS, hMS⟩ := h.finalPeriodic
  let M := max Mφ MS
  have hφM : φ.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    tiltedCarrier_mono (le_max_left _ _) hMφ
  have hSM : h.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    tiltedCarrier_mono (le_max_right _ _) hMS
  let S : SosHistoryFiber n Θ₁ Θ₂ M φ.1 :=
    ⟨⟨h.finalSurface, hSM, h.finalSos⟩, by rw [h.innerTetris, h.outerTetris]⟩
  obtain ⟨J, S', he⟩ := (sosHistoryFiber_truncationLimit n Θ₁ Θ₂ M φ.1 hφM hφ).2.1 S
  have hcut := S'.2.2
  rw [he] at hcut
  change T1FiberTruncation φ.1 (tetris 1 h.finalSurface) J ∧
    T2FiberTruncation (tetris 1 h.finalSurface) h.finalSurface J at hcut
  rw [h.innerTetris] at hcut
  filter_upwards [eventually_ge_atTop J] with K hK
  constructor
  · intro v k hk
    exact hcut.1 v k (lt_of_le_of_lt hK hk)
  · intro v k hk
    exact hcut.2 v k (lt_of_le_of_lt hK hk)

private theorem reference_step (i : Fin 3) (hi : AntitoneIn i φ.1) (c : Cube) (k : ℤ) :
    fiber i φ.1 c k = decide (k < charge (fiber i φ.1 c)) := by
  have hf := axisConfigTetris_eq_self_of_antitone i (Classical.choose φ.2) φ.1
    (Classical.choose_spec φ.2) hi
  have hs := tetris_fiber_sorted i φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ (Classical.choose φ.2) φ.1
      (Classical.choose_spec φ.2) i) c
  rw [hf] at hs
  exact congrFun hs k

/-- The empty history belongs to every distance cutoff, including distance zero. -/
theorem sosFiberCutoff_nonempty (J : ℕ) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosFiberCutoff J h := by
  refine ⟨sosExpansionEmptyHistory φ hφ, ?_, ?_⟩
  · intro v k _
    exact reference_step 0 hφ.1 (0, v.1, v.2) k
  · intro v k _
    exact reference_step 1 hφ.2.1 (v.1, 0, v.2) k

/-- `cor:sos-fiber-pressure#tv-limit`, the proof of Corollary 4.14 [`cor:sos-fiber-pressure`]. The full, unrestricted
periodic history law conditioned on both inverse-step cutoffs has distance
`1 - Z_J/Z` from the full law, and that distance tends to zero. -/
theorem sosFiberPressure_tvLimit :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      let w := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ => Real.exp (-t * h.excess)
      (∀ J h, fiberRestrictedMass w (sosFiberCutoff J) h =
        (if sosFiberCutoff J h then w h / (∑' g, w g) else 0) /
          (fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g))) ∧
      (∀ J, fiberRestrictionTV w (sosFiberCutoff J) =
        1 - fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g)) ∧
      Tendsto (fun J => fiberRestrictionTV w (sosFiberCutoff J)) atTop (𝓝 0) := by
  obtain ⟨C, t₀, hC, hb⟩ := sosFiberPressure_pressureBound
  refine ⟨t₀, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ w
  have hfin : (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      ENNReal.ofReal (w h)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb t ht n Θ₁ Θ₂ φ hφ).2
  have hw : Summable w := by
    exact (ENNReal.summable_toReal hfin).congr fun h =>
      ENNReal.toReal_ofReal (Real.exp_nonneg _)
  have hp : ∀ h, 0 < w h := fun _ => Real.exp_pos _
  exact ⟨fun J => (fiberRestrictionTV_eq w hw hp _ (sosFiberCutoff_nonempty J)).1,
    (fun J => (fiberRestrictionTV_eq w hw hp _ (sosFiberCutoff_nonempty J)).2),
    fiberRestrictionTV_tendsto w hw hp _ sosFiberCutoff_nonempty sosFiberCutoff_eventually⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `sosFiberCutoff`

```lean
def sosFiberCutoff (J : ℕ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : Prop
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosFiberCutoff_eventually`

```lean
theorem sosFiberCutoff_eventually (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ∀ᶠ J in atTop, sosFiberCutoff J h
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosFiberCutoff_nonempty`

```lean
theorem sosFiberCutoff_nonempty (J : ℕ) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosFiberCutoff J h
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `cor:sos-fiber-pressure#tv-limit`

```lean
theorem sosFiberPressure_tvLimit :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      let w := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ => Real.exp (-t * h.excess)
      (∀ J h, fiberRestrictedMass w (sosFiberCutoff J) h =
        (if sosFiberCutoff J h then w h / (∑' g, w g) else 0) /
          (fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g))) ∧
      (∀ J, fiberRestrictionTV w (sosFiberCutoff J) =
        1 - fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g)) ∧
      Tendsto (fun J => fiberRestrictionTV w (sosFiberCutoff J)) atTop (𝓝 0)
```

* Fixed temperature and uniform finiteness threshold: `∃ t₀, ∀ t ≥ t₀`, before periods and reference.
* Complete carrier: `twoStepHistory`; no slab parameter remains.
* Both inverse steps: `sosFiberCutoff J` is the literal T₁/T₂ conjunction.
* Conditional law: the first conjunct divides the full law restricted to the event by its probability.
* Exact TV: second conjunct, `1 - Z_J/Z`, with half the full absolute atom sum as convention.
* Limit as distance J grows: final `Tendsto ... atTop (𝓝 0)`.
-/
