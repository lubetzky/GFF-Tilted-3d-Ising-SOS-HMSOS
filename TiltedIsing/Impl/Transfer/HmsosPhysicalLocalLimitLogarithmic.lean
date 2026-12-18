-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitTailBounds

/-! # The source logarithmic displacement bound

Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The logarithmic coefficient is deterministic at each
fixed temperature; only the additive constant depends on the sample.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical BigOperators
noncomputable section

/-- The actual displacement tail holds at every physical square. -/
theorem hmsosPhysicalCoupling_real_tail_at_site
    (β : ℝ) (hβ : 0 < β) (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hstat : ∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
      (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))))
    (C c c' : ℝ) (Cp : ℝ → ℝ) (hC : 0 < C) (hc : 0 < c)
    (hb : HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp)
    (z : HexCoord) (r : ℝ) (hr : 0 ≤ r) :
    ((μ : Measure _) {p | r ≤ |((hmsosTransferDisplacement p z : ℤ) : ℝ)|}).toReal ≤
      max 1 (2*C)*Real.exp (-(min (c*β) (c*witnessBudget β))*r) := by
  have hE : MeasurableSet {p : (HexCoord → ℤ) × (HexCoord → ℤ) |
      r ≤ |((hmsosTransferDisplacement p 0 : ℤ) : ℝ)|} := by
    unfold hmsosTransferDisplacement
    measurability
  have ht := hmsosLimitingDisplacementBounds_real_tail β hβ _ C c c' Cp hC hc hb r hr
  change (((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map hmsosPhysicalPairDisplacement)
    {x | r ≤ |(x : ℝ)|}).toReal ≤ _ at ht
  rw [Measure.map_apply hmsosPhysicalPairDisplacement_continuous.measurable (by measurability)] at ht
  have he : hmsosPhysicalPairShift z ⁻¹' {p | r ≤ |((hmsosTransferDisplacement p 0 : ℤ) : ℝ)|} =
      {p | r ≤ |((hmsosTransferDisplacement p z : ℤ) : ℝ)|} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_setOf_eq,hmsosTransferDisplacement_shift,
      hmsosDisplacementShift,zero_add]
  rw [← he,(hstat z).measure_preimage hE.nullMeasurableSet]
  exact ht

/-- Summable logarithmic exceedances leave one finite random additive constant. -/
theorem hmsosIntegerField_logarithmic_of_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → HexCoord → ℤ) (hR : Measurable R)
    (C c K : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hK : 3/c < K)
    (htail : ∀ z : HexCoord,∀ r : ℝ,0 ≤ r →
      (μ {ω | r ≤ |((R ω z : ℤ) : ℝ)|}).toReal ≤ C*Real.exp (-c*r)) :
    ∀ᵐ ω ∂μ,∃ B : ℕ,∀ z : HexCoord,
      |((R ω z : ℤ) : ℝ)| ≤ B+K*Real.log (2+physicalBaseRadius z) := by
  let E (z : HexCoord) : Set Ω := {ω | K*Real.log (2+physicalBaseRadius z) ≤ |((R ω z : ℤ) : ℝ)|}
  have hm : Measurable (fun ω => fun z => ((R ω z : ℤ) : ℝ)) := by fun_prop
  have hs := physical_reconstruction_logTail_events_summable
    (fun ω z => ((R ω z : ℤ) : ℝ)) hm C c K hC hc hK htail
  let p : HexCoord → NNReal := fun z => (μ (E z)).toNNReal
  have hp : Summable p := NNReal.summable_coe.mp (by
    simpa only [p,ENNReal.coe_toNNReal_eq_toReal] using hs)
  have hsum : (∑' z,μ (E z)) ≠ (⊤ : ENNReal) := by
    have hh := ENNReal.tsum_coe_ne_top_iff_summable.mpr hp
    have he : (fun z => (p z : ENNReal)) = fun z => μ (E z) := by
      funext z
      exact ENNReal.coe_toNNReal (measure_ne_top _ _)
    rwa [he] at hh
  filter_upwards [MeasureTheory.ae_finite_setOfPred_mem hsum] with ω hω
  let F := hω.toFinset
  refine ⟨∑ z ∈ F,(R ω z).natAbs,?_⟩
  intro z
  have hKpos : 0 < K := lt_trans (div_pos (by norm_num) hc) hK
  have hlog : 0 ≤ Real.log (2+physicalBaseRadius z) := by
    apply Real.log_nonneg
    have hh : 0 ≤ physicalBaseRadius z := by unfold physicalBaseRadius; positivity
    linarith
  by_cases hz : z ∈ F
  · have hsingle := Finset.single_le_sum (fun x (_ : x ∈ F) => Nat.zero_le (R ω x).natAbs) hz
    have hreal : |((R ω z : ℤ) : ℝ)| ≤ ((∑ x ∈ F,(R ω x).natAbs : ℕ) : ℝ) := by
      have he : ((R ω z).natAbs : ℝ) = |((R ω z : ℤ) : ℝ)| := by
        calc
          ((R ω z).natAbs : ℝ) = (((R ω z).natAbs : ℤ) : ℝ) := by simp
          _ = ((|R ω z| : ℤ) : ℝ) := congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs (R ω z))
          _ = |((R ω z : ℤ) : ℝ)| := Int.cast_abs
      rw [← he]
      exact_mod_cast hsingle
    exact hreal.trans (le_add_of_nonneg_right (mul_nonneg hKpos.le hlog))
  · have hn : ¬ K*Real.log (2+physicalBaseRadius z) ≤ |((R ω z : ℤ) : ℝ)| := by
      intro hh
      exact hz (hω.mem_toFinset.mpr hh)
    exact (lt_of_not_ge hn).le.trans (le_add_of_nonneg_left (by positivity))

/-- Stationarity identifies the entire integer displacement law at every site. -/
theorem hmsosPhysicalCoupling_displacement_site_law
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hstat : ∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
      (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))))
    (z : HexCoord) :
    μ.map (fun p => hmsosTransferDisplacement p z) = hmsosPhysicalCouplingDisplacementLaw μ := by
  apply Subtype.ext
  have hh := congrArg (fun m : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)) =>
    m.map hmsosPhysicalPairDisplacement) (hstat z).map_eq
  rw [Measure.map_map hmsosPhysicalPairDisplacement_continuous.measurable (hstat z).measurable] at hh
  have he : (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => hmsosTransferDisplacement p z) =
      hmsosPhysicalPairDisplacement ∘ hmsosPhysicalPairShift z := by
    funext p
    change hmsosTransferDisplacement p z = hmsosTransferDisplacement (hmsosPhysicalPairShift z p) 0
    rw [hmsosTransferDisplacement_shift]
    simp only [hmsosDisplacementShift,zero_add]
  change (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map
    (fun p => hmsosTransferDisplacement p z) = _
  rw [he]
  exact hh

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

### `hmsosPhysicalCoupling_real_tail_at_site`

```lean
theorem hmsosPhysicalCoupling_real_tail_at_site
 (β : ℝ) (hβ : 0 < β) (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hstat: ∀ v: HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
 (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))))
 (C c c' : ℝ) (Cp: ℝ → ℝ) (hC: 0 < C) (hc: 0 < c)
 (hb: HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp)
 (z: HexCoord) (r: ℝ) (hr: 0 ≤ r):
 ((μ : Measure _) {p | r ≤ |((hmsosTransferDisplacement p z: ℤ): ℝ)|}).toReal ≤
 max 1 (2*C)*Real.exp (-(min (c*β) (c*witnessBudget β))*r)
```

### `hmsosIntegerField_logarithmic_of_tail`

```lean
theorem hmsosIntegerField_logarithmic_of_tail
 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
 (R: Ω → HexCoord → ℤ) (hR: Measurable R)
 (C c K: ℝ) (hC: 0 ≤ C) (hc: 0 < c) (hK: 3/c < K)
 (htail: ∀ z: HexCoord,∀ r: ℝ,0 ≤ r →
 (μ {ω | r ≤ |((R ω z: ℤ): ℝ)|}).toReal ≤ C*Real.exp (-c*r)):
 ∀ᵐ ω ∂μ,∃ B: ℕ,∀ z: HexCoord,
 |((R ω z: ℤ): ℝ)| ≤ B+K*Real.log (2+physicalBaseRadius z)
```

### `hmsosPhysicalCoupling_displacement_site_law`

```lean
theorem hmsosPhysicalCoupling_displacement_site_law
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hstat: ∀ v: HexCoord,MeasurePreserving (hmsosPhysicalPairShift v)
 (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))))
 (z: HexCoord):
 μ.map (fun p => hmsosTransferDisplacement p z) = hmsosPhysicalCouplingDisplacementLaw μ
```

-/
