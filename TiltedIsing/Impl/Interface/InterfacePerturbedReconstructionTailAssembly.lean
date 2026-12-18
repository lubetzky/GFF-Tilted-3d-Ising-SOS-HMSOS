-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPrimitiveTails
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionThinGeometry
public import TiltedIsing.Impl.Sos.HistoryScales
import Mathlib.Tactic

/-! # Thin-group rate and combination with the interacting witness tail -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.EnlargedGas MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section

/-- Half the shifted energy pays the thin rate, even with the integer-rounded
history budget and the area charges from deletion and the positive budget. -/
theorem interfacePerturbedThinRate_le_of_bounded_charges
    (β ε η : ℝ) (hβ : 2 ≤ β) (hε : ε ≤ 1) (hη : η ≤ 1)
    (hlarge : 96 ≤ β ^ (2 / 5 : ℝ)) :
    2 * ε - ((β - ε) / 2) * (historyThinThreshold β / (2 * historyBudget β)) + η ≤
      -(1 / 32 : ℝ) * β ^ (2 / 5 : ℝ) := by
  have hβpos : 0 < β := by linarith
  have hs : 1 ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hB : 0 < 2 * historyBudget β := by
    have hceil : 0 < (⌈Real.sqrt β⌉₊ : ℝ) := by
      exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hβpos)
    unfold historyBudget
    positivity
  have hB' : 2 * historyBudget β ≤ 4 * Real.sqrt β := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg β)
    unfold historyBudget
    linarith
  have hδ : 0 ≤ historyThinThreshold β := by
    unfold historyThinThreshold
    positivity
  have hprod : β * historyThinThreshold β = β ^ (2 / 5 : ℝ) * Real.sqrt β := by
    calc
      β * historyThinThreshold β = β ^ (1 : ℝ) * β ^ (-(1 / 10 : ℝ)) := by
        rw [Real.rpow_one, historyThinThreshold]
      _ = β ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hβpos]; norm_num
      _ = β ^ (2 / 5 : ℝ) * Real.sqrt β := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hβpos]
        norm_num
  have henergy : β ^ (2 / 5 : ℝ) / 16 ≤
      (β / 4) * (historyThinThreshold β / (2 * historyBudget β)) := by
    rw [← mul_div_assoc, le_div_iff₀ hB]
    have h := mul_le_mul_of_nonneg_left hB'
      (show 0 ≤ β ^ (2 / 5 : ℝ) / 16 by positivity)
    nlinarith only [h, hprod]
  have hshift := mul_le_mul_of_nonneg_right
    (show β / 4 ≤ (β - ε) / 2 by linarith)
    (div_nonneg hδ hB.le)
  linarith only [henergy, hshift, hlarge, hε, hη]

/-- The fixed-pattern thin envelope at the original geometric scale: only
the weight uses the shifted inverse temperature. The threshold is uniform
over the physical reference surfaces and their enlargement maps. -/
theorem interfacePerturbedThinGroupEnvelope_of_enlargement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1},
      let Atom := @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
      let Face := QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      ∀ (enlarge : Finset Atom → Finset Face),
      (∀ D, mixedFamilyPattern interfacePerturbedExpandedPattern D ⊆ enlarge D) →
      ∀ P : Finset Face, (P : Set Face) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      let thin := interfacePerturbedGeometricGroupIsThin β (2 * historyBudget β) enlarge
      let ε := U.normC * Real.exp (-U.normc * β)
      (∑' G : InterfacePerturbedGeometricGroupsAtPattern enlarge P thin,
        interfacePerturbedGroupActivity (β - ε) (2 * ε) P G.1) ≤
        ENNReal.ofReal (Real.exp (-(1 / 32 : ℝ) * β ^ (2 / 5 : ℝ) * P.card)) := by
  obtain ⟨C, t₀, hC, hbound⟩ := interfacePerturbedThinGroupActivity_le
  let ε := fun β => U.normC * Real.exp (-U.normc * β)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop U.normc_pos)
    simpa only [ε, Function.comp_def, id_eq, neg_mul, mul_zero] using h.const_mul U.normC
  have hε₁ : ∀ᶠ β in atTop, ε β < 1 := hε.eventually (eventually_lt_nhds zero_lt_one)
  have ht : Tendsto (fun β => (β - ε β) / 2) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (2 * a + 1), hε₁] with β hβ hεβ
    linarith
  have hη : Tendsto (fun β => interfacePositiveBudgetRate C ((β - ε β) / 2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_div_const (by norm_num : 0 < (64 : ℝ)))
    simpa only [interfacePositiveBudgetRate, Function.comp_def, neg_div, mul_zero]
      using h.const_mul C
  filter_upwards [eventually_ge_atTop (2 : ℝ), hε₁,
    hη.eventually (eventually_lt_nhds zero_lt_one), ht.eventually_ge_atTop t₀,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop 96]
    with β hβ hεβ hηβ htβ hβlarge
  intro n Θ₁ Θ₂ φ hφ Atom Face enlarge hcover P hP thin εβ
  have hpos : 0 ≤ β - ε β := by linarith
  have hB : 0 < 2 * historyBudget β :=
    mul_pos (by norm_num) (historyBudget_pos (by linarith))
  have hfloor (G : InterfacePerturbedGeometricGroupsAtPattern enlarge P thin) :
      historyThinThreshold β / (2 * historyBudget β) * P.card ≤
        interfacePerturbedGroupEnergy G.1 := by
    obtain ⟨⟨S, hG⟩, hP', hthin⟩ := G.2
    simpa only [hP'] using
      interfacePerturbedGeometricThinEnergyFloor β _ hB enlarge S.1 G.1 hG hthin
  have hrate := interfacePerturbedThinRate_le_of_bounded_charges β (ε β)
    (interfacePositiveBudgetRate C ((β - ε β) / 2)) hβ hεβ.le hηβ.le hβlarge
  refine (hbound (β - ε β) hpos htβ enlarge hcover (2 * ε β)
    (historyThinThreshold β / (2 * historyBudget β)) P thin hP hfloor).trans ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))

/-- The witness and primitive estimates use a common prefactor and decay
constant. Thin patterns are counted in the original quotient, including winding
patterns. The fat event is controlled by the image marginal and the geometric
witness inclusion. -/
theorem interfacePerturbedInteractingTails_of_patternBound_and_witnessTail
    {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    {Ω Image : Type*} [MeasurableSpace Ω] [MeasurableSpace Image]
    (μ : Measure Ω) (ν : Measure Image) (image : Ω → Image) (himage : Measurable image)
    (hmarginal : μ.map image = ν) (x : QuotientHexVertex L) (s : ℕ)
    (β k C c B : ℝ) (hβ : 0 ≤ β) (hC : 0 < C)
    (ha : 2 * max (Real.log 729) (Real.log 2) ≤ k * β ^ (2 / 5 : ℝ))
    (patterns : Finset (Finset (Sym2 (QuotientHexVertex L))))
    (present : Finset (Sym2 (QuotientHexVertex L)) → Set Ω)
    (primitive thin fat : Set Ω) (witness : Set Image) (hwitness : MeasurableSet witness)
    (hcover : primitive ⊆ thin ∪ fat)
    (hroot : ∀ P ∈ patterns, P ∈ TorusPatterns.rootedLozengePatterns x P.card)
    (hsize : ∀ P ∈ patterns, s ≤ P.card)
    (hthin : thin ⊆ ⋃ P ∈ (patterns : Set _), present P)
    (hP : ∀ P ∈ patterns, μ (present P) ≤
      ENNReal.ofReal (Real.exp (-(k * β ^ (2 / 5 : ℝ)) * P.card)))
    (hfat : fat ⊆ image ⁻¹' witness)
    (htail : ν witness ≤ ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) B))) :
    let C' := max 2 C
    let c' := min (k / 2) c
    ν witness ≤ ENNReal.ofReal (C' * Real.exp (-c' * max (s : ℝ) B)) ∧
    μ primitive ≤ ENNReal.ofReal (C' * Real.exp (-c' * β ^ (2 / 5 : ℝ) * s) +
      C' * Real.exp (-c' * max (s : ℝ) B)) := by
  intro C' c'
  have hfat' := interfacePerturbedFatEvent_le_of_witnessTail μ ν image himage hmarginal
    fat witness hwitness hfat C c B s htail
  have hthin' := interfacePerturbedThinEvent_le_of_patternBound μ x s
    (k * β ^ (2 / 5 : ℝ)) ha patterns present thin hroot hsize hthin hP
  have hprim := interfacePerturbedPrimitiveTail_le_of_thin_and_fat μ primitive thin fat
    hcover (k * β ^ (2 / 5 : ℝ)) C c B s hC.le hthin' hfat'
  have hw : C * Real.exp (-c * max (s : ℝ) B) ≤
      C' * Real.exp (-c' * max (s : ℝ) B) := by
    apply mul_le_mul (le_max_right _ _) _ (Real.exp_nonneg _) (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
      ((Nat.cast_nonneg s).trans (le_max_left _ _)))
  have ht : 2 * Real.exp (-(k * β ^ (2 / 5 : ℝ) / 2) * s) ≤
      C' * Real.exp (-c' * β ^ (2 / 5 : ℝ) * s) := by
    apply mul_le_mul (le_max_left _ _) _ (Real.exp_nonneg _) (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left (k / 2) c)
      (show 0 ≤ β ^ (2 / 5 : ℝ) * (s : ℝ) by positivity)
    nlinarith only [h]
  exact ⟨htail.trans (ENNReal.ofReal_le_ofReal hw),
    hprim.trans (ENNReal.ofReal_le_ofReal (add_le_add ht hw))⟩

end
end TiltedIsing.Impl.Interface

/-!
## Interacting tails assembly helper

```lean
theorem interfacePerturbedInteractingTails_of_patternBound_and_witnessTail
    {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    {Ω Image : Type*} [MeasurableSpace Ω] [MeasurableSpace Image]
    (μ : Measure Ω) (ν : Measure Image) (image : Ω → Image) (himage : Measurable image)
    (hmarginal : μ.map image = ν) (x : QuotientHexVertex L) (s : ℕ)
    (β k C c B : ℝ) (hβ : 0 ≤ β) (hC : 0 < C)
    (ha : 2 * max (Real.log 729) (Real.log 2) ≤ k * β ^ (2 / 5 : ℝ))
    (patterns : Finset (Finset (Sym2 (QuotientHexVertex L))))
    (present : Finset (Sym2 (QuotientHexVertex L)) → Set Ω)
    (primitive thin fat : Set Ω) (witness : Set Image) (hwitness : MeasurableSet witness)
    (hcover : primitive ⊆ thin ∪ fat)
    (hroot : ∀ P ∈ patterns, P ∈ TorusPatterns.rootedLozengePatterns x P.card)
    (hsize : ∀ P ∈ patterns, s ≤ P.card)
    (hthin : thin ⊆ ⋃ P ∈ (patterns : Set _), present P)
    (hP : ∀ P ∈ patterns, μ (present P) ≤
      ENNReal.ofReal (Real.exp (-(k * β ^ (2 / 5 : ℝ)) * P.card)))
    (hfat : fat ⊆ image ⁻¹' witness)
    (htail : ν witness ≤ ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) B))) :
    let C' := max 2 C
    let c' := min (k / 2) c
    ν witness ≤ ENNReal.ofReal (C' * Real.exp (-c' * max (s : ℝ) B)) ∧
    μ primitive ≤ ENNReal.ofReal (C' * Real.exp (-c' * β ^ (2 / 5 : ℝ) * s) +
      C' * Real.exp (-c' * max (s : ℝ) B))
```

* μ is the positive history law and ν its image under image, by hmarginal.
* x is the root triangle and s the minimum size. Patterns are counted on the quotient using hroot and hsize.
* hP is the bound summed over the full states at each thin pattern. hfat forces the witness event for a fat group.
* htail is the interacting witness estimate from the RG application, taken as a premise in this helper.
* The first conclusion is the witness estimate and the second is the primitive tail. Both use the same C' and c'.
-/
