-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceLocalDecoding

/-! # Local convergence of the actual decoded physical histories

Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. Each physical
cylinder has a finite diagonal determination window almost surely.
Exhausting those windows proves convergence of the decoded cylinder,
and finite-volume agreement transfers it to the physical history law.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped ENNReal

private def interfaceCylinderInterior (E : Set InterfaceJointLimitConfiguration)
    (W : Finset (ℤ × ℤ)) : Set InterfaceJointLimitConfiguration :=
  {x | ∀ y : InterfaceJointLimitConfiguration,
    (∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) → y ∈ E}

private theorem interfaceCylinderInterior_subset (E : Set InterfaceJointLimitConfiguration)
    (W : Finset (ℤ × ℤ)) : interfaceCylinderInterior E W ⊆ E :=
  fun x hx => hx x fun _ _ => ⟨rfl, rfl⟩

private theorem interfaceCylinderInterior_box (E : Set InterfaceJointLimitConfiguration)
    (W : Finset (ℤ × ℤ)) (x y : InterfaceJointLimitConfiguration)
    (hxy : ∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) :
    x ∈ interfaceCylinderInterior E W ↔ y ∈ interfaceCylinderInterior E W := by
  constructor
  · intro hx u hyu
    exact hx u fun z hz => ⟨(hxy z hz).1.trans (hyu z hz).1,
      (hxy z hz).2.trans (hyu z hz).2⟩
  · intro hy u hxu
    exact hy u fun z hz => ⟨(hxy z hz).1.symm.trans (hxu z hz).1,
      (hxy z hz).2.symm.trans (hxu z hz).2⟩

private theorem interfaceConditioned_box_tendsto
    {P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration}
    {μJ : ProbabilityMeasure InterfaceJointLimitConfiguration}
    (hcondition : InterfaceJointHorizontalConditioningStatement P μJ)
    (W : Finset (ℤ × ℤ)) (E : Set InterfaceJointLimitConfiguration)
    (hbox : ∀ x y : InterfaceJointLimitConfiguration,
      (∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (x ∈ E ↔ y ∈ E)) :
    Tendsto (fun n => ((P n : Measure InterfaceJointLimitConfiguration)[|
      interfaceJointHorizontalFace]).real E) atTop
      (𝓝 (((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]).real E)) := by
  let proj := jointLimitProjection (V := InterfaceJointLimitBase) (W := InterfaceJointLimitSurface) W W
  have hpre : E = proj ⁻¹' (proj '' E) := by
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have h₁ : W.restrict y.1 = W.restrict x.1 := congrArg Prod.fst hyx
      have h₂ : W.restrict y.2 = W.restrict x.2 := congrArg Prod.snd hyx
      exact (hbox y x fun z hz => ⟨congrFun h₁ ⟨z, hz⟩, congrFun h₂ ⟨z, hz⟩⟩).mp hy
  have hRatio (μ : Measure InterfaceJointLimitConfiguration) :
      (μ[|interfaceJointHorizontalFace]).real E =
        μ.real (interfaceJointHorizontalFace ∩ E) / μ.real interfaceJointHorizontalFace := by
    simp only [Measure.real, ProbabilityTheory.cond_apply measurableSet_interfaceJointHorizontalFace,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  simp only [hRatio]
  rw [hpre]
  exact hcondition.2.2 W W (proj '' E)

private theorem interfaceCylinderInterior_limit
    (μ : Measure InterfaceJointLimitConfiguration) [IsFiniteMeasure μ]
    (E : Set InterfaceJointLimitConfiguration)
    (hlocal : ∀ᵐ x ∂μ, ∃ W : Finset (ℤ × ℤ), ∀ y : InterfaceJointLimitConfiguration,
      (∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (x ∈ E ↔ y ∈ E)) :
    Tendsto (fun W => μ.real (interfaceCylinderInterior E W)) atTop (𝓝 (μ.real E)) := by
  have hmono : Monotone (interfaceCylinderInterior E) := by
    intro W W' hWW' x hx y hxy
    exact hx y fun z hz => hxy z (hWW' hz)
  have hunion : (⋃ W, interfaceCylinderInterior E W) =ᵐ[μ] E := by
    filter_upwards [hlocal] with x hx
    obtain ⟨W, hW⟩ := hx
    refine propext ⟨?_, ?_⟩
    · intro hx'
      obtain ⟨V, hV⟩ := Set.mem_iUnion.mp hx'
      exact interfaceCylinderInterior_subset E V hV
    · intro hx'
      exact Set.mem_iUnion.mpr ⟨W, fun y hy => (hW y hy).mp hx'⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [measure_congr hunion] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ E)).tendsto.comp ht

/-- A measurable event with an almost surely finite diagonal determination
window has convergent probabilities under the horizontal conditioning. -/
theorem interfaceConditioned_event_tendsto_of_local
    {P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration}
    {μJ : ProbabilityMeasure InterfaceJointLimitConfiguration}
    (hcondition : InterfaceJointHorizontalConditioningStatement P μJ)
    (E : Set InterfaceJointLimitConfiguration) (hE : MeasurableSet E)
    (hlocal : ∀ᵐ x ∂((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
      ∃ W : Finset (ℤ × ℤ), ∀ y : InterfaceJointLimitConfiguration,
        (∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (x ∈ E ↔ y ∈ E)) :
    Tendsto (fun n => ((P n : Measure InterfaceJointLimitConfiguration)[|
      interfaceJointHorizontalFace]).real E) atTop
      (𝓝 (((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]).real E)) := by
  let ν := (μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]
  let νn (n : ℕ+) := (P n : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]
  have hpositive_mass (μ : Measure InterfaceJointLimitConfiguration)
      (h : 0 < μ.real interfaceJointHorizontalFace) : μ interfaceJointHorizontalFace ≠ 0 := by
    intro hz
    simpa [Measure.real, hz] using h
  letI : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure (hpositive_mass _ hcondition.1)
  have hνn : ∀ᶠ n in atTop, IsProbabilityMeasure (νn n) := by
    filter_upwards [hcondition.2.1.eventually (Ioi_mem_nhds hcondition.1)] with n hn
    exact ProbabilityTheory.cond_isProbabilityMeasure (hpositive_mass _ hn)
  have lower (D : Set InterfaceJointLimitConfiguration)
      (hDlocal : ∀ᵐ x ∂ν, ∃ W : Finset (ℤ × ℤ), ∀ y : InterfaceJointLimitConfiguration,
        (∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (x ∈ D ↔ y ∈ D))
      (a : ℝ) (ha : a < ν.real D) :
      ∀ᶠ n in atTop, a < (νn n).real D := by
    obtain ⟨W, hW⟩ := ((interfaceCylinderInterior_limit ν D hDlocal).eventually
      (Ioi_mem_nhds ha)).exists
    have hW' : a < ν.real (interfaceCylinderInterior D W) := hW
    have ht := interfaceConditioned_box_tendsto hcondition W (interfaceCylinderInterior D W)
      (interfaceCylinderInterior_box D W)
    filter_upwards [ht.eventually (Ioi_mem_nhds hW'), hνn] with n hn hprob
    letI := hprob
    exact (show a < (νn n).real (interfaceCylinderInterior D W) from hn).trans_le
      (measureReal_mono (interfaceCylinderInterior_subset D W))
  apply tendsto_order.2
  refine ⟨lower E hlocal, ?_⟩
  intro b hb
  have hclocal : ∀ᵐ x ∂ν, ∃ W : Finset (ℤ × ℤ), ∀ y : InterfaceJointLimitConfiguration,
      (∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (x ∈ Eᶜ ↔ y ∈ Eᶜ) := by
    filter_upwards [hlocal] with x hx
    obtain ⟨W, hW⟩ := hx
    exact ⟨W, fun y hy => not_congr (hW y hy)⟩
  have hb' : 1 - b < ν.real Eᶜ := by
    rw [measureReal_compl hE, probReal_univ]
    linarith
  filter_upwards [lower Eᶜ hclocal (1 - b) hb', hνn] with n hn hprob
  letI := hprob
  rw [measureReal_compl hE, probReal_univ] at hn
  linarith

/-- The actual reference-rooted physical history cylinders converge to the
pushforward of the conditioned joint limit, using the decoder alone. -/
theorem interfacePhysicalHistoryLocalLimit_of_decoding
    {P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration}
    {Q : ℕ+ → Measure InterfacePhysicalHistory}
    {μJ : ProbabilityMeasure InterfaceJointLimitConfiguration}
    (hcondition : InterfaceJointHorizontalConditioningStatement P μJ)
    (hdecode : InterfaceLocalDecoderData P Q μJ)
    (hprobQ : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n)) :
    InterfacePhysicalHistoryConvergesLocally Q
      (((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]).map
        interfaceDecode) := by
  intro A η
  let D := interfacePhysicalHistoryCylinder A η
  let E := interfaceDecode ⁻¹' D
  let ν := (μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]
  have hD : MeasurableSet D := measurableSet_interfacePhysicalHistoryCylinder A η
  have hE : MeasurableSet E := hdecode.measurable hD
  have hlocal : ∀ᵐ x ∂ν, ∃ W : Finset (ℤ × ℤ), ∀ y : InterfaceJointLimitConfiguration,
      (∀ z ∈ W, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (x ∈ E ↔ y ∈ E) := by
    filter_upwards [hdecode.localDetermination A] with x hx
    obtain ⟨W, hW⟩ := hx
    refine ⟨W, fun y hy => ?_⟩
    have hfields (c : Cube) (hc : c ∈ A) :
        ((interfaceDecode x).interface c, (interfaceDecode x).sorting c,
          (interfaceDecode x).middle c, (interfaceDecode x).reference c) =
        ((interfaceDecode y).interface c, (interfaceDecode y).sorting c,
          (interfaceDecode y).middle c, (interfaceDecode y).reference c) := by
      simpa only [Prod.mk.injEq] using hW y hy c hc
    change (∀ c ∈ A, _ = η c) ↔ (∀ c ∈ A, _ = η c)
    constructor <;> intro h c hc
    · exact (hfields c hc).symm.trans (h c hc)
    · exact (hfields c hc).trans (h c hc)
  have hlimit := interfaceConditioned_event_tendsto_of_local hcondition E hE hlocal
  have hdiff := hdecode.finiteVolume A η
  have hreal : Tendsto (fun n => (Q n).real D) atTop (𝓝 (ν.real E)) :=
    hlimit.congr_dist (by simpa only [Real.dist_eq, abs_sub_comm] using hdiff)
  have hνmass : (μJ : Measure InterfaceJointLimitConfiguration) interfaceJointHorizontalFace ≠ 0 := by
    intro h
    have := hcondition.1
    simpa [Measure.real, h] using this
  letI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hνmass
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [Function.comp_def, show ENNReal.ofReal (ν.real E) = ν E from
    ENNReal.ofReal_toReal (measure_ne_top ν E)] at ht
  rw [show ((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]).map
      interfaceDecode (interfacePhysicalHistoryCylinder A η) = ν E from
    Measure.map_apply hdecode.measurable hD]
  refine ht.congr' ?_
  filter_upwards [hprobQ] with n hn
  letI := hn
  exact ENNReal.ofReal_toReal (measure_ne_top (Q n) _)

/-- The Palm identity normalizes the actual reference-rooted history laws. -/
theorem eventually_isProbabilityMeasure_interfaceReferenceRootedHistoryLawSequence
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ θ₁ θ₂ : ℝ, ∀ Θ : ℕ+ → ℕ+ × ℕ+,
      ∀ᶠ n in atTop, IsProbabilityMeasure
        (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) := by
  obtain ⟨β₀, _, hPalm⟩ := interface_palm_conditional_actual U
  refine ⟨β₀, fun β hβ θ₁ θ₂ Θ => ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ+)] with n hn
  obtain ⟨hface, hPalmAt⟩ := hPalm β hβ θ₁ θ₂ Θ n (by exact_mod_cast hn)
  have hpos : interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2)
      interfacePalmHistory U β (by exact_mod_cast hn)
        (interfaceJointHorizontalFace ×ˢ Set.univ) ≠ 0 := by
    rw [hface]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfin : interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2)
      interfacePalmHistory U β (by exact_mod_cast hn)
        (interfaceJointHorizontalFace ×ˢ Set.univ) ≠ ∞ := by
    rw [hface]
    exact ENNReal.ofReal_ne_top
  have hprob := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos hfin
  have he := hPalmAt Set.univ MeasurableSet.univ
  rw [Set.univ_prod_univ, hprob.measure_univ] at he
  exact ⟨he.symm⟩

/-- The cylinder-convergence clause of reconstruction for the actual encoded
laws, from the local convergence, group planarity, mixing and conditioning
of the joint limit. -/
theorem interfacePhysicalHistoryLocalLimit_actual_of_jointLimit
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        InterfaceJointGroupsFinitePlanar μJ →
        InterfaceJointHorizontalConditioningStatement (interfaceJointLaw U β θ₁ θ₂ Θ) μJ →
        InterfacePhysicalHistoryConvergesLocally
          (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ)
          (((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]).map
            interfaceDecode) := by
  obtain ⟨β₁, hβ₁, hDecode⟩ := interfaceLocalDecoding_of_jointLimit U K hK
  obtain ⟨β₂, hProb⟩ := eventually_isProbabilityMeasure_interfaceReferenceRootedHistoryLawSequence U
  refine ⟨max β₁ β₂, hβ₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ μJ hconv hmix hplanar hcond
  exact interfacePhysicalHistoryLocalLimit_of_decoding hcond
    (hDecode β ((le_max_left _ _).trans hβ) θ₁ θ₂ hθ Θ hΘ μJ hconv hmix hplanar)
    (hProb β ((le_max_right _ _).trans hβ) θ₁ θ₂ Θ)

/-! ## Statement

Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
The finite-window conclusion of `interfacePhysicalHistoryLocalLimit_of_decoding`
is local convergence on every finite physical cylinder. The premises are
horizontal conditioning, the actual decoder with its finite-volume and
finite-window clauses, and eventual normalization of the physical laws.
-/

end TiltedIsing.Impl.Transfer
end
