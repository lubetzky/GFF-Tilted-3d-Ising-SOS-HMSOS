-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeMixingSwitching
public import TiltedIsing.Impl.Ising.ContourKernelMixingCovariance
public import TiltedIsing.Impl.Ising.ContourKernelMixingTransport
public import TiltedIsing.Impl.Ising.ContourKernelMixingTV
public import TiltedIsing.Impl.Ising.ContourKernelLawIdentification

import Mathlib.Tactic

/-! # Fixed-reference mixing for the full-lattice contour kernel

The two-window switching estimate is passed through the full-lattice box limit
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open Filter
open Topology
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem fullLatticeFixedMixingGasFamilyFinite
    (S : Finset PlanarContour) :
    Finite (ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
      (S : Set PlanarContour)) := by
  let enc : ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
      (S : Set PlanarContour) → S.powerset :=
    fun F => ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have henc : Function.Injective enc := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun T : S.powerset => T.val) h
  exact Finite.of_injective enc henc

private theorem fullLatticeFixedMixing_expectation_one
    {z : PlanarContour → NNReal} {S : Set PlanarContour}
    (π : ContourGas.Law (G := fullLatticeContourGas) z S) :
    ContourGas.expectation π (fun _ => (1 : ℝ)) = 1 := by
  unfold ContourGas.expectation
  simpa only [mul_one] using ContourGas.probability_sum π

private theorem fullLatticeFixedMixing_filling_activity_sum
    (S : Finset PlanarContour) (v : Cube) (β : ℝ) (hβ : 1000 ≤ β) :
    (∑' γ : {γ : PlanarContour // γ ∈ S ∧ γ.filling v = true},
      (planarContourBoltzmannActivity β γ.val : ENNReal)) ≤
      ENNReal.ofReal ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2)) := by
  classical
  let P : PlanarContour → Prop := fun γ => γ.filling v = true
  let T := S.filter P
  let e : {γ : PlanarContour // γ ∈ S ∧ P γ} ≃ {γ : PlanarContour // γ ∈ T} :=
    { toFun := fun γ => ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property.1, γ.property.2⟩⟩
      invFun := fun γ => ⟨γ.val, (Finset.mem_filter.mp γ.property).1,
        (Finset.mem_filter.mp γ.property).2⟩
      left_inv := by intro γ; apply Subtype.ext; rfl
      right_inv := by intro γ; apply Subtype.ext; rfl }
  letI : Fintype {γ : PlanarContour // γ ∈ T} := Finset.Subtype.fintype T
  letI : Fintype {γ : PlanarContour // γ ∈ S ∧ P γ} :=
    Fintype.ofEquiv {γ : PlanarContour // γ ∈ T} e.symm
  have hsize (γ : PlanarContour) : 1 ≤ (planarContourSize γ : ℝ) := by
    have hfinite := γ.boundary_finite
    haveI : Fintype ↥(planarFillingBoundary γ.filling) := hfinite.fintype
    have hpos : 0 < planarContourSize γ := by
      dsimp [planarContourSize]
      rw [Set.ncard_eq_toFinset_card _ hfinite]
      exact Finset.card_pos.mpr ⟨γ.boundary_nonempty.choose,
        hfinite.mem_toFinset.mpr γ.boundary_nonempty.choose_spec⟩
    exact_mod_cast (Nat.succ_le_iff.mpr hpos)
  have hpathWeighted (γ : PlanarContour) :
      planarContourPathActivity β γ ≤
        planarContourPathActivity β γ * (planarContourSize γ : ℝ) := by
    have he : 1 ≤ (planarContourSize γ : ℝ) := hsize γ
    have hw : 0 ≤ planarContourPathActivity β γ := by
      dsimp [planarContourPathActivity, planarContourActivity]
      positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left he hw
  have hweighted :
      (∑ γ ∈ S with P γ,
        planarContourPathActivity β γ * (planarContourSize γ : ℝ)) ≤
        (6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2) := by
    simpa [P, planarContourPathActivity, planarContourActivity] using
      planarFillingWeight_sum_le S v β hβ
  have hpathSum :
      (∑ γ ∈ S with P γ, planarContourPathActivity β γ) ≤
        (6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2) := by
    calc
      _ ≤ ∑ γ ∈ S with P γ,
          planarContourPathActivity β γ * (planarContourSize γ : ℝ) := by
        apply Finset.sum_le_sum
        intro γ hγ
        exact hpathWeighted γ
      _ ≤ _ := hweighted
  have hsubtypeSum :
      (∑ γ : {γ : PlanarContour // γ ∈ S ∧ P γ},
        planarContourPathActivity β γ.val) =
      ∑ γ ∈ S with P γ, planarContourPathActivity β γ := by
    calc
      _ = ∑ γ : {γ : PlanarContour // γ ∈ T},
            planarContourPathActivity β γ.val := by
          exact Fintype.sum_equiv e _ _ (by intro γ; rfl)
      _ = ∑ γ ∈ T, planarContourPathActivity β γ := by
        rw [Finset.sum_subtype (p := fun γ => γ ∈ T) T (by simp)]
      _ = _ := by simp [T, Finset.sum_filter]
  rw [tsum_fintype]
  calc
    _ ≤ ∑ γ : {γ : PlanarContour // γ ∈ S ∧ P γ},
        ENNReal.ofReal (planarContourPathActivity β γ.val) := by
          apply Finset.sum_le_sum
          intro γ hγ
          exact planarContourBoltzmann_le_pathActivity (by linarith) γ.val
    _ = ENNReal.ofReal
        (∑ γ : {γ : PlanarContour // γ ∈ S ∧ P γ},
          planarContourPathActivity β γ.val) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro γ hγ
          dsimp [planarContourPathActivity, planarContourActivity]
          positivity
    _ = ENNReal.ofReal
        (∑ γ ∈ S with P γ, planarContourPathActivity β γ) := by
          simpa only [hsubtypeSum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hpathSum

/-- The finite full-lattice gas has exponentially small probability of any contour filling a
finite set of cubes. -/
private theorem fullLatticeFixedMixing_filling_window_event_mass
    (S : Finset PlanarContour) (V : Finset Cube) (β : ℝ) (hβ : 1000 ≤ β)
    (π : ContourGas.Law (G := fullLatticeContourGas)
      (planarContourBoltzmannActivity β) (S : Set PlanarContour)) :
    ContourGas.contourFamilyEventMass π
      (fun F => ∃ v ∈ V, ∃ γ ∈ S,
        γ.filling v = true ∧ γ ∈ F.val.val) ≤
      (V.card : ENNReal) *
        ENNReal.ofReal ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2)) := by
  classical
  let P (v : Cube) : ContourGas.GasAllowedFamily
      (G := fullLatticeContourGas) (S : Set PlanarContour) → Prop :=
    fun F => ∃ γ ∈ S, γ.filling v = true ∧ γ ∈ F.val.val
  letI : MeasurableSpace (ContourGas.GasAllowedFamily
      (G := fullLatticeContourGas) (S : Set PlanarContour)) := ⊤
  let μ := (ContourGas.lawPMF π).toMeasure
  have hmass (v : Cube) :
      ContourGas.contourFamilyEventMass π (P v) ≤
        ENNReal.ofReal ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2)) := by
    calc
      _ ≤ ∑' γ : {γ : PlanarContour // γ ∈ S ∧ γ.filling v = true},
          (planarContourBoltzmannActivity β γ.val : ENNReal) := by
            change ContourGas.contourFamilyEventMass π
              (fun F => ∃ γ ∈ S, (γ.filling v = true) ∧ γ ∈ F.val.val) ≤ _
            exact ContourGas.contourFamilyEventMass_exists_property_le_sum
              π S (fun γ => γ.filling v = true)
      _ ≤ _ := fullLatticeFixedMixing_filling_activity_sum S v β hβ
  let E : Set (ContourGas.GasAllowedFamily
      (G := fullLatticeContourGas) (S : Set PlanarContour)) :=
    {F | ∃ v ∈ V, P v F}
  have hsub : E ⊆ ⋃ v : {v // v ∈ V}, {F | P v.1 F} := by
    intro F hF
    rcases hF with ⟨v, hv, hPv⟩
    exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hPv⟩
  have hunion : μ E ≤ ∑ v ∈ V, μ {F | P v F} := by
    calc
      μ E ≤ μ (⋃ v : {v // v ∈ V}, {F | P v.1 F}) := measure_mono hsub
      _ ≤ ∑' v : {v // v ∈ V}, μ {F | P v.1 F} := measure_iUnion_le _
      _ = ∑ v ∈ V, μ {F | P v F} := by
        letI : Fintype {v // v ∈ V} := Finset.Subtype.fintype V
        rw [tsum_fintype]
        simpa only [Finset.attach_eq_univ, μ] using
          (Finset.sum_attach V (fun v => μ {F | P v F}))
  have hmassEq (Q : GasAllowedFamily (G := fullLatticeContourGas)
      (S : Set PlanarContour) → Prop) :
      μ {F | Q F} = ContourGas.contourFamilyEventMass π Q := by
    simpa [μ] using contourGasFamilyEventMeasure_eq_top π Q
  have hEventEq :
      (fun F : ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
          (S : Set PlanarContour) =>
        ∃ v ∈ V, ∃ γ ∈ S, γ.filling v = true ∧ γ ∈ F.val.val) =
      (fun F => ∃ v ∈ V, P v F) := by
    funext F
    apply propext
    simp [P]
  rw [hEventEq]
  calc
    _ = μ E := (hmassEq _).symm
    _ ≤ ∑ v ∈ V, μ {F | P v F} := hunion
    _ = ∑ v ∈ V, ContourGas.contourFamilyEventMass π (P v) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hmassEq (P v)
    _ ≤ ∑ v ∈ V,
        ENNReal.ofReal ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2)) := by
          apply Finset.sum_le_sum
          intro v hv
          exact hmass v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- In the full-lattice kernel, the probability of changing any spin in a finite window is
bounded by the fixed-cube filling budget, passed from boxes to the unique local limit
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem fullLatticeContourKernel_referenceEvent_le :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
          (W : Finset Cube),
          (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ)
            reference W).real {s | s ≠ fun v : W => reference v.val} ≤
            (W.card : ℝ) * C * Real.exp (-c * β) := by
  let β₀ := max fullLatticeContourKernelThreshold (1000 : ℝ)
  let C : ℝ := 6 * 11 ^ 3
  let c : ℝ := 1 / 2
  have hβ₀ : fullLatticeContourKernelThreshold ≤ β₀ := le_max_left _ _
  have hβ₀pos : 0 < β₀ := by
    exact lt_of_lt_of_le (fullLatticeContourKernelThreshold_pos) (le_max_left _ _)
  have hC : 0 < C := by norm_num [C]
  have hc : 0 < c := by norm_num [c]
  refine ⟨β₀, hβ₀, C, c, hβ₀pos, hC, hc, ?_⟩
  intro β hβ reference W
  classical
  have hβfill : 1000 ≤ β := le_trans (le_max_right _ _) hβ
  have hβkernel : fullLatticeContourKernelThreshold ≤ β := le_trans hβ₀ hβ
  let μheight (m : ℕ) :=
    (fullLatticeContourBoxWindowPMF β m reference W).toMeasure
  let ν := fullLatticeContourKernelWindowMeasure β hβkernel reference W
  let refW : W → Bool := fun v => reference v.val
  let Eref : Set (W → Bool) := {s | s ≠ refW}
  let S (m : ℕ) := fullLatticeCompatibleContourBox m reference
  let π (m : ℕ) := fullLatticeCompatibleContourBoxGasLaw β m reference
  let obs (m : ℕ) : Finset PlanarContour → W → Bool :=
    planarContourWindowSpins reference W
  letI : Fintype (W → Bool) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hνprob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure ν := hνprob
  have hμprob (m : ℕ) : IsProbabilityMeasure (μheight m) := by
    dsimp [μheight]
    infer_instance
  letI : ∀ m, IsProbabilityMeasure (μheight m) := hμprob
  have hTV := fullLatticeContourKernelWindow_converges β hβkernel reference W
  have hheight (m : ℕ) :
      (μheight m).real Eref ≤
        (W.card : ℝ) * C * Real.exp (-c * β) := by
    letI : Finite (ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
        (S m : Set PlanarContour)) := fullLatticeFixedMixingGasFamilyFinite (S m)
    letI : Countable (ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
        (S m : Set PlanarContour)) := by infer_instance
    letI : MeasurableSpace (ContourGas.GasAllowedFamily
        (G := fullLatticeContourGas) (S m : Set PlanarContour)) := ⊤
    let μgas' := (ContourGas.lawPMF (π m)).toMeasure
    let obs' := obs m
    let obsF : ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
        (S m : Set PlanarContour) → W → Bool := fun F => obs' F.val.val
    let Ebad : ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
        (S m : Set PlanarContour) → Prop := fun F =>
      ∃ v ∈ W, ∃ γ ∈ S m, γ.filling v = true ∧ γ ∈ F.val.val
    have hmeas : Measurable (fun F : ContourGas.GasAllowedFamily
        (G := fullLatticeContourGas) (S m : Set PlanarContour) =>
        obs' F.val.val) := measurable_of_countable _
    have hmap : μgas'.map obsF = μheight m := by
      calc
        μgas'.map obsF =
            (finiteGasObservablePMF (π m) obs').toMeasure := by
          simpa [μgas', finiteGasObservablePMF] using
            (@PMF.toMeasure_map _ _ obsF (⊤ : MeasurableSpace
              (ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
                (S m : Set PlanarContour)))
              (MeasurableSpace.pi : MeasurableSpace (W → Bool))
              (ContourGas.lawPMF (π m)) hmeas)
        _ = μheight m := by
          dsimp [μheight]
          rw [fullLatticeContourBoxWindowPMF_eq_finiteGasObservablePMF]
    have hpre : obsF ⁻¹' Eref ⊆ {F | Ebad F} := by
      intro F hF
      by_contra hnot
      apply hF
      funext v
      have hfilter : F.val.val.filter
          (fun γ => γ.filling v.val = true) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro γ hγ
        have hγF := (Finset.mem_filter.mp hγ).1
        have hfill := (Finset.mem_filter.mp hγ).2
        have hγS : γ ∈ S m := by
          have hγL := F.property hγF
          exact Finset.mem_coe.mp hγL
        exact hnot ⟨v.val, v.property, γ, hγS, hfill, hγF⟩
      change Bool.xor (reference v.val)
        (decide ((F.val.val.filter
          (fun γ => γ.filling v.val = true)).card % 2 = 1)) = reference v.val
      rw [hfilter]
      simp [Bool.xor]
    have hmass : ContourGas.contourFamilyEventMass (π m) Ebad ≤
        (W.card : ENNReal) * ENNReal.ofReal
          ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2)) := by
      have h := fullLatticeFixedMixing_filling_window_event_mass
        (S m) W β hβfill (π m)
      change ContourGas.contourFamilyEventMass (π m)
        (fun F => ∃ v ∈ W, ∃ γ ∈ S m,
          γ.filling v = true ∧ γ ∈ F.val.val) ≤ _ at h
      exact h
    have hbadMeasure : μgas' {F | Ebad F} ≤
        (W.card : ENNReal) * ENNReal.ofReal
          ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2)) := by
      calc
        _ = ContourGas.contourFamilyEventMass (π m) Ebad := by
          change (ContourGas.lawPMF (π m)).toMeasure {F | Ebad F} = _
          exact contourGasFamilyEventMeasure_eq_top (π m) Ebad
        _ ≤ _ := hmass
    have hpreMeasure : μgas' (obsF ⁻¹' Eref) ≤
        (W.card : ENNReal) * ENNReal.ofReal
          ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2)) :=
      (measure_mono hpre).trans hbadMeasure
    have hmapEvent : (μheight m) Eref = μgas' (obsF ⁻¹' Eref) := by
      rw [← hmap, Measure.map_apply hmeas (by
        exact (Set.toFinite Eref).measurableSet)]
    have hreal : ((μheight m) Eref).toReal ≤
        ((W.card : ENNReal) * ENNReal.ofReal
          ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2))).toReal := by
      rw [hmapEvent]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hpreMeasure
    have hnonneg : 0 ≤ (6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2) := by positivity
    change ((μheight m) Eref).toReal ≤ (W.card : ℝ) * C * Real.exp (-c * β)
    calc
      _ ≤ ((W.card : ENNReal) * ENNReal.ofReal
          ((6 * 11 ^ 3 : ℝ) * Real.exp (-β / 2))).toReal := hreal
      _ = (W.card : ℝ) * C * Real.exp (-c * β) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg,
          ENNReal.toReal_natCast]
        simp [C, c]
        ring
  have hTV' : Tendsto (fun m => jointLimitTV (μheight m) ν) atTop (𝓝 0) := by
    simpa [μheight, ν, fullLatticeContourBoxWindowMeasure_eq_jointProjection] using hTV
  have hlimit := jointLimitTV_limit_event_le μheight ν hTV' Eref
    ((W.card : ℝ) * C * Real.exp (-c * β)) hheight
  simpa [ν, Eref] using hlimit

/- Statement — `fullLatticeContourKernel_referenceEvent_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem fullLatticeContourKernel_referenceEvent_le :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
          (W : Finset Cube),
          (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ)
            reference W).real {s | s ≠ fun v : W => reference v.val} ≤
            (W.card : ℝ) * C * Real.exp (-c * β)
```

- `β₀` includes the full-lattice local-limit threshold and the filling-budget threshold 1000.
- The event is disagreement with the reference spins on the complete finite window `W`.
- The estimate is the fixed-cube filling budget summed over `W`, first for box gases and then
  transferred to the full-lattice local limit by window total-variation convergence. -/

/-- Bounded full-lattice window covariances are exponentially small in inverse temperature by
comparison with the fixed reference spins (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem fullLatticeContourKernel_boundedCovariance :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
          (A B : Finset Cube) (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference W)
            (fun s : W → Bool => f (fun a : A =>
              s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool => g (fun b : B =>
              s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-c * β) := by
  obtain ⟨β₀, hβ₀, C₀, c₀, hβ₀pos, hC₀, hc₀, hevent⟩ :=
    fullLatticeContourKernel_referenceEvent_le
  refine ⟨β₀, hβ₀, 6 * C₀, c₀, hβ₀pos, by positivity, hc₀, ?_⟩
  intro β hβ reference A B f g Bf Bg hBf hBg hf hg
  classical
  let W := A ∪ B
  let ν := fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference W
  let refW : W → Bool := fun v => reference v.val
  let Eref : Set (W → Bool) := {s | s ≠ refW}
  let fW : (W → Bool) → ℝ := fun s =>
    f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩)
  let gW : (W → Bool) → ℝ := fun s =>
    g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩)
  letI : Fintype (W → Bool) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hνprob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure ν := hνprob
  have hdisagreement : ν.real Eref ≤
      (W.card : ℝ) * C₀ * Real.exp (-c₀ * β) := by
    simpa [ν, Eref, W, refW] using hevent β hβ reference W
  let refMap : (W → Bool) → W → Bool := fun _ => refW
  have hTV : jointLimitTV ν (ν.map refMap) ≤ 2 * ν.real Eref := by
    have h := jointLimitTV_map_agree_except ν id refMap measurable_id measurable_const
      (by
        change MeasurableSet ({refW}ᶜ)
        exact MeasurableSet.compl (measurableSet_singleton refW))
    simpa [refMap, Measure.map_id] using h
  have hconst : ν.map refMap = Measure.dirac refW := by
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply measurable_const hE]
    by_cases h : refW ∈ E <;> simp [h]
  have hzero : jointLimitCovariance (ν.map refMap) fW gW = 0 := by
    rw [hconst]
    simp [jointLimitCovariance, fW, gW]
  have hboundF : ∀ s, |fW s| ≤ Bf := by
    intro s
    exact hf _
  have hboundG : ∀ s, |gW s| ≤ Bg := by
    intro s
    exact hg _
  have hcov := jointLimit_covariance_sub_le_tv ν (ν.map refMap) fW gW
    Bf Bg hBf hBg hboundF hboundG
  have hcoeff : 0 ≤ 6 * Bf * Bg * C₀ := by positivity
  have hcardNat : W.card ≤ A.card + B.card := by
    simpa [W] using Finset.card_union_le A B
  have hcard : (W.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hcardNat
  have hexp : 0 ≤ Real.exp (-c₀ * β) := (Real.exp_pos _).le
  have hcore : (W.card : ℝ) * C₀ * Real.exp (-c₀ * β) ≤
      ((A.card : ℝ) + (B.card : ℝ)) * C₀ * Real.exp (-c₀ * β) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard hC₀.le) hexp
  calc
    |jointLimitCovariance ν fW gW| =
        |jointLimitCovariance ν fW gW - jointLimitCovariance (ν.map refMap) fW gW| := by
          rw [hzero]
          simp
    _ ≤ 3 * Bf * Bg * jointLimitTV ν (ν.map refMap) := hcov
    _ ≤ 3 * Bf * Bg * (2 * ν.real Eref) :=
      mul_le_mul_of_nonneg_left hTV (by positivity)
    _ = 6 * Bf * Bg * ν.real Eref := by ring
    _ ≤ 6 * Bf * Bg * ((W.card : ℝ) * C₀ * Real.exp (-c₀ * β)) :=
      mul_le_mul_of_nonneg_left hdisagreement (by positivity)
    _ ≤ (6 * C₀) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-c₀ * β) := by
      calc
        6 * Bf * Bg * ((W.card : ℝ) * C₀ * Real.exp (-c₀ * β)) ≤
            6 * Bf * Bg * (((A.card : ℝ) + (B.card : ℝ)) * C₀ *
              Real.exp (-c₀ * β)) := mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = (6 * C₀) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c₀ * β) := by simp only [Nat.cast_add]; ring

/- Statement — `fullLatticeContourKernel_boundedCovariance`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem fullLatticeContourKernel_boundedCovariance :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
          (A B : Finset Cube) (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference W)
            (fun s : W → Bool => f (fun a : A =>
              s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool => g (fun b : B =>
              s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-c * β)
```

- The bound is uniform in the reference configuration and the finite windows.
- The comparison measure is the deterministic restriction of the reference spins; the event
  estimate is supplied by `fullLatticeContourKernel_referenceEvent_le`. -/

/-- The separated local full-lattice gas has zero covariance between its two spin windows. -/
theorem fullLatticeReferenceLocalUnion_covariance_eq_zero
    (β : ℝ) (reference : Cube → Bool) (A B : Finset Cube) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ planarDistanceWithin a b (2 * r + 4))
    (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ) :
    let W := A ∪ B
    let UA := fullLatticeReferenceLocalContours reference A r
    let UB := fullLatticeReferenceLocalContours reference B r
    let T := UA ∪ UB
    let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
    let π := ContourGas.finiteLaw (G := fullLatticeContourGas) z T
    let obs := planarContourWindowSpins reference W
    let μ := (finiteGasObservablePMF π obs).toMeasure
    jointLimitCovariance μ
      (fun s : W → Bool => f (fun a : A => s ⟨a.val,
        Finset.mem_union_left B a.property⟩))
      (fun s : W → Bool => g (fun b : B => s ⟨b.val,
        Finset.mem_union_right A b.property⟩)) = 0 := by
  classical
  dsimp
  let W := A ∪ B
  let UA := fullLatticeReferenceLocalContours reference A r
  let UB := fullLatticeReferenceLocalContours reference B r
  let T := UA ∪ UB
  let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
  let πT := ContourGas.finiteLaw (G := fullLatticeContourGas) z T
  let πA := ContourGas.finiteLaw (G := fullLatticeContourGas) z UA
  let πB := ContourGas.finiteLaw (G := fullLatticeContourGas) z UB
  let obs : Finset PlanarContour → W → Bool := planarContourWindowSpins reference W
  let fW : (W → Bool) → ℝ := fun s => f (fun a : A =>
    s ⟨a.val, Finset.mem_union_left B a.property⟩)
  let gW : (W → Bool) → ℝ := fun s => g (fun b : B =>
    s ⟨b.val, Finset.mem_union_right A b.property⟩)
  let μ := (finiteGasObservablePMF πT obs).toMeasure
  letI : Finite (ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
      (T : Set PlanarContour)) := fullLatticeFixedMixingGasFamilyFinite T
  letI : Fintype (ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
      (T : Set PlanarContour)) := Fintype.ofFinite _
  letI : MeasurableSpace (ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
      (T : Set PlanarContour)) := ⊤
  letI : MeasurableSingletonClass (ContourGas.GasAllowedFamily
      (G := fullLatticeContourGas) (T : Set PlanarContour)) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hobs : Measurable (fun X : ContourGas.GasAllowedFamily
      (G := fullLatticeContourGas) (T : Set PlanarContour) => obs X.val.val) :=
    measurable_of_countable _
  have hfW : Measurable fW := measurable_of_countable _
  have hgW : Measurable gW := measurable_of_countable _
  have hfgW : Measurable (fun s => fW s * gW s) := measurable_of_countable _
  have hprojA (X : Finset PlanarContour) :
      (fun a : A => obs X ⟨a.val, Finset.mem_union_left B a.property⟩) =
        planarContourWindowSpins reference A X := by
    funext a
    rfl
  have hprojB (X : Finset PlanarContour) :
      (fun b : B => obs X ⟨b.val, Finset.mem_union_right A b.property⟩) =
        planarContourWindowSpins reference B X := by
    funext b
    rfl
  have hIf : (∫ s, fW s ∂μ) =
      ContourGas.expectation πA (fun X => f (planarContourWindowSpins reference A X)) := by
    have hint := @finiteGasObservable_finiteLaw_integral_eq_expectation
      fullLatticeContourGas z T πT (W → Bool) MeasurableSpace.pi inferInstance
      (inferInstance : MeasurableSpace
        (ContourGas.GasAllowedFamily (G := fullLatticeContourGas) (T : Set PlanarContour)))
      (inferInstance : MeasurableSingletonClass
        (ContourGas.GasAllowedFamily (G := fullLatticeContourGas) (T : Set PlanarContour)))
      obs fW hobs hfW
    calc
      _ = ContourGas.expectation πT (fun X => fW (obs X)) := hint
      _ = ContourGas.expectation πA
          (fun X => f (planarContourWindowSpins reference A X)) := by
        have hfac := fullLatticeReferenceLocalGas_expectation_mul
          β reference A B r hsep f (fun _ => (1 : ℝ))
        have hone := fullLatticeFixedMixing_expectation_one πB
        have h : ContourGas.expectation πT
            (fun X => f (planarContourWindowSpins reference A X) * 1) =
            ContourGas.expectation πA
              (fun X => f (planarContourWindowSpins reference A X)) *
              ContourGas.expectation πB (fun _ => (1 : ℝ)) := by
          convert hfac using 1 <;> rfl
        have h' : ContourGas.expectation πT
            (fun X => f (planarContourWindowSpins reference A X)) =
            ContourGas.expectation πA
              (fun X => f (planarContourWindowSpins reference A X)) := by
          calc
            _ = ContourGas.expectation πT
                (fun X => f (planarContourWindowSpins reference A X) * 1) := by
                  simp
            _ = ContourGas.expectation πA
                (fun X => f (planarContourWindowSpins reference A X)) *
                  ContourGas.expectation πB (fun _ => (1 : ℝ)) := h
            _ = _ := by rw [hone, mul_one]
        calc
          _ = ContourGas.expectation πT
              (fun X => f (planarContourWindowSpins reference A X)) := by
                apply congrArg (ContourGas.expectation πT)
                funext X
                dsimp [fW, obs]
                rw [hprojA X]
          _ = _ := h'
  have hIg : (∫ s, gW s ∂μ) =
      ContourGas.expectation πB (fun X => g (planarContourWindowSpins reference B X)) := by
    have hint := @finiteGasObservable_finiteLaw_integral_eq_expectation
      fullLatticeContourGas z T πT (W → Bool) MeasurableSpace.pi inferInstance
      (inferInstance : MeasurableSpace
        (ContourGas.GasAllowedFamily (G := fullLatticeContourGas) (T : Set PlanarContour)))
      (inferInstance : MeasurableSingletonClass
        (ContourGas.GasAllowedFamily (G := fullLatticeContourGas) (T : Set PlanarContour)))
      obs gW hobs hgW
    calc
      _ = ContourGas.expectation πT (fun X => gW (obs X)) := hint
      _ = ContourGas.expectation πB
          (fun X => g (planarContourWindowSpins reference B X)) := by
        have hfac := fullLatticeReferenceLocalGas_expectation_mul
          β reference A B r hsep (fun _ => (1 : ℝ)) g
        have hone := fullLatticeFixedMixing_expectation_one πA
        have hfac' : ContourGas.expectation πT
            (fun X => 1 * g (planarContourWindowSpins reference B X)) =
            ContourGas.expectation πA (fun _ => (1 : ℝ)) *
              ContourGas.expectation πB
                (fun X => g (planarContourWindowSpins reference B X)) := by
          convert hfac using 1 <;> rfl
        have h' : ContourGas.expectation πT
            (fun X => g (planarContourWindowSpins reference B X)) =
            ContourGas.expectation πB
              (fun X => g (planarContourWindowSpins reference B X)) := by
          calc
            _ = ContourGas.expectation πT
                (fun X => 1 * g (planarContourWindowSpins reference B X)) := by simp
            _ = ContourGas.expectation πA (fun _ => (1 : ℝ)) *
                ContourGas.expectation πB
                  (fun X => g (planarContourWindowSpins reference B X)) := hfac'
            _ = _ := by rw [hone, one_mul]
        calc
          _ = ContourGas.expectation πT
              (fun X => g (planarContourWindowSpins reference B X)) := by
                apply congrArg (ContourGas.expectation πT)
                funext X
                dsimp [gW, obs]
                rw [hprojB X]
          _ = _ := h'
  have hIfg : (∫ s, fW s * gW s ∂μ) =
      ContourGas.expectation πA
        (fun X => f (planarContourWindowSpins reference A X)) *
      ContourGas.expectation πB
        (fun X => g (planarContourWindowSpins reference B X)) := by
    have hint := @finiteGasObservable_finiteLaw_integral_eq_expectation
      fullLatticeContourGas z T πT (W → Bool) MeasurableSpace.pi inferInstance
      (inferInstance : MeasurableSpace
        (ContourGas.GasAllowedFamily (G := fullLatticeContourGas) (T : Set PlanarContour)))
      (inferInstance : MeasurableSingletonClass
        (ContourGas.GasAllowedFamily (G := fullLatticeContourGas) (T : Set PlanarContour)))
      obs (fun s => fW s * gW s) hobs hfgW
    calc
      _ = ContourGas.expectation πT
          (fun X => fW (obs X) * gW (obs X)) := hint
      _ = _ := by
        have hfac := fullLatticeReferenceLocalGas_expectation_mul
          β reference A B r hsep f g
        have hfac' : ContourGas.expectation πT
            (fun X => f (planarContourWindowSpins reference A X) *
              g (planarContourWindowSpins reference B X)) =
            ContourGas.expectation πA
              (fun X => f (planarContourWindowSpins reference A X)) *
            ContourGas.expectation πB
              (fun X => g (planarContourWindowSpins reference B X)) := by
          convert hfac using 1 <;> rfl
        have hobsprod :
            (fun X : Finset PlanarContour =>
              fW (obs X) * gW (obs X)) =
            (fun X => f (planarContourWindowSpins reference A X) *
              g (planarContourWindowSpins reference B X)) := by
          funext X
          dsimp [fW, gW, obs]
          rw [hprojA X, hprojB X]
        rw [show ContourGas.expectation πT
            (fun X => fW (obs X) * gW (obs X)) =
            ContourGas.expectation πT
              (fun X => f (planarContourWindowSpins reference A X) *
                g (planarContourWindowSpins reference B X)) by
              exact congrArg (ContourGas.expectation πT) hobsprod]
        exact hfac'
  have hμprob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  unfold jointLimitCovariance
  rw [hIfg, hIf, hIg]
  ring

/-- Full-lattice fixed-reference covariance decays for separated finite windows. The constant
is uniform in the fixed reference (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem fullLatticeContourKernel_mixing_separated :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (β : ℝ) (hβ : β₀ ≤ β)
          (reference : Cube → Bool) (A B : Finset Cube) (r : ℕ)
          (hsep : ∀ a ∈ A, ∀ b ∈ B,
            ¬ planarDistanceWithin a b (2 * r + 4))
          (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            (fullLatticeContourKernelWindowMeasure β
              (le_trans hβ₀ hβ) reference W)
            (fun s : W → Bool => f (fun a : A =>
              s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool => g (fun b : B =>
              s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
              Real.exp (-c * β * r) := by
  obtain ⟨βs, Cs, cs, hβs, hCs, hcs, hswitch⟩ :=
    planarContourWindowTV_le_unionLocalGas
  let β₀ := max βs fullLatticeContourKernelThreshold
  let C := 6 * Cs
  have hβ₀ : fullLatticeContourKernelThreshold ≤ β₀ := le_max_right _ _
  have hβ₀pos : 0 < β₀ :=
    lt_of_lt_of_le hβs (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨β₀, hβ₀, C, cs, hβ₀pos, hC, hcs, ?_⟩
  intro β hβ reference A B r hsep f g Bf Bg hBf hBg hf hg
  have hβs' : βs ≤ β := le_trans (le_max_left _ _) hβ
  have hβkernel : fullLatticeContourKernelThreshold ≤ β := le_trans hβ₀ hβ
  let W := A ∪ B
  let fW : (W → Bool) → ℝ := fun s => f (fun a : A =>
    s ⟨a.val, Finset.mem_union_left B a.property⟩)
  let gW : (W → Bool) → ℝ := fun s => g (fun b : B =>
    s ⟨b.val, Finset.mem_union_right A b.property⟩)
  let ν := fullLatticeContourKernelWindowMeasure β hβkernel reference W
  let μbox (m : ℕ) := (fullLatticeContourBoxWindowPMF β m reference W).toMeasure
  let K := C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
    Real.exp (-cs * β * (r : ℝ))
  let m₀ := max
    (Classical.choose (fullLatticeCubeBox_eventually_contains A) + r)
    (Classical.choose (fullLatticeCubeBox_eventually_contains B) + r)
  letI : Fintype (W → Bool) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hμbox (m : ℕ) : IsProbabilityMeasure (μbox m) := by
    dsimp [μbox]
    infer_instance
  have hνprob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : ∀ m, IsProbabilityMeasure (μbox m) := hμbox
  letI : IsProbabilityMeasure ν := hνprob
  have hcutoff (m : ℕ) (hm : m₀ ≤ m) :
      |jointLimitCovariance (μbox m) fW gW| ≤ K := by
    let S := fullLatticeCompatibleContourBox m reference
    let UA := fullLatticeReferenceLocalContours reference A r
    let UB := fullLatticeReferenceLocalContours reference B r
    let R := UA ∪ UB
    let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
    let πS := ContourGas.finiteLaw (G := fullLatticeContourGas) z S
    let πT := ContourGas.finiteLaw (G := fullLatticeContourGas) z R
    let obs := planarContourWindowSpins reference W
    let μlocal := (finiteGasObservablePMF πT obs).toMeasure
    letI : IsProbabilityMeasure μlocal := by dsimp [μlocal]; infer_instance
    have hmA : Classical.choose (fullLatticeCubeBox_eventually_contains A) + r ≤ m :=
      le_trans (le_max_left _ _) hm
    have hmB : Classical.choose (fullLatticeCubeBox_eventually_contains B) + r ≤ m :=
      le_trans (le_max_right _ _) hm
    have hfilterA := fullLatticeCompatibleContourBox_filterAllowedNear_eq
      reference A r m hmA
    have hfilterB := fullLatticeCompatibleContourBox_filterAllowedNear_eq
      reference B r m hmB
    have hA : UA ⊆ S := by
      intro γ hγ
      have hmem : γ ∈ S.filter (planarContourAllowedNear A r) := by
        rw [hfilterA]
        exact hγ
      exact (Finset.mem_filter.mp hmem).1
    have hB : UB ⊆ S := by
      intro γ hγ
      have hmem : γ ∈ S.filter (planarContourAllowedNear B r) := by
        rw [hfilterB]
        exact hγ
      exact (Finset.mem_filter.mp hmem).1
    have hScompat : ∀ γ ∈ S,
        fullLatticeContourCompatibleWithReference reference γ := by
      intro γ hγ
      exact (Finset.mem_filter.mp hγ).2
    have hlocalZero : jointLimitCovariance μlocal fW gW = 0 := by
      simpa [W, UA, UB, R, z, πT, obs, μlocal, fW, gW] using
        fullLatticeReferenceLocalUnion_covariance_eq_zero
          β reference A B r hsep f g
    have hswitchM := hswitch β hβs' S A B r reference hScompat hA hB
    have hboxPMF : fullLatticeContourBoxWindowPMF β m reference W =
        finiteGasObservablePMF πS obs := by
      have h := fullLatticeContourBoxWindowPMF_eq_finiteGasObservablePMF
        β m reference W
      change fullLatticeContourBoxWindowPMF β m reference W =
        finiteGasObservablePMF
          (ContourGas.finiteLaw (G := fullLatticeContourGas)
            (planarContourBoltzmannActivity β)
            (fullLatticeCompatibleContourBox m reference))
          (planarContourWindowSpins reference W) at h
      simpa [S, πS, z, obs, planarContourBoltzmannActivity,
        fullLatticeContourBoltzmannActivity] using h
    have hEvent (E : Set (W → Bool)) :
        |(μbox m).real E - μlocal.real E| ≤ planarContourWindowTV πS πT reference W := by
      rw [show μbox m =
        (fullLatticeContourBoxWindowPMF β m reference W).toMeasure by rfl,
        hboxPMF]
      change |(finiteGasObservablePMF πS obs).toMeasure.real E -
        (finiteGasObservablePMF πT obs).toMeasure.real E| ≤ _
      exact planarFiniteGasWindow_eventDifference_le πS πT reference W E
    have htvCore := jointLimitTV_le_two_eventSup (μbox m) μlocal
      (planarContourWindowTV πS πT reference W) hEvent
    have htv : jointLimitTV (μbox m) μlocal ≤
        2 * (Cs * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-cs * β * r)) := by
      have hswitchBound : planarContourWindowTV πS πT reference W ≤
          Cs * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-cs * β * r) := by
        simpa [S, UA, UB, R, z, πS, πT, W] using hswitchM
      calc
        _ ≤ 2 * planarContourWindowTV πS πT reference W := htvCore
        _ ≤ _ := mul_le_mul_of_nonneg_left hswitchBound (by norm_num)
    have hdiff := jointLimit_covariance_sub_le_tv
      (μbox m) μlocal fW gW Bf Bg hBf hBg
      (by intro s; exact hf (fun a : A => s ⟨a.val,
        Finset.mem_union_left B a.property⟩))
      (by intro s; exact hg (fun b : B => s ⟨b.val,
        Finset.mem_union_right A b.property⟩))
    have hcoeff : 0 ≤ 3 * Bf * Bg := by positivity
    have hlocalZero' : jointLimitCovariance μlocal fW gW = 0 := hlocalZero
    calc
      |jointLimitCovariance (μbox m) fW gW| =
          |jointLimitCovariance (μbox m) fW gW -
            jointLimitCovariance μlocal fW gW| := by rw [hlocalZero']; simp
      _ ≤ 3 * Bf * Bg * jointLimitTV (μbox m) μlocal := hdiff
      _ ≤ 3 * Bf * Bg *
          (2 * (Cs * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-cs * β * r))) :=
        mul_le_mul_of_nonneg_left htv hcoeff
      _ = K := by simp [K, C]; ring
  have hbound : ∀ᶠ m : ℕ in atTop,
      |jointLimitCovariance (μbox m) fW gW| ≤ K := by
    filter_upwards [eventually_atTop.2 ⟨m₀, fun m hm => hm⟩] with m hm
    exact hcutoff m hm
  have hTV : Tendsto (fun m => jointLimitTV (μbox m) ν) atTop (𝓝 0) := by
    simpa [μbox, ν, fullLatticeContourBoxWindowMeasure_eq_jointProjection] using
      fullLatticeContourKernelWindow_converges β hβkernel reference W
  have hlimit := jointLimit_covariance_bound_of_tendsto_tv
    μbox ν hTV fW gW Bf Bg K hBf hBg
    (by intro s; exact hf (fun a : A => s ⟨a.val,
      Finset.mem_union_left B a.property⟩))
    (by intro s; exact hg (fun b : B => s ⟨b.val,
      Finset.mem_union_right A b.property⟩))
    hbound
  simpa [ν, W, fW, gW, K, C] using hlimit

/- Statement — `fullLatticeContourKernel_mixing_separated`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; separated-window part of the mixing bound).

The common constants precede `β`, the reference, both windows, radius, and observables. The
separation premise excludes the enlarged-neighborhood interaction range; the conclusion is the
fixed-reference kernel covariance estimate with the source's linear window-size cost. -/

/-- The full-lattice fixed-reference kernel satisfies the covariance estimate at every
separation (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem fullLatticeContourKernel_mixing_all_separations :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
          (A B : Finset Cube) (d : ℕ)
          (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ planarDistanceWithin a b d)
          (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference W)
            (fun s : W → Bool => f (fun a : A =>
              s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool => g (fun b : B =>
              s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-c * β * d) := by
  obtain ⟨βS, hβSL, CS, cS, hβSpos, hCS, hcS, hseparated⟩ :=
    fullLatticeContourKernel_mixing_separated
  obtain ⟨βB, hβBL, CB, cB, hβBpos, hCB, hcB, hbounded⟩ :=
    fullLatticeContourKernel_boundedCovariance
  let β₀ := max βS βB
  have hβ₀ : fullLatticeContourKernelThreshold ≤ β₀ :=
    le_trans hβSL (le_max_left _ _)
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le hβSpos (le_max_left _ _)
  let C := CS + CB
  let c := min (cS / 8) (cB / 7)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) (by positivity)
  refine ⟨β₀, hβ₀, C, c, hβ₀pos, hC, hc, ?_⟩
  intro β hβ reference A B d hsep f g Bf Bg hBf hBg hf hg
  have hβS : βS ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  have hβkernel : fullLatticeContourKernelThreshold ≤ β := le_trans hβ₀ hβ
  have hβnonneg : 0 ≤ β := le_trans hβ₀pos.le hβ
  let W := A ∪ B
  by_cases hd : 8 ≤ d
  · let r := d / 4
    have hrad : 2 * r + 4 ≤ d := by dsimp [r]; omega
    have hsep' : ∀ a ∈ A, ∀ b ∈ B,
        ¬ planarDistanceWithin a b (2 * r + 4) := by
      intro a ha b hb hnear
      exact hsep a ha b hb (planarDistanceWithin_mono hnear hrad)
    have hlarge := hseparated β hβS reference A B r hsep' f g Bf Bg
      hBf hBg hf hg
    have hrNat : d ≤ 8 * r := by dsimp [r]; omega
    have hrReal : (d : ℝ) / 8 ≤ (r : ℝ) := by
      have hrCast : (d : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast hrNat
      linarith
    have hcSbound : c ≤ cS / 8 := min_le_left _ _
    have hscale : c * β * (d : ℝ) ≤ cS * β * (r : ℝ) := by
      calc
        c * β * (d : ℝ) ≤ (cS / 8) * β * (d : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcSbound hβnonneg) (Nat.cast_nonneg _)
        _ = cS * β * ((d : ℝ) / 8) := by ring
        _ ≤ cS * β * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hrReal (mul_nonneg hcS.le hβnonneg)
    have hexp : Real.exp (-cS * β * (r : ℝ)) ≤
        Real.exp (-c * β * (d : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hobs : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by positivity
    have hconst : CS * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-cS * β * (r : ℝ)) ≤
        C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-c * β * (d : ℝ)) := by
      calc
        _ ≤ CS * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          nlinarith [hCS, hobs]
    simpa [W, r, C, c] using le_trans hlarge hconst
  · have hdsmall : d ≤ 7 := by omega
    have hsmall := hbounded β hβB reference A B f g Bf Bg hBf hBg hf hg
    have hcBbound : c ≤ cB / 7 := min_le_right _ _
    have hcd : c * (d : ℝ) ≤ cB := by
      have hdR : (d : ℝ) / 7 ≤ 1 := by
        have hdCast : (d : ℝ) ≤ 7 := by exact_mod_cast hdsmall
        linarith
      calc
        c * (d : ℝ) ≤ (cB / 7) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hcBbound (Nat.cast_nonneg _)
        _ = cB * ((d : ℝ) / 7) := by ring
        _ ≤ cB := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hdR hcB.le
    have hexp : Real.exp (-cB * β) ≤ Real.exp (-c * β * (d : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hscale : c * β * (d : ℝ) ≤ cB * β := by
          calc
            c * β * (d : ℝ) = (c * (d : ℝ)) * β := by ring
            _ ≤ cB * β := mul_le_mul_of_nonneg_right hcd hβnonneg
        linarith)
    have hconst : CB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-cB * β) ≤
        C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-c * β * (d : ℝ)) := by
      calc
        _ ≤ CB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          have hcoeff : CB ≤ CS + CB := by linarith
          have hfactor : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by positivity
          calc
            CB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) =
                CB * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) := by ring
            _ ≤ (CS + CB) * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff hfactor
            _ = (CS + CB) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by ring
    simpa [W, C, c] using le_trans hsmall hconst

/- Statement — `fullLatticeContourKernel_mixing_all_separations`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

The theorem combines the separated switching estimate and the reference-spin comparison into
one distance-decay bound. The constants are independent of the full-lattice reference and both
finite windows; `d` is the ambient cube distance threshold. -/

end TiltedIsing.Impl.Ising
end

