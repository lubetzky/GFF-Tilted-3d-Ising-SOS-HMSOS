-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelMixingBoundedSeparation
public import TiltedIsing.Impl.Ising.ContourKernelMixingTransport

import Mathlib.Tactic

/-! # Fixed-reference mixing at a finite height cutoff

The path switching estimate is uniform in the physical height cutoff. We export its
fixed-reference covariance consequence here so it can be used by the common-root joint action
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem finiteHeightGasAllowedFamily_finite
    {G : ContourGasCarrier} (S : Finset G.Carrier) :
    Finite (GasAllowedFamily (G := G) (S : Set G.Carrier)) := by
  let enc : GasAllowedFamily (G := G) (S : Set G.Carrier) → S.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have henc : Function.Injective enc := by
    intro F F' h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun T : S.powerset => T.val) h
  exact Finite.of_injective enc henc

/-- The finite-height spin window disagrees with its deterministic reference only if a present
contour fills at least one cube in the window. -/
theorem matchingSectorFiniteHeightReferenceWindow_referenceEvent_le :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
          ((matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference W).toMeasure).real
              {s | s ≠ fun v : W => reference v.val} ≤
            (W.card : ℝ) * C * Real.exp (-c * β) := by
  obtain ⟨C, c, hC, hc, hfill⟩ := matchingSectorFiniteGasFillingWindowEvent_le
  refine ⟨1000000, C, c, by norm_num, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM H reference W
  classical
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : G.Carrier → NNReal := contourBoltzmannActivity β
  let S : Finset G.Carrier :=
    matchingSectorFiniteHeightReferenceCutoff M hM H reference
  let π := ContourGas.finiteLaw (G := G) z S
  let Fam := GasAllowedFamily (G := G) (S : Set G.Carrier)
  letI : MeasurableSpace Fam := ⊤
  letI : MeasurableSingletonClass Fam := ⟨fun _ => by simp⟩
  letI : Finite Fam := by
    let enc : Fam → S.powerset := fun F =>
      ⟨F.val.val, Finset.mem_powerset.mpr (by
        intro γ hγ
        have hmem := F.property hγ
        exact hmem)⟩
    have henc : Function.Injective enc := by
      intro F F' h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun T : S.powerset => T.val) h
    exact Finite.of_injective enc henc
  letI : Fintype Fam := Fintype.ofFinite _
  letI : Fintype (W → Bool) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  let μgas : Measure Fam := @PMF.toMeasure Fam ⊤ (lawPMF π)
  let obs : Fam → W → Bool :=
    fun F => contourWindowSpins reference W F.val.val
  let refW : W → Bool := fun v => reference v.val
  let Eref : Set (W → Bool) := {s | s ≠ refW}
  let Eall : Fam → Prop :=
    fun F => ∃ v ∈ W, ∃ γ ∈ S,
      MatchingCylinder.filling γ v = true ∧ γ ∈ F.val.val
  let μ := (matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference W).toMeasure
  have hmeas : Measurable obs := measurable_of_countable _
  have hmap : μgas.map obs = μ := by
    change (@PMF.toMeasure Fam ⊤ (lawPMF π)).map obs = μ
    rw [@PMF.toMeasure_map _ _ obs ⊤ (MeasurableSpace.pi)
      (lawPMF π) (measurable_of_countable _)]
    dsimp [μ, obs, Fam, S, π, G, z, matchingSectorFiniteHeightReferenceWindowPMF,
      matchingSectorFiniteGasWindowPMF]
    rfl
  have hpre : obs ⁻¹' Eref ⊆ {F | Eall F} := by
    intro F hF
    by_contra hnot
    apply hF
    funext v
    have hfilter : F.val.val.filter
        (fun γ => MatchingCylinder.filling γ v.val = true) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      have hmem := (Finset.mem_filter.mp hγ).1
      have hfillγ := (Finset.mem_filter.mp hγ).2
      have hγS : γ ∈ S := by
        have hγL := F.property hmem
        exact Finset.mem_coe.mp hγL
      exact hnot ⟨v, v.property, γ, hγS, hfillγ, hmem⟩
    simp [obs, contourWindowSpins, refW, hfilter]
  have hmass : μgas {F | Eall F} ≤
      (W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β)) := by
    have h := hfill n Θ₁ Θ₂ M β hβ S W π
    have hevent :
        μgas {F | Eall F} = ContourGas.contourFamilyEventMass π Eall := by
      calc
        μgas {F | Eall F} =
            ∑' F, ({F | Eall F} : Set Fam).indicator (lawPMF π) F := by
          exact PMF.toMeasure_apply_eq_tsum (p := lawPMF π) (s := {F | Eall F})
        _ = ContourGas.contourFamilyEventMass π Eall := by
          unfold ContourGas.contourFamilyEventMass
          apply tsum_congr
          intro F
          simp [Set.indicator, Set.mem_setOf_eq]
    rw [hevent]
    exact h
  have hpreMeasure : μgas (obs ⁻¹' Eref) ≤
      (W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β)) :=
    (measure_mono hpre).trans hmass
  have hmapEvent : μ Eref = μgas (obs ⁻¹' Eref) := by
    rw [← hmap, Measure.map_apply hmeas (by
      change MeasurableSet ({refW}ᶜ)
      exact MeasurableSet.compl (measurableSet_singleton refW))]
  have hreal : (μ Eref).toReal ≤ (W.card : ℝ) * C * Real.exp (-c * β) := by
    rw [hmapEvent]
    have hne : (W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    have ht := ENNReal.toReal_mono hne hpreMeasure
    change (μgas (obs ⁻¹' Eref)).toReal ≤ _ at ht
    have hB : 0 ≤ C * Real.exp (-c * β) := by positivity
    calc
      (μgas (obs ⁻¹' Eref)).toReal ≤
          ((W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β))).toReal := ht
      _ = (W.card : ℝ) * C * Real.exp (-c * β) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_natCast]
        ring
  change (μ Eref).toReal ≤ _
  simpa [μ, Eref, refW] using hreal

/-- The local union gas factorizes the separated observables at every finite height. The
switching estimate is uniform in both the reference interface and the cutoff
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteHeightReferenceWindow_mixing_separated :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (H : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
          (hsep : ∀ a ∈ A, ∀ b ∈ B,
            ¬ matchingCylinderDistanceWithin a b (2 * r + 2))
          (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            ((matchingSectorFiniteHeightReferenceWindowPMF
              β M hM H reference W).toMeasure)
            (fun s : W → Bool => f (fun a : A =>
              s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool => g (fun b : B =>
              s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
              Real.exp (-c * β * r) := by
  obtain ⟨βS, CS, cS, hβS, hCS, hcS, hswitch⟩ :=
    matchingSectorFiniteHeightUnionLocalGasTV
  let β₀ := max βS matchingSectorFixedReferenceLocalLimitThreshold
  let C := 6 * CS
  refine ⟨β₀, C, cS, lt_of_lt_of_le hβS (le_max_left _ _), by positivity,
    hcS, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM H reference A B r hsep f g Bf Bg hBf hBg hf hg
  have hβS' : βS ≤ β := le_trans (le_max_left _ _) hβ
  let W := A ∪ B
  let fW : (W → Bool) → ℝ := fun s => f (fun a : A =>
    s ⟨a.val, Finset.mem_union_left B a.property⟩)
  let gW : (W → Bool) → ℝ := fun s => g (fun b : B =>
    s ⟨b.val, Finset.mem_union_right A b.property⟩)
  let μheight := (matchingSectorFiniteHeightReferenceWindowPMF
    β M hM H reference W).toMeasure
  let K := C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
    Real.exp (-cS * β * (r : ℝ))
  letI : Fintype (W → Bool) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hμprob : IsProbabilityMeasure μheight := by
    dsimp [μheight, matchingSectorFiniteHeightReferenceWindowPMF]
    infer_instance
  letI : IsProbabilityMeasure μheight := hμprob
  have hcutoffCovariance : |jointLimitCovariance μheight fW gW| ≤ K := by
    let S := matchingSectorFiniteHeightReferenceCutoff M hM H reference
    let UA₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
    let UB₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
    let UA := S.filter fun γ => γ ∈ UA₀
    let UB := S.filter fun γ => γ ∈ UB₀
    let T : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := UA ∪ UB
    let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)
    let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
      fun γ => contourBoltzmannActivity β γ
    let πS := ContourGas.finiteLaw (G := G) z S
    let πT := ContourGas.finiteLaw (G := G) z T
    let obsW : Finset (MatchingSectorContour n Θ₁ Θ₂ M) → W → Bool :=
      contourWindowSpins reference W
    let μlocal := (finiteGasObservablePMF πT obsW).toMeasure
    have hlocalProb : IsProbabilityMeasure μlocal := by
      dsimp [μlocal]
      infer_instance
    letI : IsProbabilityMeasure μlocal := hlocalProb
    have hAU : UA ⊆ UA₀ := by
      intro γ hγ
      exact (Finset.mem_filter.mp hγ).2
    have hBU : UB ⊆ UB₀ := by
      intro γ hγ
      exact (Finset.mem_filter.mp hγ).2
    have hlocalZero : jointLimitCovariance μlocal fW gW = 0 := by
      simpa [W, obsW, fW, gW, UA₀, UB₀] using
        matchingSectorFixedReferenceLocalUnion_covariance_eq_zero
          n Θ₁ Θ₂ M β reference A B r hsep UA UB hAU hBU f g
    have hScompat : ∀ γ ∈ S,
        matchingSectorContourCompatibleWithReference reference γ := by
      intro γ hγ
      obtain ⟨η, hη, rfl⟩ := Finset.mem_map.mp hγ
      exact (Finset.mem_filter.mp hη).2
    have hswitchH := hswitch β hβS' n Θ₁ Θ₂ M reference A B W (by simp [W])
      r S hScompat
    have htv : jointLimitTV μheight μlocal ≤
        2 * (CS * (W.card : ℝ) * Real.exp (-cS * β * r)) := by
      have hEvent (E : Set (W → Bool)) :
          |μheight.real E - μlocal.real E| ≤ contourWindowTV πS πT reference W := by
        have hleft : ContourGas.expectation πS
            (ContourGas.eventObservable
              (finiteGasObservableEvent (contourWindowSpins reference W) E)) =
            μheight.real E := by
          change ContourGas.expectation πS
              (ContourGas.eventObservable
                (finiteGasObservableEvent (contourWindowSpins reference W) E)) =
            (finiteGasObservablePMF πS (contourWindowSpins reference W)).toMeasure.real E
          simpa [πS, W] using
            finiteGasObservable_finiteLaw_eventExpectation_eq_measure
              (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M)) z S
              (contourWindowSpins reference W) E
        have hright : ContourGas.expectation πT
            (ContourGas.eventObservable
              (finiteGasObservableEvent (contourWindowSpins reference W) E)) =
            μlocal.real E := by
          simpa [μlocal, πT, T, z] using
            finiteGasObservable_finiteLaw_eventExpectation_eq_measure
              (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M)) z T
              (contourWindowSpins reference W) E
        rw [← hleft, ← hright]
        change |ContourGas.expectation πS
            (ContourGas.eventObservable (contourSpinEvent reference W E)) -
          ContourGas.expectation πT
            (ContourGas.eventObservable (contourSpinEvent reference W E))| ≤ _
        exact matchingSectorContourWindowTV_event_le πS πT reference W E
      have htvCore := jointLimitTV_le_two_eventSup μheight μlocal
        (contourWindowTV πS πT reference W) hEvent
      have hswitchBound : contourWindowTV πS πT reference W ≤
          CS * (W.card : ℝ) * Real.exp (-cS * β * r) := by
        simpa [S, UA₀, UB₀, UA, UB, T, πS, πT, G, z] using hswitchH
      calc
        jointLimitTV μheight μlocal ≤ 2 * contourWindowTV πS πT reference W := htvCore
        _ ≤ _ := mul_le_mul_of_nonneg_left hswitchBound (by norm_num)
    have hdiff := jointLimit_covariance_sub_le_tv μheight μlocal fW gW Bf Bg
      hBf hBg (by intro s; exact hf _) (by intro s; exact hg _)
    have hcoeff : 0 ≤ 3 * Bf * Bg := by positivity
    have hcardNat : W.card ≤ A.card + B.card := by
      simpa [W] using (Finset.card_union_le A B)
    have hcard : (W.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hcardNat
    have hlocalZero' : jointLimitCovariance μlocal fW gW = 0 := hlocalZero
    calc
      |jointLimitCovariance μheight fW gW| =
          |jointLimitCovariance μheight fW gW -
            jointLimitCovariance μlocal fW gW| := by rw [hlocalZero']; simp
      _ ≤ 3 * Bf * Bg * jointLimitTV μheight μlocal := hdiff
      _ ≤ 3 * Bf * Bg *
          (2 * (CS * (W.card : ℝ) * Real.exp (-cS * β * r))) :=
        mul_le_mul_of_nonneg_left htv hcoeff
      _ = (6 * CS * Bf * Bg * Real.exp (-cS * β * r)) * (W.card : ℝ) := by ring
      _ ≤ (6 * CS * Bf * Bg * Real.exp (-cS * β * r)) *
          ((A.card : ℝ) + B.card) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = K := by simp [K, C]; ring
  simpa [μheight, W, fW, gW, K] using hcutoffCovariance

/-- Bounded separations are controlled by the probability of any disagreement with the reference
spin configuration on the union window (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteHeightReferenceWindow_boundedCovariance :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            ((matchingSectorFiniteHeightReferenceWindowPMF
              β M hM H reference W).toMeasure)
            (fun s : W → Bool => f (fun a : A =>
              s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool => g (fun b : B =>
              s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-c * β) := by
  obtain ⟨βE, CE, cE, hβE, hCE, hcE, hevent⟩ :=
    matchingSectorFiniteHeightReferenceWindow_referenceEvent_le
  refine ⟨βE, 6 * CE, cE, hβE, by positivity, hcE, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM H reference A B f g Bf Bg hBf hBg hf hg
  classical
  let W := A ∪ B
  let ν := (matchingSectorFiniteHeightReferenceWindowPMF
    β M hM H reference W).toMeasure
  let refW : W → Bool := fun v => reference v.val
  let Eref : Set (W → Bool) := {s | s ≠ refW}
  let fW : (W → Bool) → ℝ := fun s => f (fun a : A =>
    s ⟨a.val, Finset.mem_union_left B a.property⟩)
  let gW : (W → Bool) → ℝ := fun s => g (fun b : B =>
    s ⟨b.val, Finset.mem_union_right A b.property⟩)
  letI : Fintype (W → Bool) := inferInstance
  letI : Countable (W → Bool) := by infer_instance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hνprob : IsProbabilityMeasure ν := by
    dsimp [ν, matchingSectorFiniteHeightReferenceWindowPMF]
    infer_instance
  letI : IsProbabilityMeasure ν := hνprob
  have hdisagreement : ν.real Eref ≤
      (W.card : ℝ) * CE * Real.exp (-cE * β) := by
    simpa [ν, Eref, W, refW] using
      hevent β hβ n Θ₁ Θ₂ M hM H reference W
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
  have hboundF : ∀ s, |fW s| ≤ Bf := by intro s; exact hf _
  have hboundG : ∀ s, |gW s| ≤ Bg := by intro s; exact hg _
  have hcov := jointLimit_covariance_sub_le_tv ν (ν.map refMap) fW gW
    Bf Bg hBf hBg hboundF hboundG
  have hcardNat : W.card ≤ A.card + B.card := by
    simpa [W] using Finset.card_union_le A B
  have hcard : (W.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hcardNat
  have hexp : 0 ≤ Real.exp (-cE * β) := (Real.exp_pos _).le
  have hcore : (W.card : ℝ) * CE * Real.exp (-cE * β) ≤
      ((A.card : ℝ) + (B.card : ℝ)) * CE * Real.exp (-cE * β) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard hCE.le) hexp
  calc
    |jointLimitCovariance ν fW gW| =
        |jointLimitCovariance ν fW gW - jointLimitCovariance (ν.map refMap) fW gW| := by
          rw [hzero]
          simp
    _ ≤ 3 * Bf * Bg * jointLimitTV ν (ν.map refMap) := hcov
    _ ≤ 3 * Bf * Bg * (2 * ν.real Eref) :=
      mul_le_mul_of_nonneg_left hTV (by positivity)
    _ = 6 * Bf * Bg * ν.real Eref := by ring
    _ ≤ 6 * Bf * Bg * ((W.card : ℝ) * CE * Real.exp (-cE * β)) :=
      mul_le_mul_of_nonneg_left hdisagreement (by positivity)
    _ ≤ (6 * CE) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-cE * β) := by
      calc
        _ ≤ 6 * Bf * Bg * (((A.card : ℝ) + (B.card : ℝ)) * CE *
            Real.exp (-cE * β)) := mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = (6 * CE) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-cE * β) := by simp only [Nat.cast_add]; ring

/-- The finite-height reference kernel has the covariance estimate at every separation.
Large separations use the factorized local union gas; bounded separations use the reference-spin
comparison. Constants do not depend on the cutoff or reference. -/
theorem matchingSectorFiniteHeightReferenceWindow_mixing_all_separations :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (d : ℕ)
          (hsep : ∀ a ∈ A, ∀ b ∈ B,
            ¬ matchingCylinderDistanceWithin a b d)
          (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            ((matchingSectorFiniteHeightReferenceWindowPMF
              β M hM H reference W).toMeasure)
            (fun s : W → Bool => f (fun a : A =>
              s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool => g (fun b : B =>
              s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
              Real.exp (-c * β * d) := by
  obtain ⟨βS, CS, cS, hβS, hCS, hcS, hseparated⟩ :=
    matchingSectorFiniteHeightReferenceWindow_mixing_separated
  obtain ⟨βB, CB, cB, hβB, hCB, hcB, hbounded⟩ :=
    matchingSectorFiniteHeightReferenceWindow_boundedCovariance
  let β₀ := max βS βB
  let C := CS + CB
  let c := min (cS / 8) (cB / 4)
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le hβS (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) (by positivity)
  refine ⟨β₀, C, c, hβ₀pos, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM H reference A B d hsep f g Bf Bg hBf hBg hf hg
  have hβS' : βS ≤ β := le_trans (le_max_left _ _) hβ
  have hβB' : βB ≤ β := le_trans (le_max_right _ _) hβ
  have hβnonneg : 0 ≤ β := le_trans hβ₀pos.le hβ
  let W := A ∪ B
  by_cases hd : 4 ≤ d
  · let r := d / 4
    have hrad : 2 * r + 2 ≤ d := by dsimp [r]; omega
    have hsep' : ∀ a ∈ A, ∀ b ∈ B,
        ¬ matchingCylinderDistanceWithin a b (2 * r + 2) := by
      intro a ha b hb hnear
      exact hsep a ha b hb (matchingCylinderDistanceWithin_mono hnear hrad)
    have hlarge := hseparated β hβS' n Θ₁ Θ₂ M hM H reference A B r hsep'
      f g Bf Bg hBf hBg hf hg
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
  · have hdsmall : d ≤ 3 := by omega
    have hsmall := hbounded β hβB' n Θ₁ Θ₂ M hM H reference A B f g
      Bf Bg hBf hBg hf hg
    have hcBbound : c ≤ cB / 4 := min_le_right _ _
    have hcd : c * (d : ℝ) ≤ cB := by
      have hdR : (d : ℝ) / 4 ≤ 1 := by
        have hdCast : (d : ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
        linarith
      calc
        c * (d : ℝ) ≤ (cB / 4) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hcBbound (Nat.cast_nonneg _)
        _ = cB * ((d : ℝ) / 4) := by ring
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
          have hfactor : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by positivity
          calc
            CB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) =
                CB * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) := by ring
            _ ≤ (CS + CB) * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hfactor
            _ = (CS + CB) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by ring
    simpa [W, C, c] using le_trans hsmall hconst

/- Statement — `matchingSectorFiniteHeightReferenceWindow_referenceEvent_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFiniteHeightReferenceWindow_referenceEvent_le :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
          ((matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference W).toMeasure).real
              {s | s ≠ fun v : W => reference v.val} ≤
            (W.card : ℝ) * C * Real.exp (-c * β)
```

- `H` is arbitrary finite height and the bound is uniform in it, the matching, and reference.
- The mismatch event is contained in the union of contour-filling events over `W`.
- The source's fixed-cube filling budget and the finite union bound give the result. -/

/- Statement — `matchingSectorFiniteHeightReferenceWindow_mixing_all_separations`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; finite-height cutoff version).

Verbatim Lean statement:

```lean
theorem matchingSectorFiniteHeightReferenceWindow_mixing_all_separations:
 ∃ β₀ C c: ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
 ∀ (β : ℝ) (hβ : β₀ ≤ β),
 ∀ (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hM: M ∈ gammaCompatible n Θ₁ Θ₂) (H: ℕ)
 (reference: CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
 (A B: Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
 (d: ℕ)
 (hsep: ∀ a ∈ A, ∀ b ∈ B,
 ¬ matchingCylinderDistanceWithin a b d)
 (f: (A → Bool) → ℝ) (g: (B → Bool) → ℝ)
 (Bf Bg: ℝ) (hBf: 0 ≤ Bf) (hBg: 0 ≤ Bg)
 (hf: ∀ x, |f x| ≤ Bf) (hg: ∀ x, |g x| ≤ Bg),
 let W := A ∪ B
 |jointLimitCovariance
 ((matchingSectorFiniteHeightReferenceWindowPMF
 β M hM H reference W).toMeasure)
 (fun s: W → Bool => f (fun a: A =>
 s ⟨a.val, Finset.mem_union_left B a.property⟩))
 (fun s: W → Bool => g (fun b: B =>
 s ⟨b.val, Finset.mem_union_right A b.property⟩))|
 ≤ C * Bf * Bg * ((A.card + B.card: ℕ): ℝ) *
 Real.exp (-c * β * d)
```

- `H` is the finite height cutoff; all constants are uniform in `H`, the matching, and reference.
- `hsep` is the pairwise distance lower bound for the two finite observable supports.
- The conclusion is the source covariance estimate with the `|A|+|B|` factor. -/

end TiltedIsing.Impl.Ising
end
