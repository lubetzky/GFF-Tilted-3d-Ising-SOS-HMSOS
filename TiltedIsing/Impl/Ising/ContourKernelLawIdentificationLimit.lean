-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLawIdentification

import Mathlib.Tactic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

private theorem matchingSectorLimitSpinWindow_eq_truncated_of_noLarge
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (k : ℕ)
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (field : MatchingSectorContour n Θ₁ Θ₂ M → Bool)
    (hcontainsB : ∀ γ, ∀ v ∈ A, MatchingCylinder.filling γ v = true →
      MatchingCylinder.mass γ ≤ k → γ ∈ B)
    (hno : ∀ γ, k < MatchingCylinder.mass γ → ∀ v ∈ A,
      MatchingCylinder.filling γ v = true → field γ = true → False) :
    A.restrict (matchingSectorLimitSpinFromContours M reference field) =
      matchingSectorTruncatedSpinWindow M reference A B (B.restrict field) := by
  classical
  let E : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | ∃ v ∈ A, MatchingCylinder.filling γ v = true ∧ field γ = true}
  have hsub : E ⊆ (B : Set (MatchingSectorContour n Θ₁ Θ₂ M)) := by
    intro γ hγ
    rcases hγ with ⟨v, hv, hfill, hfield⟩
    by_contra hγB
    have hmass : MatchingCylinder.mass γ ≤ k := by
      by_contra hlarge
      exact hno γ (Nat.lt_of_not_ge hlarge) v hv hfill hfield
    exact hγB (hcontainsB γ v hv hfill hmass)
  have hfinite : E.Finite := B.finite_toSet.subset hsub
  let F := hfinite.toFinset
  have hF (γ : MatchingSectorContour n Θ₁ Θ₂ M) : γ ∈ F ↔
      ∃ v ∈ A, MatchingCylinder.filling γ v = true ∧ field γ = true := by
    simpa [E, F] using (hfinite.mem_toFinset γ)
  have hsmall : ∀ γ ∈ F, ∀ v ∈ A, MatchingCylinder.filling γ v = true →
      MatchingCylinder.mass γ ≤ k := by
    intro γ hγ v hv hfill
    by_contra hlarge
    rcases (hF γ).mp hγ with ⟨w, hw, hfillw, hfield⟩
    exact hno γ (Nat.lt_of_not_ge hlarge) v hv hfill hfield
  have hcontains : ∀ γ ∈ F, ∀ v ∈ A, MatchingCylinder.filling γ v = true →
      MatchingCylinder.mass γ ≤ k → γ ∈ B := by
    intro γ hγ v hv hfill hmass
    exact hcontainsB γ v hv hfill hmass
  have hcut := matchingSectorFiniteCutoffSpinWindow_eq_truncated
    M reference A k F B hcontains hsmall
  have hindicator : matchingSectorTruncatedSpinWindow M reference A B
      (contourFamilyIndicatorWindow B F) =
        matchingSectorTruncatedSpinWindow M reference A B (B.restrict field) := by
    funext v
    have hcard : (B.attach.filter fun γ => γ.1 ∈ F ∧
        MatchingCylinder.filling γ.1 v.1 = true).card =
        (B.attach.filter fun γ => field γ.1 = true ∧
          MatchingCylinder.filling γ.1 v.1 = true).card := by
      congr 1
      ext γ
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hB, hrest⟩
        rcases hrest with ⟨hγF, hfill⟩
        rcases (hF γ.1).mp hγF with ⟨w, hw, hfillw, hfield⟩
        exact ⟨hB, hfield, hfill⟩
      · rintro ⟨hB, hrest⟩
        rcases hrest with ⟨hfield, hfill⟩
        exact ⟨hB, ⟨(hF γ.1).mpr ⟨v.1, v.2, hfill, hfield⟩, hfill⟩⟩
    simp only [matchingSectorTruncatedSpinWindow, contourFamilyIndicatorWindow,
      Finset.restrict_def, decide_eq_true_eq]
    rw [hcard]
    rfl
  have hwindow : A.restrict (matchingSectorLimitSpinFromContours M reference field) =
      contourWindowSpins reference A F := by
    funext v
    let S : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
      {γ | MatchingCylinder.filling γ v.1 = true ∧ field γ = true}
    have hSvSub : S ⊆ E := by
      intro γ hγ
      exact ⟨v.1, v.2, hγ.1, hγ.2⟩
    have hSvFinite : S.Finite := hfinite.subset hSvSub
    have hfilter : F.filter (fun γ => MatchingCylinder.filling γ v.1 = true) =
        hSvFinite.toFinset := by
      ext γ
      rw [Finset.mem_filter, hfinite.mem_toFinset, hSvFinite.mem_toFinset]
      constructor
      · rintro ⟨hγE, hfill⟩
        change (∃ w ∈ A, MatchingCylinder.filling γ w = true ∧ field γ = true) at hγE
        rcases hγE with ⟨w, hw, hfillw, hfield⟩
        exact ⟨hfill, hfield⟩
      · rintro ⟨hfill, hfield⟩
        exact ⟨⟨v.1, v.2, hfill, hfield⟩, hfill⟩
    change matchingSectorLimitSpinFromContours M reference field v.1 = _
    simp [contourWindowSpins, matchingSectorLimitSpinFromContours, S,
      hSvFinite, hfilter]
  calc
    A.restrict (matchingSectorLimitSpinFromContours M reference field) =
        contourWindowSpins reference A F := hwindow
    _ = matchingSectorTruncatedSpinWindow M reference A B
        (contourFamilyIndicatorWindow B F) := hcut
    _ = matchingSectorTruncatedSpinWindow M reference A B (B.restrict field) := hindicator

private theorem matchingSectorJointLimitTV_nonneg {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : 0 ≤ jointLimitTV μ ν := by
  unfold jointLimitTV
  exact tsum_nonneg fun _ => abs_nonneg _

/-- At every finite filling-mass cutoff, the two limiting window laws differ by at most the
finite-cutoff approximation error plus the large-filling tail. -/
private theorem matchingSectorLimitSpinContourTV_bound :
    ∃ Ccut ccut Ctail ctail : ℝ, 0 < Ccut ∧ 0 < ccut ∧ 0 < Ctail ∧ 0 < ctail ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (Qspin : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)))
          (Qcontour : Measure
            ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool))),
          IsProbabilityMeasure Qspin →
          jointLimitLocally
            (fun m => matchingSectorFixedReferenceJointMeasure
              β n Θ₁ Θ₂ M m reference) Qspin →
          IsProbabilityMeasure Qcontour →
          jointLimitLocally
            (fun m => matchingSectorCutoffContourJointMeasure
              β n Θ₁ Θ₂ M m reference) Qcontour →
          ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (k : ℕ),
            jointLimitTV
              ((jointLimitWindowLaw Qspin A ∅).map Prod.fst)
              (Qcontour.map fun p => A.restrict
                (matchingSectorLimitSpinFromContours M reference p.1)) ≤
              2 * (A.card : ℝ) * Ccut * Real.exp (-ccut * (k : ℝ) * β) +
                2 * (A.card : ℝ) * Ctail * Real.exp (-ctail * (k : ℝ) * β) := by
  obtain ⟨Ccut, ccut, hCcut, hccut, hcut⟩ :=
    matchingSectorCutoffSpinWindowTV_smallFillingWindow_le
  obtain ⟨Ctail, ctail, hCtail, hctail, htail⟩ :=
    matchingSectorContourFieldLocalLimit_largeFilling_probability_le
  refine ⟨Ccut, ccut, Ctail, ctail, hCcut, hccut, hCtail, hctail, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference Qspin Qcontour hQspin hspinLocal
    hQcontour hcontourLocal A k
  classical
  letI : IsProbabilityMeasure Qspin := hQspin
  letI : IsProbabilityMeasure Qcontour := hQcontour
  let B := matchingSectorSmallFillingWindow M A k
  let spinCutoff : ℕ → Measure
      ((A → Bool)) := fun m =>
        (jointLimitWindowLaw
          (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map
            Prod.fst
  let spinLimit : Measure (A → Bool) :=
    (jointLimitWindowLaw Qspin A ∅).map Prod.fst
  let baseWindow := (∅ : Finset Empty).restrict matchingSectorTrivialBase
  let spinT : (B → Bool) → A → Bool := matchingSectorTruncatedSpinWindow M reference A B
  let trunc : ((B → Bool) × ((∅ : Finset Empty) → Bool)) → A → Bool :=
    fun p => spinT p.1
  let contourCutoff : ℕ → Measure (A → Bool) := fun m =>
    (jointLimitWindowLaw
      (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) B ∅).map trunc
  let contourLimitTrunc : Measure (A → Bool) :=
    (jointLimitWindowLaw Qcontour B ∅).map trunc
  let contourLimitSpin : Measure (A → Bool) :=
    Qcontour.map fun p => A.restrict
      (matchingSectorLimitSpinFromContours M reference p.1)
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
  letI : MeasurableSpace (B → Bool) := MeasurableSpace.pi
  letI : MeasurableSpace ((∅ : Finset Empty) → Bool) := MeasurableSpace.pi
  have htrunc : Measurable trunc := Measurable.of_discrete
  have hspinT : Measurable spinT := Measurable.of_discrete
  have hspinLocTV := jointLimitTV_of_locally
    (fun m => matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference)
    Qspin hspinLocal A (∅ : Finset Empty)
  have hspinMapBound (m : ℕ) :
      jointLimitTV (spinCutoff m) spinLimit ≤
        jointLimitTV
          (jointLimitWindowLaw
            (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
          (jointLimitWindowLaw Qspin A ∅) := by
    exact matchingSectorJointLimitTV_map_le _ _ Prod.fst measurable_fst
  have hspinForward : Tendsto
      (fun m => jointLimitTV (spinCutoff m) spinLimit) atTop (𝓝 0) := by
    apply squeeze_zero (fun m => matchingSectorJointLimitTV_nonneg _ _)
      hspinMapBound
    exact hspinLocTV
  have hspinBack : Tendsto
      (fun m => jointLimitTV spinLimit (spinCutoff m)) atTop (𝓝 0) := by
    have heq : (fun m => jointLimitTV spinLimit (spinCutoff m)) =
        fun m => jointLimitTV (spinCutoff m) spinLimit := by
      funext m
      exact matchingSectorJointLimitTV_symm _ _
    rw [heq]
    exact hspinForward
  have hcontourLocTV := jointLimitTV_of_locally
    (fun m => matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference)
    Qcontour hcontourLocal B (∅ : Finset Empty)
  have hcontourMapBound (m : ℕ) :
      jointLimitTV (contourCutoff m) contourLimitTrunc ≤
        jointLimitTV
          (jointLimitWindowLaw
            (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) B ∅)
          (jointLimitWindowLaw Qcontour B ∅) := by
    exact matchingSectorJointLimitTV_map_le _ _ trunc htrunc
  have hcontourTruncConverges : Tendsto
      (fun m => jointLimitTV (contourCutoff m) contourLimitTrunc)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun m => matchingSectorJointLimitTV_nonneg _ _)
      hcontourMapBound
    exact hcontourLocTV
  have hspinProjection (m : ℕ) : spinCutoff m =
      (matchingSectorFixedReferenceCutoffWindowPMF
        β n Θ₁ Θ₂ M m reference A).toMeasure := by
    exact matchingSectorFixedReferenceJointWindow_fst
      β n Θ₁ Θ₂ M m reference A
  have hcontourProjection (m : ℕ) : contourCutoff m =
      ((matchingSectorCutoffContourWindowPMF
        β n Θ₁ Θ₂ M m reference B).map
          (matchingSectorTruncatedSpinWindow M reference A B)).toMeasure := by
    change (jointLimitWindowLaw
        (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) B ∅).map
          (fun p => matchingSectorTruncatedSpinWindow M reference A B p.1) = _
    calc
      _ = ((jointLimitWindowLaw
          (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) B ∅).map
            Prod.fst).map (matchingSectorTruncatedSpinWindow M reference A B) := by
        simpa [trunc, spinT, Function.comp_def] using
          (Measure.map_map hspinT measurable_fst).symm
      _ = ((matchingSectorCutoffContourWindowPMF
          β n Θ₁ Θ₂ M m reference B).toMeasure).map
            (matchingSectorTruncatedSpinWindow M reference A B) := by
        rw [matchingSectorCutoffContourJointWindow_fst]
      _ = _ := by
        rw [← PMF.toMeasure_map spinT
          (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference B)
          hspinT]
  have hfiniteBound :
      ∀ m, jointLimitTV (spinCutoff m) (contourCutoff m) ≤
        2 * (A.card : ℝ) * Ccut * Real.exp (-ccut * (k : ℝ) * β) := by
    intro m
    rw [hspinProjection, hcontourProjection]
    exact hcut β hβ n Θ₁ Θ₂ M m reference A k
  have htruncLimitBound :
      jointLimitTV spinLimit contourLimitTrunc ≤
        2 * (A.card : ℝ) * Ccut * Real.exp (-ccut * (k : ℝ) * β) :=
    matchingSectorJointLimitTV_limit_bound spinLimit contourLimitTrunc
      spinCutoff contourCutoff _ hspinBack hcontourTruncConverges hfiniteBound
  let I := {v // v ∈ A}
  have hlargeBound :
      (Qcontour {p | ∃ v ∈ A, ∃ γ,
        MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
          p.1 γ = true}).toReal ≤
        (A.card : ℝ) * Ctail * Real.exp (-ctail * (k : ℝ) * β) := by
    let E : Set
        ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) :=
      {p | ∃ v ∈ A, ∃ γ, MatchingCylinder.filling γ v = true ∧
        k < MatchingCylinder.mass γ ∧ p.1 γ = true}
    let Ev (v : I) : Set
        ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) :=
      {p | ∃ γ, MatchingCylinder.filling γ v.1 = true ∧
        k < MatchingCylinder.mass γ ∧ p.1 γ = true}
    letI : Fintype I := Finset.Subtype.fintype A
    have hEeq : E = ⋃ v : I, Ev v := by
      ext p
      constructor
      · rintro ⟨v, hv, γ, hfill, hmass, hγ⟩
        exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, γ, hfill, hmass, hγ⟩
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨v, γ, hfill, hmass, hγ⟩
        exact ⟨v.1, v.2, γ, hfill, hmass, hγ⟩
    have hsite (v : I) : Qcontour (Ev v) ≤
        ENNReal.ofReal (Ctail * Real.exp (-ctail * (k : ℝ) * β)) := by
      exact htail β hβ n Θ₁ Θ₂ M reference Qcontour hQcontour
        hcontourLocal v.1 k
    have hsum : Qcontour E ≤
        ∑ v : I, ENNReal.ofReal (Ctail * Real.exp (-ctail * (k : ℝ) * β)) := by
      rw [hEeq]
      calc
        Qcontour (⋃ v : I, Ev v) ≤ ∑' v : I, Qcontour (Ev v) := measure_iUnion_le _
        _ = ∑ v : I, Qcontour (Ev v) := by rw [tsum_fintype]
        _ ≤ _ := Finset.sum_le_sum fun v hv => hsite v
    have hsumNe : (∑ v : I,
        ENNReal.ofReal (Ctail * Real.exp (-ctail * (k : ℝ) * β))) ≠ ⊤ := by
      apply ENNReal.sum_ne_top.mpr
      intro v hv
      exact ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hsumNe hsum
    have hrealSum : (∑ v : I,
        ENNReal.ofReal (Ctail * Real.exp (-ctail * (k : ℝ) * β))).toReal =
          (A.card : ℝ) * (Ctail * Real.exp (-ctail * (k : ℝ) * β)) := by
      rw [ENNReal.toReal_sum]
      · calc
          _ = ∑ v : I, Ctail * Real.exp (-ctail * (k : ℝ) * β) := by
            simp [ENNReal.toReal_ofReal,
              mul_nonneg hCtail.le (Real.exp_nonneg _)]
          _ = ∑ v ∈ A, Ctail * Real.exp (-ctail * (k : ℝ) * β) := by
            simpa only [Finset.attach_eq_univ] using
              (Finset.sum_attach A (fun _ => Ctail *
                Real.exp (-ctail * (k : ℝ) * β)))
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      · intro v hv
        exact ENNReal.ofReal_ne_top
    rw [hrealSum] at hreal
    calc
      (Qcontour {p | ∃ v ∈ A, ∃ γ,
        MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
          p.1 γ = true}).toReal ≤
          (A.card : ℝ) * (Ctail * Real.exp (-ctail * (k : ℝ) * β)) := by
            simpa [E] using hreal
      _ = (A.card : ℝ) * Ctail * Real.exp (-ctail * (k : ℝ) * β) := by ring
  have hlargeTail :
      jointLimitTV contourLimitTrunc contourLimitSpin ≤
        2 * (A.card : ℝ) * Ctail * Real.exp (-ctail * (k : ℝ) * β) := by
    let joint : Measure ((A → Bool) × (B → Bool)) :=
      Qcontour.map (fun p =>
        (A.restrict (matchingSectorLimitSpinFromContours M reference p.1),
          B.restrict p.1))
    let f : (A → Bool) × (B → Bool) → A → Bool := Prod.fst
    let g : (A → Bool) × (B → Bool) → A → Bool := fun p => trunc (p.2, baseWindow)
    have hf : Measurable f := measurable_fst
    have hg : Measurable g := Measurable.of_discrete
    let bad : Set ((A → Bool) × (B → Bool)) := {x | f x ≠ g x}
    have hbad : MeasurableSet bad := (Set.toFinite bad).measurableSet
    have hj : Measurable (fun p :
        (MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool) =>
        (A.restrict (matchingSectorLimitSpinFromContours M reference p.1),
          B.restrict p.1)) := by
      exact (((Finset.measurable_restrict A).comp
        ((matchingSectorLimitSpinFromContours_measurable M reference).comp measurable_fst)).prodMk
          ((Finset.measurable_restrict B).comp measurable_fst))
    let E : Set
        ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) :=
      {p | ∃ v ∈ A, ∃ γ, MatchingCylinder.filling γ v = true ∧
        k < MatchingCylinder.mass γ ∧ p.1 γ = true}
    have hpre : (fun p : (MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool) =>
        (A.restrict (matchingSectorLimitSpinFromContours M reference p.1), B.restrict p.1)) ⁻¹'
          bad ⊆ E := by
      intro p hp
      by_contra hnot
      have hno : ∀ γ, k < MatchingCylinder.mass γ → ∀ v ∈ A,
          MatchingCylinder.filling γ v = true → p.1 γ = true → False := by
        intro γ hmass v hv hfill hγ
        exact hnot ⟨v, hv, γ, hfill, hmass, hγ⟩
      have hpoint := matchingSectorLimitSpinWindow_eq_truncated_of_noLarge
        M reference A k B p.1
        (fun γ v hv hfill hmass => matchingSectorSmallFillingWindow_contains
          M A k hv hfill hmass) hno
      exact hp (by simpa [f, g, trunc, baseWindow] using hpoint)
    have hbadMap : joint bad = Qcontour
        ((fun p : (MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool) =>
          (A.restrict (matchingSectorLimitSpinFromContours M reference p.1),
            B.restrict p.1)) ⁻¹' bad) := by
      dsimp [joint]
      exact Measure.map_apply hj hbad
    have hbadReal : (joint bad).toReal ≤ (Qcontour E).toReal := by
      rw [hbadMap]
      apply ENNReal.toReal_mono (measure_ne_top Qcontour E)
      exact measure_mono hpre
    have hTV := jointLimitTV_map_agree_except joint f g hf hg hbad
    have hmaps : joint.map f = contourLimitSpin ∧ joint.map g = contourLimitTrunc := by
      constructor
      · change Measure.map Prod.fst (Measure.map
          (fun p => (A.restrict (matchingSectorLimitSpinFromContours M reference p.1),
            B.restrict p.1)) Qcontour) = _
        rw [Measure.map_map measurable_fst hj]
        rfl
      · change Measure.map g (Measure.map
          (fun p => (A.restrict (matchingSectorLimitSpinFromContours M reference p.1),
            B.restrict p.1)) Qcontour) = _
        change Measure.map g
            (Measure.map
              (fun p => (A.restrict
                (matchingSectorLimitSpinFromContours M reference p.1), B.restrict p.1))
              Qcontour) =
          Measure.map trunc
            (Measure.map (jointLimitProjection B (∅ : Finset Empty)) Qcontour)
        rw [Measure.map_map hg hj,
          Measure.map_map htrunc (jointLimitProjection_measurable B (∅ : Finset Empty))]
        congr 1
    have hTVsmall : jointLimitTV (contourLimitSpin) (contourLimitTrunc) ≤
        2 * (A.card : ℝ) * Ctail * Real.exp (-ctail * (k : ℝ) * β) := by
      calc
        jointLimitTV contourLimitSpin contourLimitTrunc =
            jointLimitTV (joint.map f) (joint.map g) := by rw [hmaps.1, hmaps.2]
        _ ≤ 2 * (joint bad).toReal := hTV
        _ ≤ 2 * (Qcontour E).toReal := by
          exact mul_le_mul_of_nonneg_left hbadReal (by norm_num)
        _ ≤ 2 * ((A.card : ℝ) * Ctail *
            Real.exp (-ctail * (k : ℝ) * β)) := by
          exact mul_le_mul_of_nonneg_left (by simpa [E] using hlargeBound)
            (by norm_num)
        _ = 2 * (A.card : ℝ) * Ctail *
            Real.exp (-ctail * (k : ℝ) * β) := by ring
    calc
      jointLimitTV contourLimitTrunc contourLimitSpin =
          jointLimitTV contourLimitSpin contourLimitTrunc :=
            matchingSectorJointLimitTV_symm _ _
      _ ≤ 2 * (A.card : ℝ) * Ctail *
          Real.exp (-ctail * (k : ℝ) * β) := hTVsmall
  have hbound : jointLimitTV spinLimit contourLimitSpin ≤
      2 * (A.card : ℝ) * Ccut * Real.exp (-ccut * (k : ℝ) * β) +
        2 * (A.card : ℝ) * Ctail * Real.exp (-ctail * (k : ℝ) * β) := by
    exact (matchingSectorJointLimitTV_triangle spinLimit contourLimitTrunc
      contourLimitSpin).trans (add_le_add htruncLimitBound hlargeTail)
  exact hbound

/-- The spin marginal of the fixed-reference local limit agrees with parity reconstructed from
the contour-field local limit. The proof truncates to finite filling windows, passes those
truncations through the contour limit, and then sends the filling-mass cutoff to infinity using
the uniform large-filling tail (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorLimitSpinContourLaw_identification :
    ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (Qspin : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)))
          (Qcontour : Measure
            ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool))),
          IsProbabilityMeasure Qspin →
          jointLimitLocally
            (fun m => matchingSectorFixedReferenceJointMeasure
              β n Θ₁ Θ₂ M m reference) Qspin →
          IsProbabilityMeasure Qcontour →
          jointLimitLocally
            (fun m => matchingSectorCutoffContourJointMeasure
              β n Θ₁ Θ₂ M m reference) Qcontour →
          ∀ A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
            jointLimitTV
              ((jointLimitWindowLaw Qspin A ∅).map Prod.fst)
              (Qcontour.map fun p => A.restrict
                (matchingSectorLimitSpinFromContours M reference p.1)) = 0 := by
  obtain ⟨Ccut, ccut, Ctail, ctail, hCcut, hccut, hCtail, hctail, hbound⟩ :=
    matchingSectorLimitSpinContourTV_bound
  intro β hβ n Θ₁ Θ₂ M reference Qspin Qcontour hQspin hspinLocal
    hQcontour hcontourLocal A
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hdecay (C c : ℝ) (hc : 0 < c) :
      Tendsto (fun k : ℕ => 2 * (A.card : ℝ) * C *
        Real.exp (-c * (k : ℝ) * β)) atTop (𝓝 0) := by
    let q := c * β
    have hq : 0 < q := mul_pos hc hβpos
    have hlinear : Tendsto (fun k : ℕ => q * (k : ℝ)) atTop atTop := by
      simpa [q] using (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
    have hexp : Tendsto (fun k : ℕ => Real.exp (-q * (k : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
    have heq : (fun k : ℕ => 2 * (A.card : ℝ) * C *
        Real.exp (-c * (k : ℝ) * β)) =
        fun k : ℕ => (2 * (A.card : ℝ) * C) * Real.exp (-q * (k : ℝ)) := by
      funext k
      have harg : -c * (k : ℝ) * β = -q * (k : ℝ) := by
        dsimp [q]
        ring
      rw [harg]
    rw [heq]
    simpa using hexp.const_mul (2 * (A.card : ℝ) * C)
  have hsumZero : Tendsto (fun k : ℕ =>
      2 * (A.card : ℝ) * Ccut * Real.exp (-ccut * (k : ℝ) * β) +
        2 * (A.card : ℝ) * Ctail * Real.exp (-ctail * (k : ℝ) * β))
      atTop (𝓝 0) :=
    by simpa using (hdecay Ccut ccut hccut).add (hdecay Ctail ctail hctail)
  let value := jointLimitTV
    ((jointLimitWindowLaw Qspin A ∅).map Prod.fst)
    (Qcontour.map fun p => A.restrict
      (matchingSectorLimitSpinFromContours M reference p.1))
  have hconstant : Tendsto (fun _ : ℕ => value) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => matchingSectorJointLimitTV_nonneg _ _)
      (fun k => hbound β hβ n Θ₁ Θ₂ M reference Qspin Qcontour
        hQspin hspinLocal hQcontour hcontourLocal A k)
    exact hsumZero
  have hconstantLimit : Tendsto (fun _ : ℕ => value) atTop (𝓝 value) :=
    tendsto_const_nhds
  have hvalue : 0 = value := tendsto_nhds_unique hconstant hconstantLimit
  simpa [value] using hvalue.symm

/- Statement — finite-window law-identification bridge
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorLimitSpinContourLaw_identification :
    ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (Qspin : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)))
          (Qcontour : Measure
            ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool))),
          IsProbabilityMeasure Qspin →
          jointLimitLocally
            (fun m => matchingSectorFixedReferenceJointMeasure
              β n Θ₁ Θ₂ M m reference) Qspin →
          IsProbabilityMeasure Qcontour →
          jointLimitLocally
            (fun m => matchingSectorCutoffContourJointMeasure
              β n Θ₁ Θ₂ M m reference) Qcontour →
          ∀ A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
            jointLimitTV
              ((jointLimitWindowLaw Qspin A ∅).map Prod.fst)
              (Qcontour.map fun p => A.restrict
                (matchingSectorLimitSpinFromContours M reference p.1)) = 0
```

- Large-β regime: `1000000 ≤ β`.
- Matching-cylinder periods and fixed reference: `n`, `Θ₁`, `Θ₂`, `M`, and `reference`.
- Spin local limit: `Qspin`, its probability instance, and its local convergence premise.
- Contour local limit: `Qcontour`, its probability instance, and its local convergence premise.
- Finite-window equality: the final zero total-variation distance for every finite cube set `A`.
- Truncation parameters and tail constants are proof data and do not enter the statement. -/

end TiltedIsing.Impl.Ising
end

