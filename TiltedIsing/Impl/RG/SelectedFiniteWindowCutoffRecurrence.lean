-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedRatioCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowCutoffWordUniqueness

/-! # The simultaneous cutoff-free ordinary tables -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A fixed spatial exponent admits cutoff-free prepared tables with an
arbitrary degree floor and a common activity ceiling. -/
theorem selectedStagedCutoffRecurrence_of_flatBeta_withFixedSpatialExponent_and_groupedBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax : ℝ) (hκmax : 0 < κmax)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ κmax ∧
    ∀ degreeFloor activityCap : ℝ, 0 < activityCap →
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ degreeFloor ≤ A ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d → 0 < |g| →
      let D := packet7C3SelectedChart P i
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let Z (j : ℕ) (L : ℝ) := if hL : 0 < L then limUnder atTop (fun N => zAt (w L hL N) g j) else 0
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
      ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
        (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
        (v : ∀ L : ℝ, 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
        (V : ℕ → ℝ → SelectedPlaneWords),
        (∀ j q, M j q < ⊤) ∧
        (∀ j, (∑' q, envelopeActivity A 1 j (M j) q) ≤ ENNReal.ofReal activityCap ∧ (∑' p, E j p) < ⊤) ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v L hL N 0) ∧
          ∃ κ' ρ A K, StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' ρ A K (v L hL N)) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 (Z j L)) ∧
          ‖Z j L‖ ≤ 1/201 ∧
          (∀ q, mass j (word (V j L) q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
          (∀ q, Tendsto (fun N => mass j
            (word (finiteWindowOrdinaryAsPlaneWords (v L hL N j)) q - word (V j L) q)) atTop (𝓝 0)) ∧
          (0 < j → Z (j+1) L = -(∑' p, finiteWindowGroupedKineticPlaneRead D (Z j L) j (V j L) p) /
            ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
            ∀ p, ‖finiteWindowGroupedKineticPlaneRead D (Z j L) j (V j L) p‖ₑ ≤ E j p)) ∧
        ∀ j, ∀ᶠ L : ℝ in atTop, ∃ v' : ∀ q : SectorWord 0, VM q.1 0,
          StagedOrdinaryGroupedPlaneStep D (Z j L) (1+Z (j+1) L) j (V j L)
            (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (Z j L)
              (1+Z (j+1) L) j (V j L) l p) - finiteWindowKineticContacts (Z (j+1) L) 0 l) v' ∧
          ∀ q : SelectedScalarInputWord, word (finiteWindowOrdinaryAsPlaneWords v') q = word (V (j+1) L) q := by
  classical
  obtain ⟨κ,κ',hκ,hκmax',H⟩ := selectedStagedPreparedWordCutoffLimits_of_flatBeta_withFixedSpatialExponent
    P D₀ κmax hκmax Cflat rFlat hCflat hrFlat hFlat
  refine ⟨κ,hκ,hκmax',?_⟩
  intro degreeFloor activityCap hActivityCap
  obtain ⟨ρ,Alinear,K,d,A,_,hd,hA,_,hFloor,H⟩ := H degreeFloor activityCap hActivityCap
  refine ⟨d,A,hd,hA,hFloor,?_⟩
  intro i g hg hgPos D w Z word mass
  obtain ⟨M,E,v,hM,hME,hSeed,hDepth,hEdges⟩ := H i g hg hgPos
  let wordAt (j : ℕ) (L : ℝ) (hL : 0 < L) (N : ℕ) :=
    finiteWindowOrdinaryAsPlaneWords (v L hL N j)
  let Good (j : ℕ) (L : ℝ) (Y : SelectedPlaneWords) :=
    ∀ hL : 0 < L,
      Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 (Z j L)) ∧
      ‖Z j L‖ ≤ 1/201 ∧
      (∀ q, mass j (word Y q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
      (∀ q, Tendsto (fun N => mass j (word (wordAt j L hL N) q - word Y q)) atTop (𝓝 0)) ∧
      (0 < j → Z (j+1) L = -(∑' p, finiteWindowGroupedKineticPlaneRead D (Z j L) j Y p) /
        ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
        ∀ p, ‖finiteWindowGroupedKineticPlaneRead D (Z j L) j Y p‖ₑ ≤ E j p)
  let V (j : ℕ) (L : ℝ) := if h : ∃ Y, Good j L Y then h.choose else 0
  have hZ (j : ℕ) (L : ℝ) (hL : 0 < L) (z₀ : ℂ)
      (hz : Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 z₀)) : Z j L = z₀ := by
    simp only [Z,dif_pos hL,hz.limUnder_eq]
  have hGood (j : ℕ) : ∀ᶠ L : ℝ in atTop, Good j L (V j L) := by
    filter_upwards [hDepth j,eventually_gt_atTop (0 : ℝ)] with L hL hpos
    obtain ⟨Y,z₀,z₁,hz,hZ₁,hzNorm,_,hSize,hDiff,hRead⟩ := hL hpos
    have h₀ := hZ j L hpos z₀ hz
    have h₁ := hZ (j+1) L hpos z₁ hZ₁
    have h : ∃ Y, Good j L Y := ⟨Y,fun hpos' => by
      rw [h₀,h₁]
      exact ⟨hz,hzNorm,hSize,hDiff,hRead⟩⟩
    simpa only [V,dif_pos h] using h.choose_spec
  refine ⟨M,E,v,V,hM,fun j => ⟨(hME j).1,(hME j).2.2⟩,?_,hGood,?_⟩
  · filter_upwards [hSeed] with L hL
    exact fun hpos => (hL hpos).mono fun _ h => ⟨h.1,κ',ρ,Alinear,K,h.2⟩
  · intro j
    filter_upwards [hEdges j,hGood j,hGood (j+1),eventually_gt_atTop (0 : ℝ)]
      with L hEdge hV hV' hL
    obtain ⟨Y,v',z₀,z₁,hz,hZ',hDiff,hDiff',hStep⟩ := hEdge hL
    have he (q : SelectedScalarInputWord) : word Y q = word (V j L) q :=
      preparedOrdinaryWordLimit_eq_of_weightedVariation κ κ (stagedScale j) hκ.le hκ.le
        (wordAt j L hL) Y (V j L) q (hDiff q) ((hV hL).2.2.2.1 q)
    have hStep' := StagedOrdinaryGroupedPlaneStep.congr_words D z₀ z₁ j Y (V j L) he v' hStep
    refine ⟨v',?_,?_⟩
    · rw [hZ j L hL z₀ hz,hZ (j+1) L hL z₁ hZ']
      exact hStep'
    · intro q
      exact preparedOrdinaryWordLimit_eq_of_weightedVariation κ κ (stagedScale (j+1)) hκ.le hκ.le
        (wordAt (j+1) L hL) (finiteWindowOrdinaryAsPlaneWords v') (V (j+1) L) q
        (hDiff' q) ((hV' hL).2.2.2.1 q)

/-- The cutoff recurrence with the common prepared word and kinetic prices. -/
theorem selectedStagedCutoffRecurrence_of_flatBeta_withFixedSpatialExponent
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax : ℝ) (hκmax : 0 < κmax)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ κmax ∧
    ∀ degreeFloor activityCap : ℝ, 0 < activityCap →
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ degreeFloor ≤ A ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d → 0 < |g| →
      let D := packet7C3SelectedChart P i
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let Z (j : ℕ) (L : ℝ) := if hL : 0 < L then limUnder atTop (fun N => zAt (w L hL N) g j) else 0
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
      ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
        (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
        (v : ∀ L : ℝ, 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
        (V : ℕ → ℝ → SelectedPlaneWords),
        (∀ j q, M j q < ⊤) ∧
        (∀ j, (∑' q, envelopeActivity A 1 j (M j) q) ≤ ENNReal.ofReal activityCap ∧ (∑' p, E j p) < ⊤) ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v L hL N 0)) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 (Z j L)) ∧
          ‖Z j L‖ ≤ 1/201 ∧
          (∀ q, mass j (word (V j L) q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
          (∀ q, Tendsto (fun N => mass j
            (word (finiteWindowOrdinaryAsPlaneWords (v L hL N j)) q - word (V j L) q)) atTop (𝓝 0)) ∧
          (0 < j → Z (j+1) L = -(∑' p, finiteWindowGroupedKineticPlaneRead D (Z j L) j (V j L) p) /
            ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
            ∀ p, ‖finiteWindowGroupedKineticPlaneRead D (Z j L) j (V j L) p‖ₑ ≤ E j p)) ∧
        ∀ j, ∀ᶠ L : ℝ in atTop, ∃ v' : ∀ q : SectorWord 0, VM q.1 0,
          StagedOrdinaryGroupedPlaneStep D (Z j L) (1+Z (j+1) L) j (V j L)
            (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (Z j L)
              (1+Z (j+1) L) j (V j L) l p) - finiteWindowKineticContacts (Z (j+1) L) 0 l) v' ∧
          ∀ q : SelectedScalarInputWord, word (finiteWindowOrdinaryAsPlaneWords v') q = word (V (j+1) L) q := by
  obtain ⟨κ,hκ,hκcap,H⟩ :=
    selectedStagedCutoffRecurrence_of_flatBeta_withFixedSpatialExponent_and_groupedBudget P D₀ κmax hκmax Cflat rFlat hCflat hrFlat hFlat
  refine ⟨κ,hκ,hκcap,?_⟩
  intro degreeFloor activityCap hActivityCap
  obtain ⟨d,A,hd,hA,hFloor,H⟩ := H degreeFloor activityCap hActivityCap
  refine ⟨d,A,hd,hA,hFloor,?_⟩
  intro i g hg hgPos D w Z word mass
  obtain ⟨M,E,v,V,hM,hME,hSeed,hRows,hEdge⟩ := H i g hg hgPos
  exact ⟨M,E,v,V,hM,hME,hSeed.mono fun _ hL hpos => (hL hpos).mono fun _ h => h.1,hRows,hEdge⟩

/-- One family of fixed-period cutoff-free words carries the signed kinetic
read and the outgoing grouped Taylor fibres at every fixed depth. -/
theorem selectedStagedCutoffRecurrence_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax degreeFloor activityCap : ℝ) (hκmax : 0 < κmax) (hActivityCap : 0 < activityCap)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ d A : ℝ, 0 < κ ∧ κ ≤ κmax ∧ 0 < d ∧ 0 < A ∧ degreeFloor ≤ A ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d → 0 < |g| →
      let D := packet7C3SelectedChart P i
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let Z (j : ℕ) (L : ℝ) := if hL : 0 < L then limUnder atTop (fun N => zAt (w L hL N) g j) else 0
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
      ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
        (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
        (v : ∀ L : ℝ, 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
        (V : ℕ → ℝ → SelectedPlaneWords),
        (∀ j q, M j q < ⊤) ∧
        (∀ j, (∑' q, envelopeActivity A 1 j (M j) q) ≤ ENNReal.ofReal activityCap ∧ (∑' p, E j p) < ⊤) ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v L hL N 0)) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 (Z j L)) ∧
          ‖Z j L‖ ≤ 1/201 ∧
          (∀ q, mass j (word (V j L) q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
          (∀ q, Tendsto (fun N => mass j
            (word (finiteWindowOrdinaryAsPlaneWords (v L hL N j)) q - word (V j L) q)) atTop (𝓝 0)) ∧
          (0 < j → Z (j+1) L = -(∑' p, finiteWindowGroupedKineticPlaneRead D (Z j L) j (V j L) p) /
            ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
            ∀ p, ‖finiteWindowGroupedKineticPlaneRead D (Z j L) j (V j L) p‖ₑ ≤ E j p)) ∧
        ∀ j, ∀ᶠ L : ℝ in atTop, ∃ v' : ∀ q : SectorWord 0, VM q.1 0,
          StagedOrdinaryGroupedPlaneStep D (Z j L) (1+Z (j+1) L) j (V j L)
            (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (Z j L)
              (1+Z (j+1) L) j (V j L) l p) - finiteWindowKineticContacts (Z (j+1) L) 0 l) v' ∧
          ∀ q : SelectedScalarInputWord, word (finiteWindowOrdinaryAsPlaneWords v') q = word (V (j+1) L) q := by
  obtain ⟨κ,hκ,hκmax',H⟩ := selectedStagedCutoffRecurrence_of_flatBeta_withFixedSpatialExponent
    P D₀ κmax hκmax Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨d,A,hd,hA,hFloor,h⟩ := H degreeFloor activityCap hActivityCap
  exact ⟨κ,d,A,hκ,hκmax',hd,hA,hFloor,h⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
