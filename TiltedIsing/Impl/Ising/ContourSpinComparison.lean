-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourGasEventComparison
public import TiltedIsing.Impl.Ising.MatchingSectorContours
import Mathlib.Tactic

/-! # Switching for the spins determined by contour fillings

The actual spin observables in the proof of Proposition 6.25 [`prop:ising-contour-kernel`] depend on the fillings,
not only on contour plaquettes. Common reference spins are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Tetris
open MatchingCylinder
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The hard-core gas of the infinite-cylinder contour supports. -/
def cylinderContourGas (L : AddSubgroup Cube) (height : CubeClass L → ℝ) : ContourGasCarrier where
  Carrier := Contour L height
  compatible := fun γ δ => ¬ Incompatible γ δ
  compatible_symm := by
    intro γ δ h hi
    apply h
    obtain ⟨q, hq, p, hp, hnear⟩ := hi
    refine ⟨p, hp, q, hq, ?_⟩
    rcases hnear with he | he
    · exact Or.inl he.symm
    · exact Or.inr he.symm

/-- The types whose fillings meet the observation window (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourWindowTypes {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (A : Finset (CubeClass L)) : Set (Contour L height) :=
  {γ | ∃ v ∈ A, filling γ v = true}

/-- XOR of the common reference spin with the parity of containing fillings
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourWindowSpins {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L))
    (X : Finset (Contour L height)) : A → Bool :=
  fun v => xor (reference v.val) (decide ((X.filter fun γ => filling γ v.val = true).card % 2 = 1))

/-- The source spin-window event as an event on contour families. -/
def contourSpinEvent {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L))
    (E : Set (A → Bool)) : Set (Finset (Contour L height)) :=
  {X | contourWindowSpins reference A X ∈ E}

/-- Window spins depend only on contour types whose fillings meet the window. -/
theorem contourWindowSpins_local {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L))
    (X Y : Finset (Contour L height))
    (heq : (X : Set (Contour L height)) ∩ contourWindowTypes A =
      (Y : Set (Contour L height)) ∩ contourWindowTypes A) :
    contourWindowSpins reference A X = contourWindowSpins reference A Y := by
  funext v
  have hfilter : (X.filter fun γ => filling γ v.val = true) =
      (Y.filter fun γ => filling γ v.val = true) := by
    ext γ
    by_cases hfill : filling γ v.val = true
    · have htype : γ ∈ contourWindowTypes A := ⟨v.val, v.property, hfill⟩
      have h := Set.ext_iff.mp heq γ
      simpa only [Set.mem_inter_iff, htype, and_true, Finset.mem_coe,
        Finset.mem_filter, hfill] using h
    · simp [hfill]
  simp only [contourWindowSpins, hfilter]

/-- Total variation of the actual spin laws on a finite window, expressed
as the supremum of differences of event probabilities (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourWindowTV {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {z : Contour L height → NNReal} {C C' : Set (Contour L height)}
    (π : ContourGas.Law (G := cylinderContourGas L height) z C)
    (ρ : ContourGas.Law (G := cylinderContourGas L height) z C')
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L)) : ℝ :=
  sSup (Set.range fun E : Set (A → Bool) =>
    |ContourGas.expectation π (ContourGas.eventObservable (contourSpinEvent reference A E)) -
      ContourGas.expectation ρ (ContourGas.eventObservable (contourSpinEvent reference A E))|)

/-- The total-variation comparison of the proof of Proposition 6.25 [`prop:ising-contour-kernel`] on actual contour
fillings with common reference spins, and paths inside the sampled union. -/
theorem contourWindowTV_le_unionComponent {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} {z : Contour L height → NNReal}
    {C C' : Set (Contour L height)} (hC : C' ⊆ C)
    (π : ContourGas.Law (G := cylinderContourGas L height) z C)
    (ρ : ContourGas.Law (G := cylinderContourGas L height) z C')
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L)) :
    contourWindowTV π ρ reference A ≤
      ∑' p : ContourGas.GasAllowedPair (G := cylinderContourGas L height) C C',
        if ContourGas.removedComponentEvent (G := cylinderContourGas L height)
          C C' (contourWindowTypes A) p then
          ContourGas.pairProbability π ρ p else 0 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E, rfl⟩
  have hobs : ContourGas.ObservableOn (G := cylinderContourGas L height)
      (contourWindowTypes A) (ContourGas.eventObservable (contourSpinEvent reference A E)) := by
    intro X Y hXY
    have h := contourWindowSpins_local reference A X Y hXY
    change (if contourWindowSpins reference A X ∈ E then (1 : ℝ) else 0) =
      (if contourWindowSpins reference A Y ∈ E then (1 : ℝ) else 0)
    rw [h]
  have hh := ContourGas.eventDifference_le_exceptionalProbability π ρ
    (contourWindowTypes A) (contourSpinEvent reference A E) hobs
  apply hh.trans_eq
  apply tsum_congr
  intro p
  have heq := ContourGas.exceptional_iff_removedComponent
    (G := cylinderContourGas L height) hC (contourWindowTypes A) p
  by_cases he : ContourGas.gasSwitchExceptional (G := cylinderContourGas L height) (contourWindowTypes A) p
  · rw [if_pos he, if_pos (heq.mp he)]
  · rw [if_neg he, if_neg (heq.not.mp he)]

end
end TiltedIsing.Impl.Ising
end
