-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSupportBounds
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatSelection

/-! # Common Gram factors for an ordered moving ultraviolet tuple

The same white factor applies across every pair of inputs. The black
factor pays the selected column, including the identity columns of
thin inputs and free sources (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Dimers
open scoped InnerProductSpace

/-- Select the moving Gram factors jointly over all input occurrences.
The interior gain and the residual bound hold at each selected column. -/
theorem torusFirstTrees_movingTupleGram_of_class
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights) (u : ℝ) (hu : 0 < u) :
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let E := EuclideanSpace ℂ (AddChar Q ℂ)
    let mf := movingFastCovarianceSymbol (sourceFastSetup F p)
    let A v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T K.weights y)
    let G := torusFirstTreesSelectedCovariance A (torusFirstTreesMovingPatchCovariance ST y mf)
    ∃ W B : FirstTreePatchLabel n → WithLp 2 (E × E),
      (∀ x z : FirstTreePatchLabel n, G ((firstTreePatchEnum n).symm x.1)
        ((firstTreePatchEnum n).symm z.1) = ⟪W x, B z⟫_ℂ) ∧
      (∀ x, ‖W x‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
      (∀ z : FirstTreePatchLabel n, (S z.1.1).IsWhiteInterior z.1.2 → ‖B z‖ ≤ 1) ∧
      (∀ z : FirstTreePatchLabel n, ¬ (S z.1.1).IsWhiteInterior z.1.2 →
        ‖B z‖ ≤ 3 * (C.rowMass / u)) ∧
      ∀ z : FirstTreePatchLabel n, (S z.1.1).patch z.1.2 = none →
        ‖B z‖ ≤ C.rowMass / u := by
  classical
  intro ST Q E mf A G
  let M := torusFirstStepModeQuotientEquiv T
  let base := QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
    (torusFirstStepModeCoordinates (honeycombOffset 2))
  let mi := fun k => 1 - (physicalDispersionCutoff (sourceFastSetup F p) k : ℂ)
  obtain ⟨W, O, I, ho, hi, hW', hI, hO⟩ := torusFirstTrees_movingCorrectGram_of_class T y F K p hfast u hu
  let white (x : FirstTreePatchLabel n) := M ((ST x.1.1).white x.1.2).val.1
  let black (v : V) (j : Fin (n v)) := M ((ST v).black j).val.1
  let B (z : FirstTreePatchLabel n) := if (S z.1.1).IsWhiteInterior z.1.2 then I (white z - base)
    else ∑ j, A z.1.1 j z.1.2 • O (black z.1.1 j)
  refine ⟨fun x => W (white x), B, ?_, fun _ => hW' _, ?_, ?_, ?_⟩
  · intro x z
    have heq : G ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm z.1) =
        ∑ j, A z.1.1 j z.1.2 * (torusFirstStepModeGauge y *
          torusFirstStepMovingPeriodicRow T y mf (white x - black z.1.1 j)) := by
      simpa only [G, white, black, torusFirstTreesMovingPhysicalFastRow, map_sub]
        using torusFirstTrees_movingSelectedCovariance_apply ST K.weights y mf x.1 z.1
    rw [heq]
    by_cases hz : (S z.1.1).IsWhiteInterior z.1.2
    · rw [show B z = I (white z - base) from ite_eq_left hz]
      obtain ⟨hp, hslots⟩ := torusFirstTrees_movingFatSelection_interior T (a z.1.1) (b z.1.1)
        (P z.1.1) (S z.1.1) (hB z.1.1) (hW z.1.1) z.1.2 hz
      have h := torusFirstTrees_movingFatPatchColumn_eq (ST z.1.1) K.weights y hy₀ hy₁ hy₂
        z.1.2 hp hslots mf (white x)
      rw [← hmu, torusFirstStep_movingInteriorFastRow_eq T y F p] at h
      have hshift : white x - white z + base = white x - (white z - base) := by abel
      exact h.trans ((congrArg (torusFirstStepMovingPeriodicRow T y mi) hshift).trans (hi _ _))
    · rw [show B z = ∑ j, A z.1.1 j z.1.2 • O (black z.1.1 j) from ite_eq_right hz]
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_smul_right, ho]
  · intro z hz
    rw [show B z = I (white z - base) from ite_eq_left hz]
    exact hI _
  · intro z hz
    rw [show B z = ∑ j, A z.1.1 j z.1.2 • O (black z.1.1 j) from ite_eq_right hz]
    have hy (i : Fin 3) : ‖y i‖ = 1 := by
      fin_cases i
      · simp [hy₀]
      · exact hy₁
      · exact hy₂
    exact torusFirstTrees_fatPatchColumn_norm_le (ST z.1.1) K.weights y hy
      (fun j => O (black z.1.1 j)) (C.rowMass / u)
      (div_nonneg C.rowMass_pos.le hu.le) (fun j => hO _) z.1.2

  · intro z hz
    have hnot (h : (S z.1.1).IsWhiteInterior z.1.2) : False := by
      have hp := (torusFirstTrees_movingFatSelection_interior T (a z.1.1) (b z.1.1)
        (P z.1.1) (S z.1.1) (hB z.1.1) (hW z.1.1) z.1.2 h).1
      exact hp hz
    rw [show B z = ∑ j, A z.1.1 j z.1.2 • O (black z.1.1 j) from ite_eq_right hnot]
    rw [Finset.sum_eq_single z.1.2]
    · have hz' : (ST z.1.1).patch z.1.2 = none := hz
      simpa [A, rgTorusPatchMatrix, hz'] using hO (black z.1.1 z.1.2)
    · intro j _ hj
      by_cases hp : (ST z.1.1).patch j = none
      · simp [A, rgTorusPatchMatrix, hp, hj]
      · have hz' : (ST z.1.1).patch z.1.2 = none := hz
        simp [A, rgTorusPatchMatrix, hp, Ne.symm hp, hz']
    · simp

end TiltedIsing.Impl.RG
