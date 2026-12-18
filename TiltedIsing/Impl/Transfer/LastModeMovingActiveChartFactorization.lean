-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingActiveChartHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import Mathlib.Tactic

/-! # Vacuum factors of active representatives of the stopped history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

/-- The unnormalized shell prefix on its active fields is the sampled chart
times the bare vacuum and the accumulated connected vacuum increments
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_unmarkedShellHistory_eq_of_activeSteps {d : ℕ}
    (S : ℕ → Finset (Fin d)) (g : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (A : ℕ → Algebra d) (X : Algebra d)
    (Y : ℕ → Algebra d) (bareLog : ℂ) (vac : ℕ → ℂ) (J : ℕ)
    (hS : ∀ j < J, S (j + 1) ⊆ S j)
    (hg : ∀ j < J, ∀ i, i ∉ S j → g j i = 0) :
    let P j := finiteVolumeActiveModeProjection (S j)
    let E j := ExteriorAlgebra.map (P j)
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    E 0 X = Complex.exp bareLog • E 0 (Y 0) →
    (∀ j < J,
      finiteVolumeShellMoment (C j) LinearMap.id (t j • P (j + 1))
        (E j (Y j * IsNilpotent.exp (A j))) =
        Complex.exp (vac j) • E (j + 1) (Y (j + 1))) →
    ∀ j ≤ J, E j (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X j) =
      Complex.exp (bareLog + ∑ k ∈ Finset.range j, vac k) • E j (Y j) := by
  intro P E C f hstart hstep
  let U := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X
  let L (j : ℕ) := bareLog + ∑ k ∈ Finset.range j, vac k
  intro j hj
  induction j with
  | zero => simpa only [U, witnessUnnormalizedShellHistory, L, Finset.range_zero,
      Finset.sum_empty, add_zero] using hstart
  | succ j ih =>
    have hj' := Nat.lt_of_succ_le hj
    change E (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
        (U j * IsNilpotent.exp (A j))) = Complex.exp (L (j + 1)) • E (j + 1) (Y (j + 1))
    rw [show E (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
        (U j * IsNilpotent.exp (A j))) =
        finiteVolumeShellMoment (C j) LinearMap.id (t j • P (j + 1))
          (E j (U j * IsNilpotent.exp (A j))) from
      projectedShellMoment_eq_of_subset _ _ (hS j hj') _ (hg j hj') _ _]
    rw [map_mul, ih hj'.le, smul_mul_assoc, ← map_mul]
    have hlinear (a : ℂ) (Z : Algebra d) :
        finiteVolumeShellMoment (C j) LinearMap.id (t j • P (j + 1)) (a • Z) =
          a • finiteVolumeShellMoment (C j) LinearMap.id (t j • P (j + 1)) Z := by
      simp only [finiteVolumeShellMoment, map_smul]
    rw [hlinear, hstep j hj', smul_smul]
    have hL : L (j + 1) = L j + vac j := by
      dsimp only [L]
      rw [Finset.sum_range_succ, add_assoc]
    rw [hL, Complex.exp_add (L j) (vac j)]

/-- At each scale the normalized chart may be replaced by any
representative with the same active-field readout. The accumulated
vacuum factors and the final selected polynomial of the
unnormalized history are then those of these same representatives
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedShellHistory_factorization_of_activeSteps {d n : ℕ}
    (S : ℕ → Finset (Fin d)) (g : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (v : Fin d → ℂ) (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace n)
    (A : ℕ → Algebra d) (X : Algebra d)
    (Y : ℕ → Algebra d) (vac : ℕ → ℂ) (J : ℕ)
    (hS : ∀ j < J, S (j + 1) ⊆ S j)
    (hg : ∀ j < J, ∀ i, i ∉ S j → g j i = 0)
    (hv : ∀ i, i ∉ S J → v i = 0)
    (hψ : ψ.comp (finiteVolumeActiveModeProjection (S J)) = ψ) :
    let P j := finiteVolumeActiveModeProjection (S j)
    let E j := ExteriorAlgebra.map (P j)
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    E 0 X = E 0 (Y 0) →
    (∀ j < J,
      finiteVolumeShellMoment (C j) LinearMap.id (t j • P (j + 1))
        (E j (Y j * IsNilpotent.exp (A j))) =
        Complex.exp (vac j) • E (j + 1) (Y (j + 1))) →
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X J) =
      Complex.exp (∑ j ∈ Finset.range J, vac j) •
        finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ (Y J) := by
  intro P E C f hstart hstep
  let U := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X
  let L (j : ℕ) := ∑ k ∈ Finset.range j, vac k
  have hprefix : E J (U J) = Complex.exp (L J) • E J (Y J) := by
    have h := lastMode_unmarkedShellHistory_eq_of_activeSteps S g t A X Y 0 vac J hS hg
      (by simpa only [Complex.exp_zero, one_smul] using hstart) hstep J le_rfl
    simpa only [zero_add] using h
  have hfinal : E J (U J) = E J (Complex.exp (L J) • Y J) := by
    rw [map_smul, hprefix]
  have heq := lastMode_selectedShellHistory_eq_of_activeChartReadouts
    (fun _ => S J) (fun _ => v) (fun _ => 1) v ψ (fun _ => 0) (fun _ => 0)
    (U J) (Complex.exp (L J) • Y J) 0
    (fun j hj => (Nat.not_lt_zero j hj).elim) (fun j hj => (Nat.not_lt_zero j hj).elim)
    hv hψ (fun j hj => (Nat.not_lt_zero j hj).elim) (fun j hj => (Nat.not_lt_zero j hj).elim)
    (fun j hj => (Nat.not_lt_zero j hj).elim) hfinal
  simpa only [witnessUnnormalizedShellHistory, finiteVolumeShellMoment, map_smul] using heq

end TiltedIsing.Impl.Transfer
