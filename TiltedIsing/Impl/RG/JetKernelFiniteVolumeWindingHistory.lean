-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingPropagation
import Mathlib.Tactic

/-! # Winding errors in the finite normalized history

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The finite shell acts on the previous finite-volume
error and produces a new defect on the planar comparison input.
-/

public section
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Compare each finite class with a chosen reference partition at that scale.
The first term is the change of the finite shell when its input is replaced.
The second term is the defect of the finite shell on the reference input.
Only the outer two readouts use the actual history and the reference output. -/
theorem finiteVolumeModeClassHistory_readout_error_le
    {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (P ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : ℕ → Algebra d)
    (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra d)
    (Y : (k : ℕ) → FiniteVolumeModeClass (P k))
    (read : ℕ → Algebra d → E) (k : ℕ) :
    let X := finiteVolumeModeClassHistory P ξ ψ C A hA (Quotient.mk _ Z₀)
    let step := finiteVolumeModeClassStep (P k) (P (k + 1)) (ξ k) (ψ k) (C k) (A k) (hA k)
    let obs := fun j Q => read j (finiteVolumeModeClassPolynomial (P j)
      (finiteVolumeModeClassConnected (P j) Q))
    let actual := read (k + 1) (ExteriorAlgebra.map (P (k + 1))
      (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory C
        (fun j => (ξ j).comp (P j)) (fun j => (ψ j).comp (P j)) A Z₀ (k + 1))))
    ‖actual - obs (k + 1) (Y (k + 1))‖ ≤
      ‖obs (k + 1) (step (X k)) - obs (k + 1) (step (Y k))‖ +
      ‖obs (k + 1) (step (Y k)) - obs (k + 1) (Y (k + 1))‖ := by
  dsimp only
  have h := finiteVolumeModeClassHistory_connected_eq_actual P ξ ψ C A hA Z₀ (k + 1)
  have he := congrArg (fun Q => read (k + 1) (finiteVolumeModeClassPolynomial (P (k + 1)) Q)) h
  change _ = read (k + 1) (ExteriorAlgebra.map (P (k + 1))
    (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory C
      (fun j => (ξ j).comp (P j)) (fun j => (ψ j).comp (P j)) A Z₀ (k + 1)))) at he
  rw [← he]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The winding recurrence only needs shell estimates before the chosen
stopping point, with no assumptions on subsequent finite shells. -/
theorem finiteVolumeWinding_prefix_le_of_step
    (a b c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, ∀ (x e : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      ∀ j, 0 ≤ e j → (∀ k < j, x (k + 1) * Real.exp (Real.log 2) = x k) →
      e 0 ≤ B * Real.exp (-c * Real.sqrt (x 0)) →
      (∀ k < j, e (k + 1) ≤ Real.exp (b * Real.log 2) * e k +
        B * Real.exp (-c * Real.sqrt (x (k + 1)))) →
      a ≤ x j → e j ≤ B * C * Real.exp (-c' * Real.sqrt (x j)) := by
  obtain ⟨C, hC⟩ := finiteVolumeWinding_history_le_of_step a b c c' ha hc' hcc'
  refine ⟨C, ?_⟩
  intro x e B hB j hej hx hzero hstep hj
  let x' (k : ℕ) := if k ≤ j then x k else x j / (2 : ℝ) ^ (k - j)
  let e' (k : ℕ) := if k ≤ j then e k else 0
  have hx' (k : ℕ) : x' (k + 1) * Real.exp (Real.log 2) = x' k := by
    by_cases hk : k < j
    · simpa only [x', ite_eq_left (Nat.succ_le_of_lt hk), ite_eq_left hk.le] using hx k hk
    · have hjk : j ≤ k := Nat.le_of_not_gt hk
      have htail (l : ℕ) (hl : j ≤ l) : x' l = x j / (2 : ℝ) ^ (l - j) := by
        rcases eq_or_lt_of_le hl with rfl | hlt
        · simp [x']
        · simp [x', not_le.mpr hlt]
      rw [htail (k + 1) (by omega), htail k hjk, Real.exp_log (by norm_num),
        show k + 1 - j = (k - j) + 1 by omega, pow_succ]
      ring
  have he' (k : ℕ) : e' (k + 1) ≤ Real.exp (b * Real.log 2) * e' k +
      B * Real.exp (-c * Real.sqrt (x' (k + 1))) := by
    by_cases hk : k < j
    · simpa only [e', x', ite_eq_left (Nat.succ_le_of_lt hk), ite_eq_left hk.le] using hstep k hk
    · rw [show e' (k + 1) = 0 by simp [e', show ¬ k + 1 ≤ j by omega]]
      by_cases hkj : k = j
      · subst k
        have he : 0 ≤ e' j := by simpa [e'] using hej
        positivity
      · rw [show e' k = 0 by simp [e', show ¬ k ≤ j by omega]]
        positivity
  simpa only [x', e', ite_eq_left le_rfl] using
    hC x' e' B hB hx' (by simpa [x', e'] using hzero) he' j (by simpa [x'] using hj)

/-- Propagate an initial winding bound through the actual normalized
history. The two one-shell estimates distinguish perturbing the input
of the finite integration from producing a new finite-size defect on
the comparison input. The hypotheses are required only before the
selected stopping point. -/
theorem finiteVolumeModeClassHistory_winding_le_of_step
    (a b c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ K : ℝ, ∀ {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
      (P ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
      (C : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : ℕ → Algebra d)
      (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra d)
      (Y : (k : ℕ) → FiniteVolumeModeClass (P k))
      (read : ℕ → Algebra d → E) (x : ℕ → ℝ) (B : ℝ) (j : ℕ),
      0 ≤ B → a ≤ x j →
      (∀ k < j, x (k + 1) * Real.exp (Real.log 2) = x k) →
      let X := finiteVolumeModeClassHistory P ξ ψ C A hA (Quotient.mk _ Z₀)
      let obs := fun k Q => read k (finiteVolumeModeClassPolynomial (P k)
        (finiteVolumeModeClassConnected (P k) Q))
      let actual := fun k => read k (ExteriorAlgebra.map (P k)
        (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory C
          (fun l => (ξ l).comp (P l)) (fun l => (ψ l).comp (P l)) A Z₀ k)))
      let step := fun k => finiteVolumeModeClassStep (P k) (P (k + 1)) (ξ k) (ψ k)
        (C k) (A k) (hA k)
      ‖actual 0 - obs 0 (Y 0)‖ ≤ B * Real.exp (-c * Real.sqrt (x 0)) →
      (∀ k < j, ‖obs (k + 1) (step k (X k)) - obs (k + 1) (step k (Y k))‖ ≤
        Real.exp (b * Real.log 2) * ‖actual k - obs k (Y k)‖) →
      (∀ k < j, ‖obs (k + 1) (step k (Y k)) - obs (k + 1) (Y (k + 1))‖ ≤
        B * Real.exp (-c * Real.sqrt (x (k + 1)))) →
      ‖actual j - obs j (Y j)‖ ≤ B * K * Real.exp (-c' * Real.sqrt (x j)) := by
  obtain ⟨K, hK⟩ := finiteVolumeWinding_prefix_le_of_step a b c c' ha hc' hcc'
  refine ⟨K, ?_⟩
  intro d E inst P ξ ψ C A hA Z₀ Y read x B j hB hj hx X obs actual step h₀ hinput hdefect
  refine hK x (fun k => ‖actual k - obs k (Y k)‖) B hB j (norm_nonneg _) hx h₀ ?_ hj
  intro k hk
  exact (finiteVolumeModeClassHistory_readout_error_le P ξ ψ C A hA Z₀ Y read k).trans
    (add_le_add (hinput k hk) (hdefect k hk))

end TiltedIsing.Impl.RG
