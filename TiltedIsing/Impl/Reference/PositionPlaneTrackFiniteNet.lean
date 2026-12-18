-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneShellFiniteNet
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Ordinary weighted finite nets at every guarded plane depth -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On a fixed prefix, net centers propagate from the actual seed to
the prepared plane track, with the prescribed ordinary contact list. -/
theorem selectedPositionPlaneTrack_finiteNet_of_seed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (κ κ' ρ : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ (w : ℤˣ) (K : Set ℂ) (seed : K → NativePositionWords base.2) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let Y (g : K) := nativePositionPlaneTrack base D g.val w 0 (seed g)
      let mass (j : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass ((labels j).degree m) κ ρ (R j) (R j) ((labels j).directions m)
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ (g : K) j, j ≤ N → ‖nativeStepRatio D g.val j‖ ≤ 1/201) →
      (∀ j < N, ∃ B : ℝ, ∀ (g : K) l, ‖nativePositionPrescribedContacts D g.val w (j+1) 0 l‖ ≤ B) →
      (∀ (g : K) j, j < N → mass j 0 (Y g j 0) ≤ ENNReal.ofReal (1/(4*θ))) →
      (∀ (g : K) j, j < N → mass j 1 (Y g j 1) < ⊤) →
      (∀ (g : K) j, j < N → ∀ m l,
        (∫⁻ x, referencePlanar_steinerWeight κ' (R j • x) ∂(Y g j m l).variation) < ⊤) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q,
        mass 0 0 (seed g 0 - seed q 0) ≤ ε) →
      ∀ j ≤ N, ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q,
        mass j 0 (Y g j 0 - Y q j 0) ≤ ε := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneOrdinaryShell_finiteNet_of_input P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i base κ κ' ρ hκ hReserve hCap hDegree w K seed N D labels R Y mass
    hDirs hRatio hContact hMass hMarked hSpatial hSeed j
  induction j with
  | zero => exact fun _ => hSeed
  | succ j ih =>
    intro hN
    have hj : j < N := hN
    let a (g : K) := nativePositionPrescribedContacts D g.val w (j+1)
    let U (g : K) : NativePositionPlaneWords (labels j) κ ρ (R j) := fun m =>
      ⟨Y g j m, Fin.cases (motive := fun m => mass j m (Y g j m) < ⊤)
        ((hMass g j hj).trans_lt ENNReal.ofReal_lt_top)
        (fun k => by have hk : k = 0 := Fin.eq_zero k; subst k; exact hMarked g j hj) m⟩
    have hz (g : K) : ‖nativeStepRatio D g.val j‖ ≤ 1/2 ∧ nativeDivisor D g.val (j+1) ≠ 0 ∧
        ‖(nativeDivisor D g.val j)⁻¹‖ ≤ 17/16 ∧ ‖(nativeDivisor D g.val (j+1))⁻¹‖ ≤ 201/200 := by
      have hIn := hRatio g j hj.le
      have hOut := hRatio g (j+1) hN
      refine ⟨hIn.trans (by norm_num), ?_, (nativeDivisor_inv_norm_le_of_smallStepRatio D g.val j hIn).trans
        (by norm_num), nativeDivisor_inv_norm_le_of_smallStepRatio D g.val (j+1) hOut⟩
      intro hzero
      rw [nativeDivisor_eq_one_add_stepRatio] at hzero
      have he : nativeStepRatio D g.val (j+1) = -1 := by linear_combination hzero
      rw [he, norm_neg, norm_one] at hOut
      norm_num at hOut
    let parameter (g : K) : ℂ × ℂ × (NativePositionLocalLabel 0 → ℂ) :=
      (nativeStepRatio D g.val j, (nativeDivisor D g.val (j+1))⁻¹, a g 0)
    obtain ⟨B, hB⟩ := hContact j hj
    have hParams : TotallyBounded (range parameter) := by
      let b₀ : ℝ := max 2 B
      have hb : 0 ≤ b₀ := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left ..)
      refine (isCompact_closedBall (0 : ℂ × ℂ × (NativePositionLocalLabel 0 → ℂ)) b₀).totallyBounded.subset ?_
      rintro z ⟨g, rfl⟩
      rw [mem_closedBall]
      change max (dist (nativeStepRatio D g.val j) 0)
        (max (dist ((nativeDivisor D g.val (j+1))⁻¹) 0) (dist (a g 0) 0)) ≤ b₀
      simp only [dist_zero_right, max_le_iff]
      refine ⟨(hz g).1.trans ((by norm_num : (1/2 : ℝ) ≤ 2).trans (le_max_left ..)),
        (hz g).2.2.2.trans ((by norm_num : (201/200 : ℝ) ≤ 2).trans (le_max_left ..)), ?_⟩
      rw [← dist_zero_right, dist_pi_le_iff hb]
      intro l
      simpa only [Pi.zero_apply, dist_zero_right] using (hB g l).trans (le_max_right 2 B)
    have hNext := hStep i j (labels j) κ κ' ρ hκ hReserve hCap hDegree K U a
      (nativePositionTrackLabels_directions_length_le_two base hDirs j) hz
      (fun g => hSpatial g j hj) (fun g => hMass g j hj) hParams (ih hj.le)
    have hR : R (j+1) = R j / 2 := by
      simp [R, pow_succ, div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹]
    intro ε hε
    obtain ⟨Q, hQ⟩ := hNext ε hε
    refine ⟨Q, fun g => ?_⟩
    obtain ⟨q, hq, hNear⟩ := hQ g
    refine ⟨q, hq, ?_⟩
    have hU (z : K) : (fun m => (U z m).val) = Y z j := funext fun m => rfl
    simp only [mass, labels, hR, hU, Y, nativePositionPlaneTrack, nativePositionTrackLabels, Nat.zero_add,
      R, D, a] at hNear ⊢
    exact hNear

end TiltedIsing.Impl.Reference.Packet7R1
