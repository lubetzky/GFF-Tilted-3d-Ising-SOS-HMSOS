-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneShiftOrdinaryExtensions
public import TiltedIsing.Impl.Reference.PlanePrescribedTrackDilation
import TiltedIsing.Impl.Reference.PlaneTrackEmbeddingMass
import Mathlib.Tactic

/-! # Mass of the aligned ordinary prefix before a chronological cut -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The aligned shifted prefix has the ordinary mass of the original
plane track one depth later. The shift keeps the later ratio, divisor and
contact calendar, applied to the halved depth-one seed on the common labels. -/
theorem selectedPositionPlaneAlignedPrefix_ordinaryMass_eq_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : NativePositionWords base.2) (κ ρ : ℝ) (n : ℕ),
      let D := packet7C3SelectedChart P i
      let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
      let ordinary := nativePositionPlaneTrack base D g w 0 seed
      let cut := nativePositionTrackLabels base 1
      let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
        ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
      let U := nativePositionSumWords (0 : NativePositionWords base.2) (ordinary 1)
      let shifted (k : ℕ) := (nativeStepRatio D g (k+1), nativeDivisor D g (k+2),
        nativePositionPrescribedContacts D g w (k+2))
      let L := (nativePositionTrackLabels common n).2
      let B := (nativePositionTrackLabels base (n+1)).2
      0 < κ → κ ≤ κ₀ → 0 < ρ →
      (∀ k ≤ n+1, ‖nativeStepRatio D g k‖ ≤ 1/4) →
      (∀ m l p, (base.2.directions m l p).length ≤ 2) →
      (∀ k ≤ n, ∀ m : Fin 2,
        let A := (nativePositionTrackLabels base (k+1)).2
        nativeJetPlaneFamilyMass (A.degree m) κ ρ (R (k+1)) (R (k+1)) (A.directions m)
          (ordinary (k+1) m) < ⊤) →
      nativeJetPlaneFamilyMass (L.degree 0) κ ρ (R n) (R n) (L.directions 0)
        (nativePositionPlanePrescribedTrack common D 0
          (nativePositionPlaneWords_half common.2 U) shifted n 0) =
      nativeJetPlaneFamilyMass (B.degree 0) κ ρ (R (n+1)) (R (n+1)) (B.directions 0)
        (ordinary (n+1) 0) := by
  obtain ⟨κ₀, hκ₀, hDilation⟩ := selectedPositionPlaneTrack_half_eq_prescribed_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g w base seed κ ρ n D R ordinary cut common U shifted L B hκ hcap hρ hz hDirs hMass
  let V := nativePositionPlaneTrack common D g w 1 U
  have hExt (k : ℕ) : NativePositionWordExtension (ordinary (k+1)) (V k) := by
    have hCut := nativePositionPlaneTrack_restart_one base D g w seed k
    have hExt := (nativePositionPlaneShiftOrdinaryExtensions base D g w seed k).2
    let carrier := Σ A : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords A.2
    let extend (p : carrier) := NativePositionWordExtension p.2 (V k)
    let native (j : ℕ) : carrier := ⟨nativePositionTrackLabels base j, ordinary j⟩
    have hIndex : native (1+k) = native (k+1) := congrArg native (Nat.add_comm 1 k)
    exact cast (congrArg extend (hCut.trans hIndex)) hExt
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hHalf (k : ℕ) : R k / 2 = R (k+1) := by
    simp [R, pow_succ, div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹]
  have hCommonDirs : ∀ m l p, (common.2.directions m l p).length ≤ 2 := by
    intro m l p
    cases l with
    | inl l => exact hDirs m l p
    | inr l => exact nativePositionTrackLabels_directions_length_le_two base hDirs 1 m l p
  have hWin (k : ℕ) (hk : k < n) (m : Fin 2) (l : (nativePositionTrackLabels common k).1 m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R (k+1) • x) ∂(V k m l).variation) < ⊤ := by
    apply nativePositionPlane_integral_lt_top_of_mass _ κ ρ (R (k+1)) hρ (hR _) m (V k)
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact ((hExt k).familyMass_eq m κ ρ (R (k+1)) (R (k+1))).trans_lt
      (hMass k hk.le m)
  have hAligned := hDilation i g w common U n κ hκ.le hcap
    (fun k hk => hz k (hk.trans (Nat.le_succ n))) hCommonDirs hWin
  change nativePositionPlaneWords_half L (V n) =
    nativePositionPlanePrescribedTrack common D 0 (nativePositionPlaneWords_half common.2 U)
      shifted n at hAligned
  rw [← hAligned, nativePositionPlaneWords_half_familyMass L (V n) 0 κ ρ (R n) hρ.le (hR n), hHalf]
  exact (hExt n).familyMass_eq 0 κ ρ (R (n+1)) (R (n+1))

end TiltedIsing.Impl.Reference.Packet7R1
