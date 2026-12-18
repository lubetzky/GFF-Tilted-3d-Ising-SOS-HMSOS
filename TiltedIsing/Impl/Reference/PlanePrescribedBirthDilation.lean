-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedShellDilation
public import TiltedIsing.Impl.Reference.PlaneBirthSeedDilation
import Mathlib.Tactic

/-! # Earlier position units for a later centered birth column -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The later birth recursion, with its actual signed ordinary inputs
supplied at their physical scales, can be run one shell earlier after
halving the ordinary inputs and shifting the incoming-ratio schedule.
The centered source atom retains its scalar amplitude. -/
theorem selectedPositionPlaneBirthTrackOn_half_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (z : ℕ → ℂ)
      (χ : Bool) (t n : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (U : ∀ k, NativePositionWords (L k).2) (a : ℂ),
        let D := packet7C3SelectedChart P i
        let later := nativePositionPlaneBirthLabelsOn (fun k => L (k-1)) χ (t+1)
        let late := nativePositionPlaneBirthTrackOn (fun k => L (k-1)) D χ (t+1)
          (fun k => U (k-1)) z a
        let early := nativePositionPlaneBirthTrackOn L D χ t
          (fun k => nativePositionPlaneWords_half (L k).2 (U k)) (fun k => z (k+1)) a
        let Packed := Σ A : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords A.2
        (∀ k < n, ‖nativeStepRatio D g (t+k)‖ ≤ 1/4 ∧
          ‖nativeStepRatio D g (t+k+1)‖ ≤ 1/4 ∧ ‖z (t+k+1)‖ ≤ 1/4) →
        (∀ k < n, ∀ m l q, ((later k).2.directions m l q).length ≤ 2) →
        (∀ k < n, ∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^(t+k+1))⁻¹ • x)
          ∂(late k m l).variation) < ⊤) →
        (⟨later n, nativePositionPlaneWords_half (later n).2 (late n)⟩ : Packed) =
          ⟨nativePositionPlaneBirthLabelsOn L χ t n, early n⟩ := by
  obtain ⟨κ₀, hκ₀, hShell⟩ := selectedPositionPlaneShellAtRatio_half_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g z χ t n κ hκ hcap L U a D later late early Packed hGuard hDirs hWin
  let halve (p : Packed) : Packed := ⟨p.1, nativePositionPlaneWords_half p.1.2 p.2⟩
  let ord (k : ℕ) : Packed := ⟨L k, U k⟩
  let new (k : ℕ) : Packed := ⟨later k, late k⟩
  let old (k : ℕ) : Packed := ⟨nativePositionPlaneBirthLabelsOn L χ t k, early k⟩
  let zeroRows := nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)
  let step (j : ℕ) (ratio : ℂ) (p q : Packed) : Packed :=
    let next := nativePositionShellWordLabels q.1.2 nativePositionLocalWordLabels
    ⟨⟨_, nativeColumnLabels p.1.2 next⟩,
      nativeColumnWords p.1.2 next (p.2 0)
        (nativePositionShellCoefficients q.1.2 nativePositionLocalWordLabels
          (nativePositionShellGeometryPAtRatio D j ratio) nativePositionTrimGeometryP
          (1+ratio) 1 q.2 zeroRows 1)⟩
  have hZero : nativePositionPlaneWords_half nativePositionLocalWordLabels zeroRows = zeroRows := by
    funext m l
    simp [zeroRows, nativePositionPlaneWords_half, nativePositionContactAtoms]
  have hPacked : ∀ k ≤ n, halve (new k) = old k := by
    intro k hk
    induction k with
    | zero =>
      let seed := nativeSeedLabels (L t).2 χ
      let V := nativeSeedWords (L t).2 χ (U t 0) a
      change (⟨⟨_, nativeColumnLabels (L t).2 seed⟩, nativePositionPlaneWords_half
        (nativeColumnLabels (L t).2 seed) (nativeColumnWords (L t).2 seed (U t 0) (V 1))⟩ : Packed) = _
      rw [nativePositionPlaneWords_half_column _ _ (U t) V,
        nativePositionPlaneWords_half_seed (L t).2 (U t) χ a]
      rfl
    | succ k ih =>
      have hk' : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have hDepth : t+1+k = t+k+1 := Nat.add_right_comm t 1 k
      have hOrd : t+1+(k+1)-1 = t+(k+1) := by omega
      have hNew : new (k+1) = step (t+1+k) (z (t+1+k)) (ord (t+1+(k+1)-1)) (new k) := rfl
      have hOld : old (k+1) = step (t+k) (z (t+k+1)) (halve (ord (t+(k+1)))) (old k) := rfl
      rw [hNew, hOld, hDepth, hOrd, ← ih hk'.le]
      obtain ⟨hg, hg', hz⟩ := hGuard k hk'
      have h := hShell i g (z (t+k+1)) (t+k) hg hg' hz κ hκ hcap
        (later k).2 nativePositionLocalWordLabels (late k) zeroRows (1+z (t+k+1)) 1
        (hDirs k hk') (hWin k hk')
      dsimp only [step, halve, ord, new]
      rw [nativePositionPlaneWords_half_column, h, hZero]
  exact hPacked n le_rfl

/-- Evaluate the later signed birth contact on the earlier calendar,
including its own terminal ratio at the aligned shell. -/
theorem selectedPositionPlaneBirthTrackOn_contact_half_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (z : ℕ → ℂ)
      (χ : Bool) (t n : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (U : ∀ k, NativePositionWords (L k).2) (a : ℂ) (l : NativePositionLocalLabel 1),
        let D := packet7C3SelectedChart P i
        let later := nativePositionPlaneBirthLabelsOn (fun k => L (k-1)) χ (t+1)
        let late := nativePositionPlaneBirthTrackOn (fun k => L (k-1)) D χ (t+1)
          (fun k => U (k-1)) z a
        let early := nativePositionPlaneBirthTrackOn L D χ t
          (fun k => nativePositionPlaneWords_half (L k).2 (U k)) (fun k => z (k+1)) a
        (∀ k ≤ n, ‖nativeStepRatio D g (t+k)‖ ≤ 1/4 ∧
          ‖nativeStepRatio D g (t+k+1)‖ ≤ 1/4 ∧ ‖z (t+k+1)‖ ≤ 1/4) →
        (∀ k ≤ n, ∀ m l q, ((later k).2.directions m l q).length ≤ 2) →
        (∀ k ≤ n, ∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^(t+k+1))⁻¹ • x)
          ∂(late k m l).variation) < ⊤) →
        nativePositionPlaneMarkedTaylorContactWith (nativePositionPlaneBirthLabelsOn L χ t n).2
            (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n+1))) (1+z (t+n+1)) (early n) l =
          nativePositionPlaneMarkedTaylorContactWith (later n).2
            (nativePositionShellGeometryPAtRatio D (t+n+1) (z (t+n+1))) (1+z (t+n+1)) (late n) l := by
  obtain ⟨κ₁, hκ₁, hBirth⟩ := selectedPositionPlaneBirthTrackOn_half_of_inputMass P
  obtain ⟨κ₂, hκ₂, hContact⟩ := selectedPositionPlaneMarkedContactAtRatio_half_of_inputMass P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g z χ t n κ hκ hcap L U a l D later late early hGuard hDirs hWin
  let Packed := Σ A : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords A.2
  let zN := z (t+n+1)
  let observe (p : Packed) := nativePositionPlaneMarkedTaylorContactWith p.1.2
    (nativePositionShellGeometryPAtRatio D (t+n) zN) (1+zN) p.2 l
  have h := hBirth i g z χ t n κ hκ (hcap.trans (min_le_left ..)) L U a
    (fun k hk => hGuard k hk.le) (fun k hk => hDirs k hk.le) (fun k hk => hWin k hk.le)
  change (⟨later n, nativePositionPlaneWords_half (later n).2 (late n)⟩ : Packed) =
    ⟨nativePositionPlaneBirthLabelsOn L χ t n, early n⟩ at h
  obtain ⟨hg, hg', hz⟩ := hGuard n le_rfl
  exact (congrArg observe h).symm.trans
    (hContact i g zN (t+n) hg hg' hz κ hκ (hcap.trans (min_le_right ..))
      (later n).2 (late n) (1+zN) l (hDirs n le_rfl) (hWin n le_rfl))

end TiltedIsing.Impl.Reference.Packet7R1
