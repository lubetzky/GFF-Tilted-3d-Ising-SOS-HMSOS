-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedBirthDilation
public import TiltedIsing.Impl.Reference.PlaneShiftNativeBirthContacts
import TiltedIsing.Impl.Reference.PlaneBirthFiniteMass
import TiltedIsing.Impl.Reference.PlaneCommonBirthTelescope
import TiltedIsing.Impl.Reference.PlaneTrackEmbeddingMass
import Mathlib.Tactic

/-! # The actual later birth contact on the earlier shell calendar -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private noncomputable def nativeBirthOrdinaryExtension
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (wide : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (V : ∀ j, NativePositionWords (wide j).2)
    (ext : ∀ j, NativePositionWordExtension
      (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed j) (V j)) :
    NativePositionWordExtension (nativePositionPlaneBirthTrack D g w t seed n)
      (nativePositionPlaneBirthTrackOn wide D (decide (w = 1)) t V (nativeStepRatio D g)
        (nativeSourceUnitAtomAmplitude D g t) n) := by
  let ord := nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels
  let U := nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed
  let χ := decide (w = 1)
  let a := nativeSourceUnitAtomAmplitude D g t
  let z := nativeStepRatio D g
  let Carrier := Σ L : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords L.2
  let Q (p : Carrier) := NativePositionWordExtension p.2
    (nativePositionPlaneBirthTrackOn wide D χ t V z a n)
  have hTrack := nativePositionPlaneBirthTrackOn_eq_prescribed D χ t U z a n
  have hNative := nativePositionPlanePrescribedBirthTrack_eq_native D g w t seed n
  have hExt := NativePositionWordExtension.birthTrack ext D χ t z a n
  change Q ⟨nativePositionPlaneBirthLabelsOn ord χ t n,
    nativePositionPlaneBirthTrackOn ord D χ t U z a n⟩ at hExt
  rw [hTrack] at hExt
  change NativePositionWordExtension (nativePositionPlanePrescribedBirthTrack D χ t U z a n) _ at hExt
  rwa [hNative] at hExt

/-- On the common grading, the later birth contact on the actual native
ordinary history equals the prescribed contact at the earlier shell.
The earlier-calendar calculation keeps the later birth amplitude and
ratio schedule. -/
theorem selectedPositionPlaneNativeBirthContact_eq_aligned_of_ordinaryActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (t n : ℕ)
      (l : NativePositionLocalLabel 1),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      (∀ j ≤ t+n+1, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ j ≤ t+n+1,
        let L := (nativePositionTrackLabels base j).2
        let E := nativeJetPlaneFamilyMass (L.degree 0) κ ρ (R j) (R j) (L.directions 0)
          (nativePositionPlaneTrack base D g 1 0 seed j 0)
        E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
      let cut := nativePositionTrackLabels base 1
      let atCut := nativePositionPlaneTrack base D g 1 0 seed 1
      let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
        ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
      let L := nativePositionTrackLabels common
      let U := nativePositionPlaneTrack common D g 1 1
        (nativePositionSumWords (0 : NativePositionWords base.2) atCut)
      let z := nativeStepRatio D g
      let χ := decide (w = 1)
      let early := nativePositionPlaneBirthTrackOn L D χ t
        (fun k => nativePositionPlaneWords_half (L k).2 (U k)) (fun k => z (k+1))
        (nativeSourceUnitAtomAmplitude D g (t+1)) n
      nativePositionPlaneMarkedTaylorContactWith (nativePositionPlaneBirthLabelsOn L χ t n).2
          (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n+1))) (1+z (t+n+1)) early l =
        nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ (t+1) n).2
          D g (t+1+n) (nativePositionPlaneBirthTrack D g w (t+1) seed n) l := by
  obtain ⟨θ, Γ, κ₁, hθ, hΓ, hκ₁, hBirthMass⟩ :=
    selectedPositionPlaneBirthTrack_markedMass_lt_top_of_ordinaryActivity P
  obtain ⟨κ₂, hκ₂, hTransport⟩ := selectedPositionPlaneBirthTrackOn_contact_half_of_inputMass P
  refine ⟨θ, Γ, min κ₁ κ₂, hθ, hΓ, lt_min hκ₁ hκ₂, ?_⟩
  intro κ ρ hκ hcap hρ hGram i g w seed t n l D base R hz hOrd cut atCut common L U z χ early
  let wide (j : ℕ) := L (j-1)
  let V (j : ℕ) : NativePositionWords (wide j).2 := match j with
    | 0 => nativePositionSumWords seed (0 : NativePositionWords cut.2)
    | k+1 => U k
  let a := nativeSourceUnitAtomAmplitude D g (t+1)
  let Z := nativePositionPlaneBirthTrackOn wide D χ (t+1) (fun j => U (j-1)) z a
  let ZV := nativePositionPlaneBirthTrackOn wide D χ (t+1) V z a
  have hZ (k : ℕ) : ZV k = Z k := by
    apply nativePositionPlaneBirthTrackOn_congr_prefix
    · intro q _
      change V (t+1+q) 0 = U (t+1+q-1) 0
      rw [Nat.add_right_comm t 1 q]
      rfl
    · intros
      rfl
  let later := nativePositionPlaneBirthLabelsOn wide χ (t+1)
  have hV (j : ℕ) : NativePositionWordExtension (nativePositionPlaneTrack base D g 1 0 seed j) (V j) := by
    cases j with
    | zero =>
      exact NativePositionWordExtension.left (B := cut.2) seed
    | succ k =>
      have hCut := nativePositionPlaneTrack_restart_one base D g 1 seed k
      have hExt := (nativePositionPlaneShiftOrdinaryExtensions base D g 1 seed k).2
      let Carrier := Σ L : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords L.2
      let Q (p : Carrier) := NativePositionWordExtension p.2 (U k)
      let native (j : ℕ) : Carrier :=
        ⟨nativePositionTrackLabels base j, nativePositionPlaneTrack base D g 1 0 seed j⟩
      have hCalendar : native (1+k) = native (k+1) := congrArg native (Nat.add_comm 1 k)
      exact cast (congrArg Q (hCut.trans hCalendar)) hExt
  have hDirOrd (j : ℕ) : ∀ m l q, ((wide j).2.directions m l q).length ≤ 2 := by
    apply nativePositionTrackLabels_directions_length_le_two
    intro m k q
    cases k with
    | inl k => exact Nat.zero_le _
    | inr k =>
      exact nativePositionTrackLabels_directions_length_le_two base
        (fun _ _ _ => Nat.zero_le _) 1 m k q
  have hDirs (k : ℕ) : ∀ m l q, ((later k).2.directions m l q).length ≤ 2 := by
    induction k with
    | zero => exact nativeSeedLabels_directions_length_le _ _ (hDirOrd (t+1) 0)
    | succ k ih =>
      refine Fin.cases (hDirOrd (t+1+(k+1)) 0) (fun m => ?_)
      obtain rfl : m = 0 := Fin.eq_zero m
      exact nativePositionShellWordLabels_directions_length_le_two _ _ ih
        nativePositionLocalWordLabels_directions_length_le_two 1
  have hWin (k : ℕ) (hk : k ≤ n) (m : Fin 2) (r : (later k).1 m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R (t+k+1) • x) ∂(Z k m r).variation) < ⊤ := by
    have hExt := nativeBirthOrdinaryExtension D g w (t+1) k seed wide V hV
    change NativePositionWordExtension (nativePositionPlaneBirthTrack D g w (t+1) seed k) (ZV k) at hExt
    rw [hZ k] at hExt
    refine nativePositionPlane_integral_lt_top_of_mass (later k).2 κ ρ (R (t+k+1))
      hρ (by dsimp [R]; positivity) m (Z k) ?_ r
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant, hExt.familyMass_eq]
    have hDepth : t+k+1 = t+1+k := Nat.add_right_comm t k 1
    rw [hDepth]
    fin_cases m
    · let labels := (nativePositionPlaneBirthLabels χ (t+1) k).2
      change nativeJetPlaneFamilyMass (labels.degree 0) κ ρ (R (t+1+k)) (R (t+1+k))
        (labels.directions 0) (nativePositionPlaneBirthTrack D g w (t+1) seed k 0) < ⊤
      rw [nativePositionPlaneBirthTrack_ordinary]
      exact (hOrd _ (by omega)).1
    · exact hBirthMass κ ρ hκ (hcap.trans (min_le_left ..)) hρ hGram i g w seed (t+1) k
        (fun q hq => hz _ (by omega)) (fun q hq => hOrd _ (by omega))
  have hHalf := hTransport i g z χ t n κ hκ.le (hcap.trans (min_le_right ..)) L U a l
    (fun k hk => ⟨(hz _ (by omega)).trans (by norm_num), (hz _ (by omega)).trans (by norm_num),
      (hz _ (by omega)).trans (by norm_num)⟩) (fun k _ => hDirs k) hWin
  have hDepth : t+n+1 = t+1+n := Nat.add_right_comm t n 1
  have hReading := nativePositionPlaneBirthTrackOn_contact_eq_of_extensions D g w (t+1) n
    seed wide V hV l
  refine hHalf.trans ?_
  change nativePositionPlaneMarkedTaylorContactWith (later n).2
    (nativePositionShellGeometryPAtRatio D (t+n+1) (z (t+n+1))) (1+z (t+n+1)) (Z n) l = _
  rw [hDepth, ← nativeDivisor_eq_one_add_stepRatio]
  rw [← hZ n]
  exact hReading

end TiltedIsing.Impl.Reference.Packet7R1
