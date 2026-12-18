-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneAlignedBirthContactSeries
import TiltedIsing.Impl.Reference.PlaneAlignedNativeBirthContact
import TiltedIsing.Impl.Reference.PlaneBirthZeroLagSignedRows
import TiltedIsing.Impl.Reference.PlanePrescribedTrackDilation
import TiltedIsing.Impl.Reference.PlaneTrackEmbeddingMass
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # Signed endpoints of the chronological birth comparison -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Delete the carried atom when the normalized birth readout is at lag zero. -/
@[expose] def nativePositionPlaneBirthCarryMask {I : Fin 2 → Type*} {B : NativePositionWordLabels I}
    (n : ℕ) (τ : NativePositionPlaneMarkedContactIndex B) : Prop :=
  n = 0 ∧ match τ with
    | .inl (.inl _) => True
    | _ => False

private theorem shortLag_birthRows_hasSum
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t n physical : ℕ)
    (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (G : NativePositionShellGeometry)
    (hd : nativeDivisor D g (physical+n) ≠ 0) (hd' : nativeDivisor D g (physical+n+1) ≠ 0) :
    let χ := decide (w = 1)
    let B := (nativePositionPlaneBirthLabelsOn L χ t n).2
    let Y := nativePositionPlaneBirthTrackOn L D χ t U z (nativeSourceUnitAtomAmplitude D g physical) n
    let l := nativePositionLocalPairColors χ
    let row := nativePositionPlaneMarkedContactRow B G (nativeDivisor D g (physical+n)) Y l
    let out := nativeSourceUnitAtomAmplitude D g (physical+n+1)
    let drop (τ : NativePositionPlaneMarkedContactIndex B) := nativePositionPlaneBirthCarryMask n τ
    ∀ [DecidablePred drop], Summable (fun τ => ‖row τ‖) →
      HasSum (fun τ => if drop τ then 0 else row τ / out)
        (nativePositionPlaneMarkedTaylorContactWith B G (nativeDivisor D g (physical+n)) Y l / out -
          if n = 0 then nativeCarry D physical g else 0) := by
  intro χ B Y l row out drop _ hrow
  by_cases hn : n = 0
  · subst n
    have h := (nativePositionPlaneBirthTrackOn_hasSum_without_directCarry L D g w t physical U z G hd hd' hrow).2
    convert h using 1
    · funext τ
      rcases τ with ((p | p) | p) <;> simp only [drop, nativePositionPlaneBirthCarryMask, true_and, ite_true, ite_false] <;> rfl
    · simp only [ite_true]
      rfl
  · simpa only [drop, nativePositionPlaneBirthCarryMask, hn, false_and, ite_false, sub_zero] using
      (nativePositionPlaneMarkedContactRow_hasSum_of_summable B G _ Y l hrow.of_norm).div_const out

private theorem shortLag_restartedOrdinary_integrable
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (seed : NativePositionWords base.2)
    (κ A : ℝ) (hA : 0 < A) (k : ℕ) (m : Fin 2) :
    let cut := nativePositionTrackLabels base 1
    let common : Σ I : Fin 2 → Type, NativePositionWordLabels I := ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
    let U := nativePositionPlaneTrack base D g 1 0 seed
    let first := nativePositionSumWords (0 : NativePositionWords base.2) (U 1)
    let wide := nativePositionPlaneTrack common D g 1 1 first
    let R := ((2 : ℝ)^(k+1))⁻¹
    let B := (nativePositionTrackLabels base (k+1)).2
    nativeJetPlaneFamilyMass (B.degree m) κ A R R (B.directions m) (U (k+1) m) < ⊤ →
    ∀ q, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(wide k m q).variation) < ⊤ := by
  intro cut common U first wide R B hFin q
  have hExt := (nativePositionPlaneShiftOrdinaryExtensions base D g 1 seed k).2
  let Carrier := Σ F : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords F.2
  let ext (p : Carrier) := NativePositionWordExtension p.2 (wide k)
  let native (j : ℕ) : Carrier := ⟨nativePositionTrackLabels base j, U j⟩
  have hCut := nativePositionPlaneTrack_restart_one base D g 1 seed k
  have hCal : native (1+k) = native (k+1) := congrArg native (Nat.add_comm 1 k)
  have h' : NativePositionWordExtension (U (k+1)) (wide k) :=
    cast (congrArg ext (hCut.trans hCal)) hExt
  apply nativePositionPlane_integral_lt_top_of_mass _ κ A _ hA (by positivity) m (wide k)
  rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant,
    h'.familyMass_eq m κ A (((2:ℝ)^(k+1))⁻¹) (((2:ℝ)^(k+1))⁻¹)]
  exact hFin

private theorem shortLag_chronologicalEndpoint_eq_halved
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ κ A : ℝ, 0 < κ → κ ≤ cap → 0 < A →
    ∀ i (g : ℂ) (χ : Bool) (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (t n : ℕ),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      let cut := nativePositionTrackLabels base 1
      let common : Σ I : Fin 2 → Type, NativePositionWordLabels I := ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
      let L := nativePositionTrackLabels common
      let U := nativePositionPlaneTrack base D g 1 0 seed
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1), nativePositionPrescribedContacts D g 1 (k+1))
      let first := nativePositionSumWords (0 : NativePositionWords base.2) (U 1)
      let wide := nativePositionPlaneTrack common D g 1 1 first
      let Y := nativePositionPlanePrescribedTrack common D 0 (nativePositionPlaneWords_half common.2 first)
        (fun k => if k < t+n+1 then entry (k+1) else entry k)
      let a := nativeSourceUnitAtomAmplitude D g (t+1)
      let Z' := nativePositionPlaneBirthTrackOn L D χ t Y
        (fun k => (if k < t+n+1 then entry (k+1) else entry k).1) a n
      let late := nativePositionPlaneBirthTrackOn L D χ t
        (fun k => nativePositionPlaneWords_half (L k).2 (wide k)) (fun k => nativeStepRatio D g (k+1)) a n
      let mass (k : ℕ) (m : Fin 2) := nativeJetPlaneFamilyMass (m := m.val)
        ((nativePositionTrackLabels base k).2.degree m) κ A ((2:ℝ)^k)⁻¹ ((2:ℝ)^k)⁻¹
        ((nativePositionTrackLabels base k).2.directions m) (U k m)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) → (∀ k m, mass k m < ⊤) → Z' = late := by
  obtain ⟨cap, hCap, hHalf⟩ := selectedPositionPlaneTrack_half_eq_prescribed_of_inputMass P
  refine ⟨cap, hCap, ?_⟩
  intro κ A hκ hcap hA i g χ seed t n D base cut common L U entry first wide Y a Z' late mass hz hFin
  have hDirs₀ : ∀ m l p, (base.2.directions m l p).length ≤ 2 := fun _ _ _ => Nat.zero_le _
  have hDirs₁ : ∀ m l p, (common.2.directions m l p).length ≤ 2 := by
    intro m l p
    cases l with
    | inl l => exact hDirs₀ m l p
    | inr l => exact nativePositionTrackLabels_directions_length_le_two base hDirs₀ 1 m l p
  have hWideFin (k : ℕ) (m : Fin 2) (q : (L k).1 m) :=
    shortLag_restartedOrdinary_integrable base D g seed κ A hA k m (hFin (k+1) m) q
  refine nativePositionPlaneBirthTrackOn_congr_prefix L D χ t Y
    (fun k => nativePositionPlaneWords_half (L k).2 (wide k))
    (fun k => (if k < t+n+1 then entry (k+1) else entry k).1)
    (fun k => nativeStepRatio D g (k+1)) a n ?_ ?_
  · intro k hk
    have hTransport := hHalf i g 1 common first (t+k) κ hκ.le
      hcap
      (fun p _ => (hz p).trans (by norm_num)) hDirs₁ (fun p _ => hWideFin p)
    have hAgree : Y (t+k) = nativePositionPlanePrescribedTrack common D 0
        (nativePositionPlaneWords_half common.2 first) (fun q => entry (q+1)) (t+k) := by
      apply nativePositionPlanePrescribedTrack_congr_prefix
      intro p hp
      exact ite_eq_left (show p < t+n+1 by omega)
    exact congrArg (fun F : NativePositionWords (L (t+k)).2 => F 0) (hAgree.trans hTransport.symm)
  · intro k hk
    have he : (if t+k < t+n+1 then entry (t+k+1) else entry (t+k)) = entry (t+k+1) :=
      ite_eq_left (by omega)
    exact congrArg Prod.fst he

/-- On the common labels, the signed endpoint rows sum to the two native
plane contacts after normalization and deletion of the zero-lag carry. -/
theorem selectedPositionPlaneBirthChronological_endpointRows_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ A : ℝ, 0 < κ → κ ≤ cap → 0 < A → 20*Real.sqrt Γ ≤ A →
    ∀ i (g : ℂ) (w : ℤˣ) (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (t n : ℕ),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      let cut := nativePositionTrackLabels base 1
      let common : Σ I : Fin 2 → Type, NativePositionWordLabels I := ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
      let L := nativePositionTrackLabels common
      let U := nativePositionPlaneTrack base D g 1 0 seed
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1), nativePositionPrescribedContacts D g 1 (k+1))
      let X := nativePositionPlanePrescribedTrack common D 0
        (nativePositionSumWords seed (0 : NativePositionWords cut.2)) entry
      let first := nativePositionSumWords (0 : NativePositionWords base.2) (U 1)
      let Y := nativePositionPlanePrescribedTrack common D 0 (nativePositionPlaneWords_half common.2 first)
        (fun k => if k < t+n+1 then entry (k+1) else entry k)
      let χ := decide (w = 1)
      let B := (nativePositionPlaneBirthLabelsOn L χ t n).2
      let a := nativeSourceUnitAtomAmplitude D g
      let Z := nativePositionPlaneBirthTrackOn L D χ t X (nativeStepRatio D g) (a t) n
      let Z' := nativePositionPlaneBirthTrackOn L D χ t Y
        (fun k => (if k < t+n+1 then entry (k+1) else entry k).1) (a (t+1)) n
      let localLabel := nativePositionLocalPairColors χ
      let rowAt k V (τ : NativePositionPlaneMarkedContactIndex B) :=
        nativePositionPlaneMarkedContactRow B (nativePositionShellGeometryPAtRatio D (t+n) (nativeStepRatio D g k))
          (nativeDivisor D g k) V localLabel τ / a (k+1)
      let plane v := nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ v n).2 D g (v+n)
        (nativePositionPlaneBirthTrack D g w v seed n) localLabel / a (v+n+1) -
        if n = 0 then nativeCarry D v g else 0
      let drop (τ : NativePositionPlaneMarkedContactIndex B) := nativePositionPlaneBirthCarryMask n τ
      let mass (k : ℕ) (m : Fin 2) := nativeJetPlaneFamilyMass (m := m.val)
        ((nativePositionTrackLabels base k).2.degree m) κ A ((2:ℝ)^k)⁻¹ ((2:ℝ)^k)⁻¹
        ((nativePositionTrackLabels base k).2.directions m) (U k m)
      ∀ [DecidablePred drop], (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ k m, mass k m < ⊤) → (∀ k, ENNReal.ofReal θ * mass k 0 ≤ 1/2) →
      HasSum (fun τ => if drop τ then 0 else rowAt (t+n+1) Z' τ) (plane (t+1)) ∧
        HasSum (fun τ => if drop τ then 0 else rowAt (t+n) Z τ) (plane t) := by
  obtain ⟨θa, Γa, capA, hθa, hΓa, hCapA, hAlignment⟩ :=
    selectedPositionPlaneNativeBirthContact_eq_aligned_of_ordinaryActivity P
  obtain ⟨θs, Γs, capS, hθs, hΓs, hCapS, hRows⟩ :=
    selectedPositionPlaneAlignedBirthContactRows_hasSum_of_ordinaryActivity P
  obtain ⟨capH, hCapH, hHalf⟩ := shortLag_chronologicalEndpoint_eq_halved P
  let θ := max θa θs
  let Γ := max Γa Γs
  refine ⟨θ, Γ, min capA (min capS capH), hθa.trans_le (le_max_left ..), hΓa.trans (le_max_left ..),
    lt_min hCapA (lt_min hCapS hCapH), ?_⟩
  intro κ A hκ hcap hA hGram i g w seed t n D base cut common L U entry X first Y χ B a Z Z'
    localLabel rowAt plane drop mass hDrop hz hFin hAct
  have hW (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ A :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hGram
  have hBaseGuard (θ' : ℝ) (hθ' : θ' ≤ θ) (k : ℕ) :
      mass k 0 < ⊤ ∧ ENNReal.ofReal θ' * mass k 0 ≤ 1/2 :=
    ⟨hFin k 0, (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ') le_rfl).trans (hAct k)⟩
  let wide := nativePositionPlaneTrack common D g 1 1 first
  let raw k V := nativePositionPlaneMarkedContactRow B
    (nativePositionShellGeometryPAtRatio D (t+n) (nativeStepRatio D g k)) (nativeDivisor D g k) V localLabel
  let late := nativePositionPlaneBirthTrackOn L D χ t
    (fun k => nativePositionPlaneWords_half (L k).2 (wide k)) (fun k => nativeStepRatio D g (k+1)) (a (t+1)) n
  have hEndTrack : Z' = late :=
    hHalf κ A hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..))) hA i g χ seed t n hz hFin
  have hNativeX (k : ℕ) : X k = nativePositionPlaneTrack common D g 1 0
      (nativePositionSumWords seed (0 : NativePositionWords cut.2)) k := by
    simpa only [Nat.zero_add] using
      (nativePositionPlanePrescribedTrack_eq_native common D g 1 0
        (nativePositionSumWords seed (0 : NativePositionWords cut.2)) k)
  have hOrdForAlign (k : ℕ) (_ : k ≤ t+n+1) := hBaseGuard θa (le_max_left ..) k
  have hOrdForRows (k : ℕ) (_ : k ≤ t+n+1) := hBaseGuard θs (le_max_right ..) k
  have hNext := hAlignment κ A hκ (hcap.trans (min_le_left ..)) hA
    ((mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 20) (Real.sqrt_nonneg _)).trans (hW _ (le_max_left ..))) i g w seed t n localLabel (fun k _ => hz k) hOrdForAlign
  have hPrev := (nativePositionPlaneShiftBirthContacts_eq D g w t n seed localLabel).1
  let early := nativePositionPlaneBirthTrackOn L D χ t
    (nativePositionPlaneTrack common D g 1 0 (nativePositionSumWords seed (0 : NativePositionWords cut.2)))
    (nativeStepRatio D g) (a t) n
  have hZX : Z = early := by
    refine nativePositionPlaneBirthTrackOn_congr_prefix L D χ t X
      (nativePositionPlaneTrack common D g 1 0 (nativePositionSumWords seed (0 : NativePositionWords cut.2)))
      (nativeStepRatio D g) (nativeStepRatio D g) (a t) n ?_ (fun _ _ => rfl)
    intro k _
    exact congrArg (fun V : NativePositionWords (L (t+k)).2 => V 0) (hNativeX (t+k))
  have hSeries := hRows κ A hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..))) hA
    (hW _ (le_max_right ..)) i g w seed t n localLabel (fun k _ => hz k) hOrdForRows
  have hNS : Summable (fun τ => ‖raw (t+n+1) late τ‖) := hSeries.1.1
  have hOS : Summable (fun τ => ‖raw (t+n) early τ‖) := hSeries.2.1
  have hOS' : Summable (fun τ => ‖raw (t+n) Z τ‖) :=
    (congrArg (fun V => Summable (fun τ => ‖raw (t+n) V τ‖)) hZX.symm).mp hOS
  have hDivNZ (k : ℕ) : nativeDivisor D g k ≠ 0 :=
    nativeDivisor_ne_zero_of_stepRatio_le D g k ((hz k).trans (by norm_num))
  have hNRawSum := @shortLag_birthRows_hasSum L D g w t n (t+1)
    (fun k => nativePositionPlaneWords_half (L k).2 (wide k)) (fun k => nativeStepRatio D g (k+1))
    (nativePositionShellGeometryPAtRatio D (t+n) (nativeStepRatio D g (t+n+1))) (hDivNZ _) (hDivNZ _) hDrop
  have hNSigned : HasSum (fun τ => if drop τ then 0 else rowAt (t+n+1) late τ) (plane (t+1)) := by
    have he : t+1+n = t+n+1 := Nat.add_right_comm t 1 n
    simp only [he] at hNRawSum
    let contact := nativePositionPlaneMarkedTaylorContactWith B
      (nativePositionShellGeometryPAtRatio D (t+n) (nativeStepRatio D g (t+n+1)))
      (nativeDivisor D g (t+n+1)) late localLabel
    have hContact : contact =
        nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ (t+1) n).2 D g (t+1+n)
          (nativePositionPlaneBirthTrack D g w (t+1) seed n) localLabel := hNext
    let normalized (c : ℂ) := c / a (t+n+1+1) - if n = 0 then nativeCarry D (t+1) g else 0
    have hValue : normalized contact = plane (t+1) := by
      simpa only [normalized, plane, he] using congrArg normalized hContact
    have h : HasSum (fun τ => if drop τ then 0 else rowAt (t+n+1) late τ) (normalized contact) :=
      hNRawSum hNS
    exact (congrArg (HasSum (fun τ => if drop τ then 0 else rowAt (t+n+1) late τ)) hValue).mp h
  have hOSigned : HasSum (fun τ => if drop τ then 0 else rowAt (t+n) Z τ) (plane t) := by
    have h := @shortLag_birthRows_hasSum L D g w t n t X (nativeStepRatio D g)
      (nativePositionShellGeometryP D g (t+n)) (hDivNZ _) (hDivNZ _) hDrop hOS'
    have hContact : nativePositionPlaneMarkedTaylorContact B D g (t+n) Z localLabel =
        nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ t n).2 D g (t+n)
          (nativePositionPlaneBirthTrack D g w t seed n) localLabel :=
      (congrArg (fun V => nativePositionPlaneMarkedTaylorContact B D g (t+n) V localLabel) hZX).trans hPrev
    change HasSum _ (nativePositionPlaneMarkedTaylorContact B D g (t+n) Z localLabel / _ - _) at h
    rw [hContact] at h
    exact h
  exact ⟨(congrArg (fun V => HasSum (fun τ => if drop τ then 0 else rowAt (t+n+1) V τ) (plane (t+1)))
    hEndTrack.symm).mp hNSigned, hOSigned⟩

end TiltedIsing.Impl.Reference.Packet7R1
