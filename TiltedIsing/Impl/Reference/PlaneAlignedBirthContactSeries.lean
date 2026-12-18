-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedBirthDilation
public import TiltedIsing.Impl.Reference.PlaneMarkedContactSeries
public import TiltedIsing.Impl.Reference.PlaneMarkedContactRowDilation
import all TiltedIsing.Impl.Reference.PlaneAlignedNativeBirthContact
import TiltedIsing.Impl.Reference.NativeColumnPrice
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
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

/-- The two actual terminal expansions are absolutely summable on the common
grading. Each series sums to its signed plane contact before dividing by the
outgoing unit and subtracting the zero-lag carry. -/
theorem selectedPositionPlaneAlignedBirthContactRows_hasSum_of_ordinaryActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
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
      let prev := nativePositionPlaneBirthTrackOn L D χ t
        (nativePositionPlaneTrack common D g 1 0
          (nativePositionSumWords seed (0 : NativePositionWords cut.2))) z
        (nativeSourceUnitAtomAmplitude D g t) n
      let labels := (nativePositionPlaneBirthLabelsOn L χ t n).2
      let nextRow := nativePositionPlaneMarkedContactRow labels
        (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n+1))) (1+z (t+n+1)) early l
      let prevRow := nativePositionPlaneMarkedContactRow labels
        (nativePositionShellGeometryP D g (t+n)) (nativeDivisor D g (t+n)) prev l
      (Summable (fun τ => ‖nextRow τ‖) ∧ HasSum nextRow
        (nativePositionPlaneMarkedTaylorContactWith labels
          (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n+1))) (1+z (t+n+1)) early l)) ∧
      (Summable (fun τ => ‖prevRow τ‖) ∧ HasSum prevRow
        (nativePositionPlaneMarkedTaylorContact labels D g (t+n) prev l)) := by
  obtain ⟨θb, Γb, κb, hθb, hΓb, hκb, hBirthMass⟩ :=
    selectedPositionPlaneBirthTrack_markedMass_lt_top_of_ordinaryActivity P
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hSeries⟩ :=
    selectedPositionPlaneMarkedContactRow_summable_of_activity P
  obtain ⟨κd, hκd, hDilation⟩ := selectedPositionPlaneMarkedContactRow_half_of_inputMass P
  obtain ⟨κt, hκt, hTransport⟩ := selectedPositionPlaneBirthTrackOn_half_of_inputMass P
  refine ⟨max θb θc, max Γb Γc, min κb (min κc (min κd κt)),
    hθb.trans_le (le_max_left ..), hΓb.trans (le_max_left ..),
    lt_min hκb (lt_min hκc (lt_min hκd hκt)), ?_⟩
  intro κ ρ hκ hcap hρ hGram i g w seed t n l D base R hz hOrd cut atCut common L U z χ early
    prev labels nextRow prevRow
  have hCapb := hcap.trans (min_le_left _ _)
  have hCapc := hcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCapd := hcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCapt := hcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hGramB : 16*Real.sqrt Γb ≤ ρ := calc
    _ ≤ 20*Real.sqrt Γb := by linarith [Real.sqrt_nonneg Γb]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γb Γc)) (by norm_num)).trans hGram
  have hGramC : 20*Real.sqrt Γc ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γb Γc)) (by norm_num)).trans hGram
  have hOrdB (j) (hj : j ≤ t+n+1) := (hOrd j hj).2
  have hMass (t' k : ℕ) (hk : t'+k ≤ t+n+1)
      (wide : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (V : ∀ j, NativePositionWords (wide j).2)
      (hExt : ∀ j, NativePositionWordExtension (nativePositionPlaneTrack base D g 1 0 seed j) (V j))
      (m : Fin 2) :
      let A := (nativePositionPlaneBirthLabelsOn wide χ t' k).2
      let Y := nativePositionPlaneBirthTrackOn wide D χ t' V z
        (nativeSourceUnitAtomAmplitude D g t') k
      let mass := nativeJetPlaneFamilyMass (A.degree m) κ ρ (R (t'+k)) (R (t'+k))
        (A.directions m) (Y m)
      mass < ⊤ ∧ (m = 0 → ENNReal.ofReal θc * mass ≤ 1/2) := by
    intro A Y mass
    have hMassEq := (nativeBirthOrdinaryExtension D g w t' k seed wide V hExt).familyMass_eq
      m κ ρ (R (t'+k)) (R (t'+k))
    change mass = _ at hMassEq
    rw [hMassEq]
    rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl
    · rw [nativePositionPlaneBirthTrack_ordinary]
      refine ⟨(hOrd _ hk).1, fun _ => ?_⟩
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θb θc)) le_rfl).trans (hOrdB _ hk)
    · refine ⟨?_, fun h => (show (1 : Fin 2) ≠ 0 by decide) h |>.elim⟩
      apply hBirthMass κ ρ hκ hCapb hρ hGramB i g w seed t' k
      · intro q hq
        exact hz _ (by omega)
      · intro q hq
        have hq' : t'+q ≤ t+n+1 := by omega
        exact ⟨(hOrd _ hq').1, (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θb θc))
          le_rfl).trans (hOrdB _ hq')⟩
  have hSummable (j : ℕ) (hj : j ≤ t+n+1)
      {I : Fin 2 → Type} (A : NativePositionWordLabels I) (Y : NativePositionWords A)
      (hDirs : ∀ m k q, (A.directions m k q).length ≤ 2)
      (hMass : ∀ m,
        let M := nativeJetPlaneFamilyMass (A.degree m) κ ρ (R j) (R j) (A.directions m) (Y m)
        M < ⊤ ∧ (m = 0 → ENNReal.ofReal θc * M ≤ 1/2)) :
      Summable (fun τ => ‖nativePositionPlaneMarkedContactRow A
        (nativePositionShellGeometryP D g j) (nativeDivisor D g j) Y l τ‖) := by
    let width := (24/25 : ℝ)*ρ
    let a := width/2
    have hR : 0 < R j := by dsimp [R]; positivity
    have hWidth : 0 < width := by dsimp [width]; positivity
    have ha : 0 < a := half_pos hWidth
    have hReserve : a + width/4 ≤ width := by dsimp [a]; linarith
    have hReserve' : a + 4*Real.sqrt Γc ≤ width := by dsimp [a, width]; linarith
    have hGram' := (nativeColumn_workingWeight_reserves hρ.le (zero_le_one.trans hΓc) hGramC).2.2
    have hWin (m k) := nativePositionPlane_integral_lt_top_of_mass A κ ρ (R j) hρ hR m Y
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact (hMass m).1) k
    let d := (nativeDivisor D g j)⁻¹
    have hD := nativeDivisor_inv_norm_le_of_smallStepRatio D g j (hz j hj)
    have hMark := nativePositionPlane_smul_familyMass_le A 1 κ width ρ (R j) hWidth.le hR
      d (nativeColumn_workingWeight_mul_sqrt_divisor_le hρ.le hD) Y
    have hOrdinary := nativePositionPlane_smul_familyMass_le A 0 κ width ρ (R j) hWidth.le hR
      1 (by simp [width]; linarith) Y
    simp only [one_pow, one_smul] at hOrdinary
    apply hSeries i g j ((hz j hj).trans (by norm_num)) κ hκ.le hCapc A Y a width ha hWidth
      hReserve hGram' hReserve' hDirs hWin
    · exact hOrdinary.trans_lt (hMass 0).1
    · exact hMark.trans_lt (hMass 1).1
    · exact (mul_le_mul' le_rfl hOrdinary).trans ((hMass 0).2 rfl)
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
  have hZmass (k : ℕ) (hk : k ≤ n) (m : Fin 2) :
      let M := nativeJetPlaneFamilyMass ((later k).2.degree m) κ ρ (R (t+k+1)) (R (t+k+1))
        ((later k).2.directions m) (Z k m)
      M < ⊤ ∧ (m = 0 → ENNReal.ofReal θc * M ≤ 1/2) := by
    have h := hMass (t+1) k (by omega) wide V hV m
    let mass (Y : NativePositionWords (later k).2) := nativeJetPlaneFamilyMass
      ((later k).2.degree m) κ ρ (R (t+1+k)) (R (t+1+k)) ((later k).2.directions m) (Y m)
    change mass (ZV k) < ⊤ ∧ (m = 0 → ENNReal.ofReal θc * mass (ZV k) ≤ 1/2) at h
    simpa only [hZ k, mass, Nat.add_right_comm t 1 k] using h
  have hWin (k : ℕ) (hk : k ≤ n) (m : Fin 2) (r : (later k).1 m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R (t+k+1) • x) ∂(Z k m r).variation) < ⊤ := by
    refine nativePositionPlane_integral_lt_top_of_mass (later k).2 κ ρ (R (t+k+1))
      hρ (by dsimp [R]; positivity) m (Z k) ?_ r
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact (hZmass k hk m).1
  have hHalf := hTransport i g z χ t n κ hκ.le hCapt L U a
    (fun k hk => ⟨(hz _ (by omega)).trans (by norm_num), (hz _ (by omega)).trans (by norm_num),
      (hz _ (by omega)).trans (by norm_num)⟩) (fun k _ => hDirs k) (fun k hk => hWin k hk.le)
  have hRows := hDilation i g (z (t+n+1)) (t+n) (hz _ (by omega) |>.trans (by norm_num))
    (hz _ (by omega) |>.trans (by norm_num)) (hz _ (by omega) |>.trans (by norm_num)) κ hκ.le hCapd
    (later n).2 (Z n) (1+z (t+n+1)) l (hDirs n) (hWin n le_rfl)
  let Packed := Σ A : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords A.2
  let Q (p : Packed) :=
    Summable (fun τ => ‖nativePositionPlaneMarkedContactRow p.1.2
      (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n+1))) (1+z (t+n+1)) p.2 l τ‖)
  have hEarly : Summable (fun τ => ‖nextRow τ‖) := by
    change Q ⟨nativePositionPlaneBirthLabelsOn L χ t n, early⟩
    rw [← show (⟨later n, nativePositionPlaneWords_half (later n).2 (Z n)⟩ : Packed) = _
      from hHalf]
    dsimp only [Q]
    rw [hRows, ← nativeDivisor_eq_one_add_stepRatio]
    exact hSummable _ (by omega) (later n).2 (Z n) (hDirs n) (hZmass n le_rfl)
  let prevOrd := nativePositionPlaneTrack common D g 1 0
    (nativePositionSumWords seed (0 : NativePositionWords cut.2))
  have hPrevExt (j : ℕ) : NativePositionWordExtension
      (nativePositionPlaneTrack base D g 1 0 seed j) (prevOrd j) :=
    (nativePositionPlaneShiftOrdinaryExtensions base D g 1 seed j).1
  have hPrevDir (k : ℕ) : ∀ m l q,
      ((nativePositionPlaneBirthLabelsOn L χ t k).2.directions m l q).length ≤ 2 := by
    have ho (j : ℕ) := hDirOrd (j+1)
    induction k with
    | zero => exact nativeSeedLabels_directions_length_le _ _ (ho t 0)
    | succ k ih =>
      refine Fin.cases (ho (t+(k+1)) 0) (fun m => ?_)
      obtain rfl : m = 0 := Fin.eq_zero m
      exact nativePositionShellWordLabels_directions_length_le_two _ _ ih
        nativePositionLocalWordLabels_directions_length_le_two 1
  have hPrev : Summable (fun τ => ‖prevRow τ‖) :=
    hSummable _ (by omega) labels prev (hPrevDir n) (hMass t n (by omega) L prevOrd hPrevExt)
  exact ⟨⟨hEarly, nativePositionPlaneMarkedContactRow_hasSum_of_summable _ _ _ _ _
      (Summable.of_norm hEarly)⟩,
    ⟨hPrev, nativePositionPlaneMarkedContactRow_hasSum_of_summable _ _ _ _ _
      (Summable.of_norm hPrev)⟩⟩

end TiltedIsing.Impl.Reference.Packet7R1
