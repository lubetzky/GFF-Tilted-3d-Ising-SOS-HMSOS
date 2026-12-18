-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedWickMass

/-! # Mass and neutrality of the complete untrimmed marked input -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Join the finite masses of the normalized carried words and of all
contracted marked coefficients at a common engineering and spatial price. -/
theorem routeB_markedUntrimmedMass_lt_top_of_carry_and_wick
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ R : ℝ)
    (hCarry : nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1)
      (fun l => (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2) • U 1 l) < ⊤)
    (hWick : nativeJetPlaneFamilyMass
      (fun a : NativePositionMarkedWickIndex L => a.2.val.degree) κ ρ R R
      (fun a => a.2.val.directions (fun v => L.directions _ (a.1.2 v)))
      (fun a => nativePositionMarkedUntrimmedRows L D g j U (.inr a)) < ⊤) :
    nativeJetPlaneFamilyMass (nativePositionMarkedUntrimmedDegree L) κ ρ R R
      (nativePositionMarkedUntrimmedDirections L) (nativePositionMarkedUntrimmedRows L D g j U) < ⊤ := by
  unfold nativeJetPlaneFamilyMass
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  exact ENNReal.add_lt_top.mpr ⟨hCarry, hWick⟩

/-- Carried and contracted rows inherit the derivative cap from the
actual retained occurrences of their incoming words. -/
theorem routeB_markedUntrimmed_directions_length_le_two
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I)
    (hDirs : ∀ m l k, (L.directions m l k).length ≤ 2) :
    ∀ l k, (nativePositionMarkedUntrimmedDirections L l k).length ≤ 2 := by
  rintro (l | l) k
  · exact hDirs 1 l k
  · let p := l.2.val.pick (.inr (.inr k))
    exact hDirs _ (l.1.2 p.1) p.2

/-- Under the history integrability of the actual Wick coefficients,
neutral incoming rows give neutral or vanishing untrimmed rows. -/
theorem routeB_markedUntrimmed_neutral_of_historyMass
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (hNeutral : PlaneRowsNeutral D L U)
    (hHist : ∀ a : NativePositionMarkedWickIndex L,
      PlaneHistoryMass D g j a.2.val 0 (fun v => L.directions _ (a.1.2 v))
        (fun v => U _ (a.1.2 v)) ((a.1.1.factorial : ℂ)⁻¹ *
          ∏ v, (if nativePositionTupleSector 1 v = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) ^
            (L.degree _ (a.1.2 v) / 2))) :
    ∀ l, PlaneFlavourNeutral D (nativePositionMarkedUntrimmedColors L l) ∨
      nativePositionMarkedUntrimmedRows L D g j U l = 0 := by
  classical
  rintro (l | ⟨⟨r, p⟩, ⟨K, hK⟩⟩)
  · rcases hNeutral 1 l with h | h
    · exact Or.inl h
    · exact Or.inr (smul_eq_zero_of_right _ h)
  · by_cases h : PlaneFlavourNeutral D K.colors
    · exact Or.inl h
    · right
      let scale (v : Fin (r+1)) : ℂ :=
        if nativePositionTupleSector 1 v = 0 then 1 else (nativeDivisor D g j)⁻¹
      by_cases hall : ∀ v, PlaneFlavourNeutral D (L.colors _ (p v))
      · let _ : ∀ v, IsFiniteMeasure (U _ (p v)).variation :=
          fun _ => complexMeasure_isFiniteMeasure_variation _
        exact K.coefficient_eq_zero_of_not_neutral D g j hz 0 _ _ _ scale 1 hall h
          (by simpa only [one_mul, scale] using hHist ⟨⟨r,p⟩,⟨K,hK⟩⟩)
      · obtain ⟨v, hv⟩ := not_forall.mp hall
        exact K.coefficient_eq_zero_of_exists_zero D g j 0 _ _ _ scale 1 v
          ((hNeutral _ (p v)).resolve_left hv)

end TiltedIsing.Impl.Reference.Packet7R1
