-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTupleDifference
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference
import Mathlib.Tactic

/-! # Carrying the ratio mark through the fixed plane Taylor trim -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At fixed incoming field factors and outgoing divisor the normalized trim
of a ratio difference uses the same signed retained-subset difference. -/
theorem selectedPositionPlaneConnectedTuple_trimmedRatioDifference_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool) (hr : 0 < r) (hm : m ≤ 1)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        let row a (l : NativePositionTrimFamilyLabel trim) :=
          l.1.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j a) nativePositionTrimGeometryP
            root dirs keepSource hm U inputScale orderFactor ζ l.2
        nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row z - row z') ≤
          ((8 : ℝ≥0∞) * ENNReal.ofReal
            (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
          (ENNReal.ofReal (4/R^2 * R^m) *
            ((∏ k, Win k) * (‖factor‖ₑ *
              ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
            ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))))) *
          ENNReal.ofReal ((5*r+8) * ‖z-z'‖) := by
  obtain ⟨B, Γ, κ₁, hB, hΓ, hκ₁, hTuples⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringDifference_of_inputMass P
  obtain ⟨κ₂, hκ₂, hRaw⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨B, Γ, min κ₁ κ₂, hB, hΓ, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap r m f src β hr hm root dirs hDirs hSlots keepSource U
    inputScale orderFactor ζ ρ A hρ hReserve Win hWin factor trim row
  have hR : 0 < R := by dsimp [R]; positivity
  let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  let ν a (K : NativePositionRetainedSubset f β) :=
    K.coefficient (nativePositionShellGeometryPAtRatio D j a) root dirs keepSource U inputScale orderFactor
  have hWeight (a : ℂ) (ha : ‖a‖ ≤ 1/4) (K : NativePositionRetainedSubset f β) :=
    hRaw i g j a hg ha κ hκ.le (hcap.trans (min_le_right ..)) K root dirs hDirs hSlots keepSource U
      inputScale orderFactor hWin
  have hFinite (a : ℂ) (ha : ‖a‖ ≤ 1/4) (K : NativePositionRetainedSubset f β) :
      IsFiniteMeasure (ν a K).variation := by
    let : Nonempty (Fin K.degree ⊕ Fin m) := ⟨.inl ⟨0, K.degree_pos⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt
      (hWeight a ha K)
  have hSubFinite (K : NativePositionRetainedSubset f β) :
      IsFiniteMeasure ((ν z - ν z') K).variation := by
    let := hFinite z hz K
    let := hFinite z' hz' K
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hRows : row z - row z' =
      nativePositionTrimFamily trim nativePositionTrimGeometryP ζ (ν z - ν z') := by
    funext l
    let := hFinite z hz l.1
    let := hFinite z' hz' l.1
    have h := (trim l.1).plane_measure_sub_of_weighted R κ hR hκ (ν z l.1) (ν z' l.1)
      (hWeight z hz l.1) (hWeight z' hz' l.1) l.2
    change (ζ⁻¹^(l.1.degree/2)) • (trim l.1).measure nativePositionTrimGeometryP (ν z l.1) l.2 -
      (ζ⁻¹^(l.1.degree/2)) • (trim l.1).measure nativePositionTrimGeometryP (ν z' l.1) l.2 =
      (ζ⁻¹^(l.1.degree/2)) • (trim l.1).measure nativePositionTrimGeometryP (ν z l.1 - ν z' l.1) l.2
    rw [← smul_sub]
    exact congrArg (fun x => (ζ⁻¹^(l.1.degree/2)) • x) h.symm
  rw [hRows]
  refine (nativePositionTrimFamily_plane_mass_le trim (fun K => K.degree_pos) κ ρ R hκ hρ hR ζ
    (ν z - ν z') hSubFinite).trans ?_
  have hTuple := hTuples i g j z z' hg hz hz' κ hκ.le (hcap.trans (min_le_left ..)) β hr root dirs
    hDirs hSlots keepSource U inputScale orderFactor a A (mul_nonneg hρ (Real.sqrt_nonneg _)) hReserve hWin
  have h := (planePretrim_family_mass_le _ (fun K => K.degree_even) _ κ ρ R hρ hR ζ⁻¹
    (ν z - ν z')).trans (mul_le_mul' le_rfl hTuple)
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  dsimp only [R, Win, factor]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
