-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedConnectedMass
import TiltedIsing.Impl.Reference.PlanePrescribedVertexTelescope
import Mathlib.Tactic

/-! # Connected input differences at a common prescribed plane ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The connected tuple charges one incoming vertex difference at a fixed
prescribed ratio, retaining the common normalization and Taylor branches. -/
theorem selectedPositionPlaneConnectedTuple_differenceMassAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
          (β : ∀ l, Fin (f l) → Bool × Bool), 0 < r → ∀ hm : m ≤ 1,
        ∀ (root : Fin (r+1)) (dirs : ∀ l, Fin (f l) → List (Fin 2)),
          (∀ l k, (dirs l k).length ≤ 2) →
          (∀ l, Nonempty (Fin (f l) ⊕ Fin (src l))) →
        ∀ (keepSource : Fin m ≃ Σ l, Fin (src l))
          (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation] [∀ l, IsFiniteMeasure (V l).variation]
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let Win (l : Fin (r+1)) (μ : VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
        (∀ l, Win l (U l) < ⊤) → (∀ l, Win l (V l) < ⊤) →
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        let row Y (l : NativePositionTrimFamilyLabel trim) :=
          l.1.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j z) nativePositionTrimGeometryP
            root dirs keepSource hm Y inputScale orderFactor ζ l.2
        let price (l : Fin (r+1)) (μ : VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) * R^(ordinaryJetOrder (dirs l) + src l) / R^2) *
            Win l ((inputScale l ^ (f l/2)) • μ)
        nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row U - row V) ≤
          448 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ‖orderFactor‖ₑ *
            ENNReal.ofReal θ ^ r * ∑ a, ∏ l, if l = a then price l (U l - V l)
              else max (price l (U l)) (price l (V l)) := by
  classical
  obtain ⟨θ, Γ, κ₁, hθ, hΓ, hκ₁, hTuple⟩ := selectedPositionPlaneConnectedTuple_geometricMassAtRatio_of_inputMass P
  obtain ⟨κ₂, hκ₂, hSigned⟩ := selectedPositionPlaneRetainedSubset_trimmedCoefficientAtRatio_sub_eq_sum P
  refine ⟨θ, Γ, min κ₁ κ₂, hθ, hΓ, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r m f src β hr hm root dirs hDirs hSlots keepSource
    U V _ _ inputScale orderFactor ζ ρ A hρ hReserve Win hU hV trim row price
  let C : ℝ≥0∞ := 448 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ‖orderFactor‖ₑ *
    ENNReal.ofReal θ ^ r
  let M (a l : Fin (r+1)) := if l = a then U l - V l else if l < a then U l else V l
  have hMix (a l : Fin (r+1)) : Win l (M a l) < ⊤ := by
    unfold M
    split
    · refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨hU l, hV l⟩
    · split
      · exact hU l
      · exact hV l
  let mass (Y : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
    nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
      κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row Y)
  have hRow (l : NativePositionTrimFamilyLabel trim) :
      (row U - row V) l = ∑ a, row (M a) l :=
    hSigned i g j z hg hz κ hκ (hcap.trans (min_le_right ..)) l.1 root dirs hDirs hSlots keepSource hm
      U V inputScale orderFactor ζ l.2 hU hV
  have hMass : nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
      κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row U - row V) ≤ ∑ a, mass (M a) := by
    let cost (l : NativePositionTrimFamilyLabel trim) (a : Fin (r+1)) :=
      ENNReal.ofReal (ρ^l.1.degree * (Real.sqrt (R/2))^l.1.degree *
        (R/2)^(ordinaryJetOrder ((trim l.1).directions l.2) + m) / (R/2)^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂(row (M a) l).variation
    calc
      _ ≤ ∑' l, ∑ a, cost l a := by
        unfold nativeJetPlaneFamilyMass
        apply ENNReal.tsum_le_tsum
        intro l
        simp only [cost, ← Finset.mul_sum, hRow l]
        exact mul_le_mul' le_rfl (referenceUV_weightedVariation_finsetSum_le _ (fun a => row (M a) l) _)
      _ = ∑' l, ∑' a, cost l a := by simp only [tsum_fintype (L := SummationFilter.unconditional _)]
      _ = ∑' a, ∑' l, cost l a := ENNReal.tsum_comm
      _ = ∑ a, mass (M a) := by rw [tsum_fintype]; rfl
  refine hMass.trans ?_
  change _ ≤ C * _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (hTuple i g j z hg hz κ hκ (hcap.trans (min_le_left ..))
    β hr hm root dirs hDirs hSlots keepSource (M a) inputScale orderFactor ζ ρ A
    hρ hReserve (hMix a)).trans ?_
  change C * (∏ l, price l (M a l)) ≤ _
  refine mul_le_mul' le_rfl (Finset.prod_le_prod fun l _ => ?_)
  unfold M
  split
  · exact le_rfl
  · split
    · exact le_max_left _ _
    · exact le_max_right _ _

end TiltedIsing.Impl.Reference.Packet7R1
