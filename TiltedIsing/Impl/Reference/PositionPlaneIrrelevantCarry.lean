-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import TiltedIsing.Impl.Reference.LabelledPretrimCarry
import TiltedIsing.Impl.Reference.LabelledContacts
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import Mathlib.Tactic

/-! # The contracting uncontracted part of the plane remainder -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- An irrelevant input is kept on its original label by the common carry. -/
theorem nativePositionCarryTrim_eq_keep
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (m : Fin 2) (l : I m)
    (h : 3 ≤ labels.degree m l / 2 + (ordinaryJetOrder (labels.directions m l) + m.val)) :
    nativePositionCarryTrim labels l = .keep h := by
  generalize nativePositionCarryTrim labels l = trim
  cases trim <;> first | rfl | omega

/-- The common carry on the irrelevant plane labels costs at most
(3/5) in the stored outgoing weight. The degree estimate is shared
with the torus pretrim carry, and shrinking the spatial radius only
decreases the plane weight. -/
theorem nativePositionPlaneIrrelevantCarry_mass_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (hf : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (hIrr : ∀ i, 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m))
    (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ)
    (hDiv : ‖ζ⁻¹ * d‖ ≤ 17/16)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    let trim (i : I) : NativePositionTrim (f i) m (dirs i) := .keep (hIrr i)
    nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ
        (fun i => d^(f i/2) • U i)) ≤
      (3/5 : ℝ≥0∞) * nativeJetPlaneFamilyMass f κ ρ R R dirs U := by
  intro trim
  let : Fact (0 < R * (1 : ℝ)) := ⟨by simpa using hR⟩
  unfold nativeJetPlaneFamilyMass
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let k := f i / 2
  let l := ordinaryJetOrder (dirs i) + m
  let F (r : ℝ) := ρ^(f i) * (Real.sqrt r)^(f i) * r^l / r^2
  let scalar := (ζ⁻¹ * d)^k
  let hSlots : Nonempty (Fin (f i) ⊕ Fin m) := ⟨.inl ⟨0, hf i⟩⟩
  let _ := hSlots
  let unit : VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ :=
    VectorMeasure.dirac 0 1
  have hCoeff : ENNReal.ofReal (F (R/2)) * ‖scalar‖ₑ ≤
      (3/5 : ℝ≥0∞) * ENNReal.ofReal (F R) := by
    have h := nativeLabelled_pretrimCarry_le (hEven i) (dirs i) (hIrr i) 1 κ ρ R hρ hR
      (ζ⁻¹ * d) hDiv unit
    change nativeJetMass 1 κ ρ (R/2) R (dirs i) (scalar • unit) ≤ _ at h
    rw [nativeJetMass_smul_eq] at h
    dsimp only [unit] at h
    simp only [nativeJetMass_dirac_contact hSlots, enorm_one, mul_one] at h
    rw [mul_comm ‖scalar‖ₑ] at h
    exact h
  have hSpatial (x : (Fin (f i) ⊕ Fin m) → ℝ × ℝ) :
      referencePlanar_steinerWeight κ ((R/2) • x) ≤ referencePlanar_steinerWeight κ (R • x) := by
    rw [show (R/2) • x = (1/2 : ℝ) • (R • x) by
      rw [smul_smul]
      congr 1
      ring]
    exact referencePlanar_p115_steinerWeight_smul_le _ _ (by norm_num) (by norm_num) hκ _
  change (∑' _ : Unit, ENNReal.ofReal (F (R/2)) *
    ∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x)
      ∂((ζ⁻¹^k) • ((d^k) • U i)).variation) ≤
    (3/5 : ℝ≥0∞) * (ENNReal.ofReal (F R) *
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U i).variation)
  rw [tsum_fintype, Fintype.sum_unique, smul_smul, ← mul_pow,
    VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul' hCoeff (lintegral_mono hSpatial)

end TiltedIsing.Impl.Reference.Packet7R1
