-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusDiracTrim
public import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Carry mass in the marked torus column -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The small step-ratio bound supplies the inverse divisor required by
the marked carry at that depth. -/
theorem nativeDivisor_inv_norm_le_of_smallStepRatio
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/201) :
    ‖(nativeDivisor D g j)⁻¹‖ ≤ 201/200 :=
  norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz)

/-- Every carried or Wick label of the common shell is an irrelevant
label in the outgoing degree and derivative convention. -/
theorem nativePositionShellLabel_irrelevant_of_not_contact
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (m : Fin 2)
    (l : NativePositionShellLabel labels (C := C) m)
    (hl : ∀ c : C m, l ≠ .contact c) :
    NativePositionIrrelevantLabel (nativePositionShellWordLabels labels contacts) m l := by
  cases l with
  | carry i b => exact (nativePositionCarryTrim labels i).irrelevant b
  | wick r p K hK b =>
    exact (K.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)).irrelevant b
  | contact c => exact (hl c rfl).elim

/-- On irrelevant words and relevant Dirac atoms, the carry of the torus
rows at the small-disc divisor guard costs at most (51/100). -/
theorem nativePositionShellRowsT_carry_mass_le_of_smallDisc
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hAtom : ∀ i, ¬ NativePositionIrrelevantLabel labels m i → ∃ z, U m i = VectorMeasure.dirac 0 z) :
    let R := ((2 : ℝ)^j)⁻¹
    let T := (packet7InitialRadius D/2)*L
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
    1 < R*T → ‖ζ⁻¹ * d‖ ≤ 201/200 →
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsT labels contacts D g j L U a
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ (R/2) (R/2) (new.directions m l) (rows m l)
    (∑' i : I m, ∑' b, mass (.carry i b)) ≤
      (51/100 : ℝ≥0∞) * nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m) (U m) := by
  intro R T d ζ hRT hDiv new rows mass
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT : 0 < T := Fact.out
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : NativePositionIrrelevantLabel labels m i
  · let trim := nativePositionCarryTrim labels i
    let k := labels.degree m i / 2
    change (∑' b : trim.Branch, nativeJetMass T κ ρ (R/2) (R/2)
      (trim.directions b) (ζ⁻¹^k • trim.measure
        (nativePositionTrimGeometryT T R hR) (d^k • U m i) b)) ≤ _
    rw [show trim = .keep hi from nativePositionCarryTrim_eq_keep labels m i hi]
    change (∑' _ : Unit, nativeJetMass T κ ρ (R/2) (R/2)
      (labels.directions m i) (ζ⁻¹^k • (d^k • U m i))) ≤ _
    rw [tsum_fintype, Fintype.sum_unique]
    rw [smul_smul, ← mul_pow]
    refine le_trans ?_ (nativeLabelled_pretrimCarry_le_of_smallDisc (labels.even m i)
      (labels.directions m i) hi T κ ρ R hρ hR (ζ⁻¹ * d) hDiv (U m i))
    let _ : Nonempty (Fin (labels.degree m i) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m i⟩⟩
    unfold nativeJetMass
    refine mul_le_mul' le_rfl ?_
    exact lintegral_mono (referencePlanar_scaledTorusSteinerWeight_mono T (R/2) R κ
      hT (half_pos hR) hR (div_le_self hR.le (by norm_num)) hκ)
  · obtain ⟨z, hz⟩ := hAtom i hi
    have h0 (b : (nativePositionCarryTrim labels i).Branch) : mass (.carry i b) = 0 := by
      dsimp only [mass]
      rw [show rows m (.carry i b) = 0 from
        nativePositionShellRowsT_carry_dirac_eq_zero labels contacts D g j L hRT U a m i hi z hz b]
      simp [nativeJetMass, VectorMeasure.variation_zero]
    simp only [h0, tsum_zero, zero_le]

end TiltedIsing.Impl.Reference.Packet7R1
