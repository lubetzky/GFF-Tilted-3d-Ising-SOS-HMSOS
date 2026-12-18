-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
public import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import TiltedIsing.Impl.Reference.PositionTorusDiracTrim
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation

/-! # Carry contraction in the presence of local contact atoms -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Local contact atoms give zero Taylor remainder at an admissible
period. Thus the carry contracts the full prepared row family by the
irrelevant-row rate when every relevant input row is a contact atom. -/
theorem selectedFiniteWindowLocalizedCarry_mass_le_of_atomicContacts
    (w : Window) (g κ ρ : ℝ) (j : ℕ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    {I : Type*} (f : I → ℕ) {m : ℕ} (hm : m ≤ 2)
    (hf : ∀ i, 0 < f i) (he : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (U : ∀ i, VM (f i) m)
    (hAtom : ∀ i, ¬ 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m) →
      ∃ z, U i = VectorMeasure.dirac 0 z) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let trim (i : I) := nativePositionTrimOfPositiveAtMostTwo (dirs i) (he i) (hf i) hm
    let ζ := 1 + zAt w g (j+1)
    1 < R*T → ‖ζ⁻¹‖ ≤ 201/200 →
    nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R (by positivity)) ζ U) ≤
      (51/100 : ℝ≥0∞) * nativeJetFamilyMass f T κ ρ R R dirs U := by
  intro T R trim ζ hRT hζ
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  unfold nativeJetFamilyMass
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  change (∑' b : (trim i).Branch, nativeJetMass T κ ρ (R/2) (R/2) ((trim i).directions b)
    (ζ⁻¹^(f i/2) • (trim i).measure (nativePositionTrimGeometryT T R hR) (U i) b)) ≤ _
  by_cases h : 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m)
  · have hKeep : trim i = .keep h := by
      generalize trim i = τ
      cases τ <;> first | rfl | omega
    rw [hKeep]
    change (∑' _ : Unit, nativeJetMass T κ ρ (R/2) (R/2) (dirs i) (ζ⁻¹^(f i/2) • U i)) ≤ _
    rw [tsum_fintype, Fintype.sum_unique]
    refine le_trans ?_ (nativeLabelled_pretrimCarry_le_of_smallDisc (he i) (dirs i) h T κ ρ R
      hρ hR ζ⁻¹ hζ (U i))
    let : Nonempty (Fin (f i) ⊕ Fin m) := ⟨.inl ⟨0,hf i⟩⟩
    unfold nativeJetMass
    exact mul_le_mul' le_rfl (lintegral_mono (referencePlanar_scaledTorusSteinerWeight_mono
      T (R/2) R κ hT (half_pos hR) hR (div_le_self hR.le (by norm_num)) hκ))
  · obtain ⟨z,hz⟩ := hAtom i h
    have hzero (b : (trim i).Branch) :
        (trim i).measure (nativePositionTrimGeometryT T R hR) (U i) b = 0 := by
      rw [hz]
      exact nativePositionTorusTrim_measure_dirac_eq_zero (trim i) h T R hR hRT z b
    simp only [hzero, smul_zero, nativeJetMass, VectorMeasure.variation_zero, lintegral_zero_measure,
      mul_zero, tsum_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
