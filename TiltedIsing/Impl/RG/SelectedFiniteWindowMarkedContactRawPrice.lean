-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRunningContactCap
import TiltedIsing.Impl.Reference.NativeColumnBareContact
import Mathlib.Tactic

/-! # The raw degree reserve pays the signed one-mark contact series -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A normalized marked contact has two fields whenever it is nonzero,
so its outgoing divisor costs one inverse factor. -/
private theorem markedContact_enorm_le_raw_of_divisor
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs)
    (T κ a R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (ν : VM f 1) (lab : NativePositionLocalLabel 1) :
    ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ ν lab‖ₑ ≤
      (‖ζ⁻¹‖ₑ * ENNReal.ofReal ((a^2)⁻¹)) * nativeJetMass T κ a R R dirs ν := by
  classical
  have h₂ : nativePositionLocalWordLabels.degree 1 lab = 2 := rfl
  by_cases hf : f = 2
  · subst f
    have hScale : nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ ν lab =
        ζ⁻¹ * nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β 1 ν lab := by
      unfold nativePositionContactAmplitude
      rw [dite_eq_left h₂.symm, dite_eq_left h₂.symm]
      simp only [inv_one, one_mul, show (2 : ℕ)/2 = 1 by decide, pow_one]
    rw [hScale, enorm_mul, mul_assoc]
    exact mul_le_mul' le_rfl (nativePositionMarkedContactAmplitudeT_enorm_le_of_mass trim
      T κ R a hR hκ ha β ν lab)
  · unfold nativePositionContactAmplitude
    rw [dite_eq_right (by simpa only [h₂] using hf), enorm_zero]
    exact zero_le

/-- The pointwise grouped raw price pays the canonical marked contact
with the same ordered cut index and the already chosen outgoing ratio. -/
theorem finiteWindowGroupedMarkedRestoredTerm_enorm_le_of_rawPrice
    (w : Window) (g : ℝ) (j : ℕ) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (p : Σ r : ℕ, FiniteWindowFirstCutIndex r) (lab : NativePositionLocalLabel 1)
    (e : ℝ≥0∞) :
    let T := packet7InitialRadius w.D/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    haveI : Fact (0 < T) := ⟨hT⟩
    haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let dirs := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2
    let ν := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
    nativeJetMass T κ a R R (K.directions dirs) ν ≤ e →
    ‖finiteWindowGroupedMarkedRestoredTerm w g j U col lab p‖ₑ ≤
      (‖(1 + zAt w g (j+1))⁻¹‖ₑ * ENNReal.ofReal ((a^2)⁻¹)) * e := by
  intro T R hR hT K dirs ν he
  have : Fact (0 < T) := ⟨hT⟩
  have : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  have : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  exact (markedContact_enorm_le_raw_of_divisor (K.trim dirs (nativePositionSourceDegree_le 1))
    T κ a R hR hκ ha K.colors (1 + zAt w g (j+1)) ν lab).trans (mul_le_mul' le_rfl he)

/-- Finite raw mass on the prepared first-source cuts ensures absolute
summability of every signed restored contact before the aggregate cap. -/
theorem finiteWindowGroupedMarkedRestoredTerm_summable_of_rawMass
    (w : Window) (g : ℝ) (j : ℕ) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (lab : NativePositionLocalLabel 1) :
    let T := packet7InitialRadius w.D/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    haveI : Fact (0 < T) := ⟨hT⟩
    haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let price (p : Σ r : ℕ, FiniteWindowFirstCutIndex r) :=
      let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
      let dirs := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2
      let ν := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
      nativeJetMass T κ a R R (K.directions dirs) ν
    (∑' p, price p) < ⊤ → Summable (finiteWindowGroupedMarkedRestoredTerm w g j U col lab) := by
  intro T R hR hT price hMass
  apply Summable.of_norm
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  let c := ‖(1 + zAt w g (j+1))⁻¹‖ₑ * ENNReal.ofReal ((a^2)⁻¹)
  have hFinite : c < ⊤ := by dsimp only [c]; finiteness
  apply ne_top_of_lt
  calc
    _ ≤ ∑' p, c * price p := ENNReal.tsum_le_tsum fun p =>
      finiteWindowGroupedMarkedRestoredTerm_enorm_le_of_rawPrice w g j κ a hκ ha U col p lab (price p) le_rfl
    _ = c * ∑' p, price p := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top hFinite hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
