-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactVariation
import TiltedIsing.Impl.Reference.PositionKineticContactDifference

/-! # Signed coefficient convergence from comparison of the contact rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A vanishing difference of the torus contact blocks transfers a signed
coefficient limit from the comparison block to the actual block. The
positive engineering weight at the observed label is independent of period. -/
theorem nativePositionContact_tendsto_of_comparisonMass
    {X : Type*} {l : Filter X} {C : Fin 2 → Type*}
    (labels : NativePositionWordLabels C) (m : Fin 2) (lab : C m)
    (T : X → ℝ) (κ ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (a b : X → ∀ n, C n → ℂ) {v : ℂ}
    (hT : ∀ᶠ x in l, 0 < R * T x)
    (hCmp : Tendsto (fun x =>
      nativeJetFamilyMassAt (labels.degree m) (T x) κ ρ R R (labels.directions m)
        (nativePositionContactAtoms labels (a x) m - nativePositionContactAtoms labels (b x) m))
      l (𝓝 0))
    (hb : Tendsto (fun x => b x m lab) l (𝓝 v)) :
    Tendsto (fun x => a x m lab) l (𝓝 v) := by
  let weight := nativeJetContactWeight m.val ρ R (labels.directions m lab)
  let mass x :=
    nativeJetFamilyMassAt (labels.degree m) (T x) κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels (a x) m - nativePositionContactAtoms labels (b x) m)
  have hw : 0 < weight := by
    unfold weight nativeJetContactWeight
    exact lt_max_of_lt_right (by positivity)
  have hwInv : ENNReal.ofReal weight⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hUpper : Tendsto (fun x => ENNReal.ofReal weight⁻¹ * mass x) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hCmp (Or.inr hwInv)
  have hDiff : Tendsto (fun x => a x m lab - b x m lab) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hT] with x hx
    letI : Fact (0 < R*T x) := ⟨hx⟩
    have hterm : ENNReal.ofReal weight * ‖a x m lab - b x m lab‖ₑ ≤ mass x := by
      dsimp only [mass]
      rw [nativeJetFamilyMassAt, dite_eq_left hx,
        nativePositionContactAtoms_torus_differenceMass_eq]
      exact ENNReal.le_tsum (f := fun L : C m =>
        ENNReal.ofReal (nativeJetContactWeight m.val ρ R (labels.directions m L)) *
          ‖a x m L - b x m L‖ₑ) lab
    calc
      _ = ENNReal.ofReal weight⁻¹ *
            (ENNReal.ofReal weight * ‖a x m lab - b x m lab‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),
          inv_mul_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hterm
  simpa only [sub_add_cancel, zero_add] using hDiff.add hb

end TiltedIsing.Impl.Reference.Packet7R1
