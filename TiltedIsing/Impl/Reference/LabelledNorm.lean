-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import Mathlib.Tactic

/-! # Coefficient masses for the derivative-labelled torus comparison -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Total order of the unit coordinate derivatives on external fermion occurrences. -/
@[expose] def ordinaryJetOrder {f : ℕ} (dirs : Fin f → List (Fin 2)) : ℕ :=
  ∑ l, (dirs l).length

/-- One signed pinned coefficient in the sector of source degree `m`.
Each fermion costs `ρ * √s`, each derivative and source costs `s`,
and the unpinned volume costs `s⁻²` (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
The spatial radius `r` can stay at the incoming scale when the
engineering radius `s` has already been halved. -/
@[expose] noncomputable def nativeJetMass {f m : ℕ}
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ^f * (Real.sqrt s)^f * s^(ordinaryJetOrder dirs + m) / s^2) *
    ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂U.variation

/-- The zero-source case of the labelled coefficient mass. -/
@[expose] noncomputable def ordinaryJetMass {f : ℕ}
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ^f * (Real.sqrt s)^f * s^(ordinaryJetOrder dirs) / s^2) *
    ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂U.variation

@[simp] theorem nativeJetMass_zeroSources {f : ℕ}
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ s r dirs U = ordinaryJetMass T κ ρ s r dirs U := by
  rw [nativeJetMass, Nat.add_zero, ordinaryJetMass]

/-- The sum of the coefficient masses of a chosen signed representation.
In a comparison the index, colours and derivative labels are aligned
before subtraction, and the argument is the family of signed differences. -/
@[expose] noncomputable def nativeJetFamilyMass {I : Type*} {m : ℕ} (f : I → ℕ)
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∑' l, nativeJetMass T κ ρ s r (dirs l) (U l)

/-- The comparison mass satisfies the triangle inequality on aligned signed families. -/
theorem nativeJetFamilyMass_sub_le {I : Type*} {m : ℕ} (f : I → ℕ)
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U V W : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMass f T κ ρ s r dirs (fun l => U l - W l) ≤
      nativeJetFamilyMass f T κ ρ s r dirs (fun l => U l - V l) +
        nativeJetFamilyMass f T κ ρ s r dirs (fun l => V l - W l) := by
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro l
  unfold nativeJetMass
  rw [← mul_add]
  apply mul_le_mul' le_rfl
  let w (x : (Fin (f l) ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i)
  calc
    (∫⁻ x, w x ∂(U l - W l).variation) ≤
        ∫⁻ x, w x ∂((U l - V l).variation + (V l - W l).variation) := by
      apply lintegral_mono' _ le_rfl
      rw [show U l - W l = (U l - V l) + (V l - W l) by abel]
      exact VectorMeasure.variation_add_le
    _ = _ := lintegral_add_measure _ _ _

end TiltedIsing.Impl.Reference.Packet7R1
