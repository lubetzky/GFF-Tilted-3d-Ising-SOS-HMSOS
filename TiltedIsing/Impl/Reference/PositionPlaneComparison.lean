-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledComparisonNorm
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner

/-! # Placing a plane family in the comparison carrier -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The plane family mass uses the same engineering factors as the
torus comparison, with the full plane Steiner weight at radius (r). -/
@[expose] noncomputable def nativeJetPlaneFamilyMass {I : Type*} {m : ℕ}
    (f : I → ℕ) (κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∑' l, ENNReal.ofReal (ρ^(f l) * (Real.sqrt s)^(f l) * s^(ordinaryJetOrder (dirs l) + m) / s^2) *
    ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U l).variation

/-- Projecting the weight at fixed period costs no mass. The coefficient
measures still live on the original plane positions. -/
theorem nativeJetFamilyMassAt_le_plane {I : Type*} {m : ℕ}
    (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (T κ ρ s r : ℝ) (hκ : 0 ≤ κ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMassAt f T κ ρ s r dirs U ≤ nativeJetPlaneFamilyMass f κ ρ s r dirs U := by
  unfold nativeJetFamilyMassAt
  split
  · rename_i h
    have : Fact (0 < r*T) := ⟨h⟩
    unfold nativeJetFamilyMass nativeJetPlaneFamilyMass
    refine ENNReal.tsum_le_tsum fun l => ?_
    unfold nativeJetMass
    apply mul_le_mul' le_rfl
    have := hSlots l
    exact lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar (r*T) κ hκ (r • x)
  · exact zero_le

/-- A finite plane family embeds for every period by keeping each
signed measure exactly as it was stored on the plane. -/
@[expose] noncomputable def nativeJetPlaneFamilyAtPeriod {I : Type*} {m : ℕ}
    (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (T κ ρ s r : ℝ) (hκ : 0 ≤ κ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : nativeJetPlaneFamilyMass f κ ρ s r dirs U < ⊤) :
    nativeJetFiniteFamilies m f T κ ρ s r dirs :=
  ⟨U, (nativeJetFamilyMassAt_le_plane f hSlots T κ ρ s r hκ dirs U).trans_lt hU⟩

end TiltedIsing.Impl.Reference.Packet7R1
