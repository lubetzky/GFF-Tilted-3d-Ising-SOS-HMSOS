-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstCommonBulk
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarRates
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusReaderEnvelope

/-! # Absolute envelopes for the complete lift-first torus reader -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
variable {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
variable (thin : Bool) (t β : ℝ)
variable (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
variable (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)

/-- The full reader's absolute thin or fat envelope follows the signed
reader's split: the geometric planar lift for small patterns, and the
native torus gas for the remaining patterns (Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
def interfaceRgTorusFullEnvelopeLiftFirst (P : RGTorusPattern T) : ℝ≥0∞ :=
  if hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val) then
    interfaceRgPlanarEnvelopeLiftFirst U thin t β L R
      (interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs)
  else
    interfaceRgTorusExtendableEnvelopeLiftFirst U (by omega : 3 ≤ (n : ℕ)) thin t β L hL R hR T hΛ P

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The complete reader is dominated by its absolute thin and fat envelopes.
-- Their uniform rates also cover the geometric branch without a torus extension.
theorem interfaceRgTorusFullEnvelopeLiftFirst_real_bounds :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
        {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
        (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
        (P : RGTorusPattern T),
        let q₁ := (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn true β β L hL R hR T hΛ P).toReal
        let q₂ := (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn false β β L hL R hR T hΛ P).toReal
        0 ≤ q₁ ∧ 0 ≤ q₂ ∧
        |interfaceRgTorusCoefficientLiftFirst U K hK hn β β hβ L hL R hR T hΛ P| ≤ q₁ + q₂ ∧
        q₁ ≤ Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ)) ∧
        q₂ ≤ Real.exp (η β * (rgTorusPatternSize P : ℝ)) := by
  obtain ⟨η₀, hη₀, h₀⟩ := interfaceRgPlanarEnvelopeLiftFirst_real_bounds U
  obtain ⟨η₁, hη₁, h₁⟩ := interfaceRgTorusExtendableEnvelopeLiftFirst_real_bounds U
  refine ⟨fun β => max (η₀ β) (η₁ β), by simpa only [max_self] using hη₀.max hη₁, ?_⟩
  filter_upwards [h₀, h₁] with β h₀ h₁
  intro hβ n a b hn L hL R hR T hΛ P
  dsimp only
  unfold interfaceRgTorusFullEnvelopeLiftFirst
  by_cases hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val)
  · rw [dite_eq_left hs, dite_eq_left hs]
    obtain ⟨_, hsize, heq⟩ := interfaceRgLiftFirstGeometricLift_spec K hK hn T hΛ P hs
    rw [heq U β β hβ L hL R hR, hsize]
    obtain ⟨ha, hb, hc, hd, he⟩ := h₀ L hL R hR (interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs)
    exact ⟨ha, hb, hc, hd, he.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))⟩
  · rw [dite_eq_right hs, dite_eq_right hs]
    unfold interfaceRgTorusCoefficientLiftFirst
    dsimp only
    rw [dite_eq_right hs]
    obtain ⟨ha, hb, hc, hd, he⟩ := h₁ (by omega : 3 ≤ (n : ℕ)) L hL R hR T hΛ P
    exact ⟨ha, hb, hc, hd, he.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))⟩

end
end TiltedIsing.Impl.RG
