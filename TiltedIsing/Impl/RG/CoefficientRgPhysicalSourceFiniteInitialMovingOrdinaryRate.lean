-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingOrdinaryTuple

/-! # Smallness of the ordinary-input part of the moving ultraviolet series -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- A uniform positive interaction budget can be spent on the part of the
marked series containing an interaction input. If its rooted rate is
`δ`, amplifying its activity by `b / δ` pays for the distinguished
ordinary input. Both the pin and the input-size reserve are retained
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_movingOrdinaryMarkedSeries_le_of_interactionRate
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (a : RGTorusPattern T → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (v η : ℝ) (hv : 0 < v) (hη : 0 ≤ η)
    (G δ b K H : ℝ≥0∞) (hδ : δ ≠ 0) (hδb : δ ≤ b)
    (hb : b ≠ ⊤) (hH : H ≠ ⊤) (hleg : (∑' x, leg x) ≤ H)
    (hrow : ∀ x, (∑' z, k x z) ≤ G)
    (hi : ∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      a P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ δ)
    (mass : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) → ℝ≥0∞) :
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let reserve (x : TorusFirstTreesInput T F) :=
      ENNReal.ofReal (Real.exp (η * (support x).card)) *
        torusFirstTreesCombinedActivity w y A a K x
    let E := (ENNReal.ofReal (Real.exp (2 * η)) * K) *
      ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * v))
    let B := (b + 3 * E) / (1 - 4 * (G * (b + 3 * E) / ENNReal.ofReal v))
    B ≠ ⊤ →
    (∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F),
      mass ⟨r, p⟩ ≤ firstTreePatternTupleWeight support reserve k p *
        ∑ j, ∑ x ∈ support (p j), leg x) →
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      if ∃ j P, i.2 j = Sum.inl P then mass i / ((i.1+1).factorial : ℝ≥0∞) else 0) ≤
        (B * H / b) * δ := by
  intro support reserve E B hB htuple
  have hδtop := ne_top_of_le_ne_top hb hδb
  have hb0 : b ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hδ) hδb).ne'
  let scale := b / δ
  have hscale : 1 ≤ scale := (ENNReal.le_div_iff_mul_le (Or.inl hδ) (Or.inl hδtop)).2
    (by simpa using hδb)
  have hscaleδ : scale * δ = b := by
    dsimp only [scale]
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hδ hδtop, mul_one]
  have hi' x : (∑' P, if x ∈ rgTorusPatternSupport P then
      (scale * a P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ b := by
    calc
      _ = scale * (∑' P, if x ∈ rgTorusPatternSupport P then
        a P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
          (rgTorusPatternSupport P) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro P
        split_ifs <;> simp [mul_assoc]
      _ ≤ scale * δ := mul_le_mul_of_nonneg_left (hi x) bot_le
      _ = b := hscaleδ
  let a' (P : RGTorusPattern T) :=
    ENNReal.ofReal (Real.exp (η * (rgTorusPatternSupport P).card)) * a P
  let K' := ENNReal.ofReal (Real.exp (2 * η)) * K
  have hreserve :
      reserve = torusFirstTreesCombinedActivity w y A a' K' := by
    funext x
    cases x with
    | inl P => rfl
    | inr e =>
      have hcard : (support (.inr e)).card = 2 := by
        change (rgTorusEdgeOrbitSupport e.val).card = 2
        rw [← torusFirstTrees_freeSourcePattern_support, rgTorusPatternSupport_card,
          torusFirstTrees_freeSourcePattern_size]
      unfold reserve torusFirstTreesCombinedActivity K'
      rw [hcard]
      push_cast
      rw [mul_comm η 2, mul_assoc]
  have hroot x : firstTreePatternSeries support
      (torusFirstTreesCombinedActivity w y A (fun P => scale * a' P) K') k x ≤ B := by
    have heq : torusFirstTreesCombinedActivity (F := F) w y A (fun P => scale * a' P) K' =
        (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) *
          torusFirstTreesCombinedActivity w y A (fun P => scale * a P) K p) := by
      funext p
      cases p with
      | inl P => simp only [a', torusFirstTreesCombinedActivity]; ac_rfl
      | inr e =>
        exact (congrFun hreserve (Sum.inr e)).symm
    rw [heq]
    exact torusFirstTrees_combinedReservedSeries_le_of_interactionRooted F w y hy A
      ρ hρ hρ₁ hA (fun P => scale * a P) k v η hv hη G b K hrow hi' x
  rw [hreserve] at htuple
  have h := torusFirstTrees_movingOrdinaryMarkedSeries_mul_le_of_scaledRooted w y A a' K'
    scale hscale k hk leg B H hB hH hleg mass hroot htuple
  let S := ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    if ∃ j P, i.2 j = Sum.inl P then mass i / ((i.1+1).factorial : ℝ≥0∞) else 0
  change scale * S ≤ B * H at h
  change S ≤ (B * H / b) * δ
  have hcancel : b⁻¹ * (δ * scale) = 1 := by
    rw [mul_comm δ scale, hscaleδ, ENNReal.inv_mul_cancel hb0 hb]
  calc
    S = b⁻¹ * (δ * (scale * S)) := by rw [← mul_assoc δ scale, ← mul_assoc, hcancel, one_mul]
    _ ≤ b⁻¹ * (δ * (B * H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h bot_le) bot_le
    _ = (B * H / b) * δ := by rw [div_eq_mul_inv]; ac_rfl

end TiltedIsing.Impl.RG
