-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorTheta
public import TiltedIsing.Impl.Sector.FreeCentralSectorPrecision

/-! # Extension of the free Fourier-product comparison to singular characters -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped Classical

noncomputable section

/-- The normalized norm of the full free Fourier product. -/
def freeSectorNormalizedGridProduct (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) : ℝ :=
  Real.exp (-(freeSectorVolume T * freeSectorPressure ρ)) *
    ‖∏ z ∈ freeSectorCharacterGrid T θ, freeSectorGridSymbol ρ z‖

/-- The two theta factors for the conjugate nodes of the free symbol. -/
def freeSectorThetaProduct (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) : ℝ :=
  let τ := freeSectorConformalShape T ρ
  let p := freeFermiMomentum ρ
  freeSectorThetaCorrection (θ / freeSectorMomentumCharacter T p) τ *
    freeSectorThetaCorrection (θ / freeSectorMomentumCharacter T (-p)) τ

private theorem circle_dist_div_one (z w : Circle) : dist (z / w) 1 = dist z w := by
  change dist ((z / w : Circle) : ℂ) (1 : ℂ) = dist (z : ℂ) (w : ℂ)
  rw [dist_eq_norm, dist_eq_norm, Circle.coe_div, ← div_self w.coe_ne_zero, ← sub_div]
  rw [norm_div, Circle.norm_coe, div_one]

private theorem character_dist_div_one (z w : Circle × Circle) : dist (z / w) 1 = dist z w := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact congrArg₂ max (circle_dist_div_one z.1 w.1) (circle_dist_div_one z.2 w.2)

private theorem character_dist_le_two (z w : Circle × Circle) : dist z w ≤ 2 := by
  have h (x y : Circle) : dist x y ≤ 2 := by
    change dist (x : ℂ) (y : ℂ) ≤ 2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_eq (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)
  rw [Prod.dist_eq]
  exact max_le (h z.1 w.1) (h z.2 w.2)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The product of the two theta
corrections is uniformly bounded by the product of the two distances
to the singular characters. Compact density set and shape bound
precede the constant and all moving data. -/
theorem freeSectorThetaProduct_le (K : Set OpenDensitySimplex) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ θ : Circle × Circle,
        freeSectorThetaProduct T ρ θ ≤
          C * dist θ (freeSectorMomentumCharacter T (freeFermiMomentum ρ)) *
            dist θ (freeSectorMomentumCharacter T (-freeFermiMomentum ρ)) := by
  obtain ⟨S, hS, hup, hmem⟩ := freeSectorConformalShape_mem_compact K hK H
  obtain ⟨C, hC, hbound⟩ := freeSectorThetaCorrection_le S hS hup
  refine ⟨C ^ 2, by positivity, fun T hT ρ hρ θ => ?_⟩
  let τ := freeSectorConformalShape T ρ
  let ζ := freeSectorMomentumCharacter T (freeFermiMomentum ρ)
  let ξ := freeSectorMomentumCharacter T (-freeFermiMomentum ρ)
  have hτ : τ ∈ S := hmem T hT ρ hρ
  have hζ := hbound τ hτ (θ / ζ)
  have hξ := hbound τ hτ (θ / ξ)
  rw [character_dist_div_one] at hζ hξ
  change freeSectorThetaCorrection (θ / ζ) τ * freeSectorThetaCorrection (θ / ξ) τ ≤
    C ^ 2 * dist θ ζ * dist θ ξ
  exact (mul_le_mul hζ hξ (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The remaining off-singular
comparison at each fixed positive separation from both node characters.
The lower separation and compact density and shape bounds are fixed
before the size threshold, which is uniform in the remaining moving data. -/
def FreeSectorOffSingularThetaComparisonStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ H ε r : ℝ, 0 < ε → 0 < r →
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ θ : Circle × Circle,
        r ≤ dist θ (freeSectorMomentumCharacter T (freeFermiMomentum ρ)) →
        r ≤ dist θ (freeSectorMomentumCharacter T (-freeFermiMomentum ρ)) →
        |freeSectorNormalizedGridProduct T ρ θ - freeSectorThetaProduct T ρ θ| ≤ ε

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Uniform absolute comparison
on the full boundary-character torus, including the singular characters.
The tolerance, compact density set and shape bound precede the threshold. -/
def FreeSectorThetaComparisonStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ H ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ θ : Circle × Circle,
        |freeSectorNormalizedGridProduct T ρ θ - freeSectorThetaProduct T ρ θ| ≤ ε

/-- The uniform smallness of both terms near a singular character
extends an off-singular comparison to every character, with an absolute error. -/
theorem freeSectorThetaComparisonStatement_of_offSingular
    (hoff : FreeSectorOffSingularThetaComparisonStatement) : FreeSectorThetaComparisonStatement := by
  intro K hK H ε hε
  obtain ⟨A, hA, N₁, hgrid⟩ := freeSectorGridProduct_le K hK H
  obtain ⟨B, hB, htheta⟩ := freeSectorThetaProduct_le K hK H
  let r := ε / (2 * (A + B))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨N₂, h₂⟩ := hoff K hK H ε r hε hr
  refine ⟨max N₁ N₂, fun T hN hT ρ hρ θ => ?_⟩
  let p := freeFermiMomentum ρ
  let a := dist θ (freeSectorMomentumCharacter T p)
  let b := dist θ (freeSectorMomentumCharacter T (-p))
  by_cases hfar : r ≤ a ∧ r ≤ b
  · exact h₂ T ((le_max_right _ _).trans hN) hT ρ hρ θ hfar.1 hfar.2
  · have hab : a * b ≤ 2 * r := by
      have ha : 0 ≤ a := dist_nonneg
      have hb : 0 ≤ b := dist_nonneg
      have ha₂ : a ≤ 2 := character_dist_le_two _ _
      have hb₂ : b ≤ 2 := character_dist_le_two _ _
      rcases not_and_or.mp hfar with h | h
      · exact (mul_le_mul (le_of_not_ge h) hb₂ hb hr.le).trans_eq (mul_comm _ _)
      · exact mul_le_mul ha₂ (le_of_not_ge h) hb (by norm_num)
    have hZ : freeSectorNormalizedGridProduct T ρ θ ≤ A * (a * b) := by
      simpa only [freeSectorNormalizedGridProduct, a, b, p, mul_assoc] using
        hgrid T ((le_max_left _ _).trans hN) hT ρ hρ θ
    have hF : freeSectorThetaProduct T ρ θ ≤ B * (a * b) := by
      simpa only [a, b, p, mul_assoc] using htheta T hT ρ hρ θ
    have hZ₀ : 0 ≤ freeSectorNormalizedGridProduct T ρ θ :=
      mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have hF₀ : 0 ≤ freeSectorThetaProduct T ρ θ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ freeSectorNormalizedGridProduct T ρ θ + freeSectorThetaProduct T ρ θ := by
        simpa only [abs_of_nonneg hZ₀, abs_of_nonneg hF₀] using
          abs_sub (freeSectorNormalizedGridProduct T ρ θ) (freeSectorThetaProduct T ρ θ)
      _ ≤ (A + B) * (a * b) := (add_le_add hZ hF).trans_eq (add_mul _ _ _).symm
      _ ≤ (A + B) * (2 * r) := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = ε := by
        dsimp [r]
        field_simp [(add_pos hA hB).ne']

end

end TiltedIsing.Impl.RG

end
