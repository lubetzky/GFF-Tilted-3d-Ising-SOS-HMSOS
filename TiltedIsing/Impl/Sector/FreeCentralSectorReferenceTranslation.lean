-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorNodalLog
public import TiltedIsing.Impl.Sector.FreeCentralSectorFarGeometry

/-! # Translated reference factors on the free character grid -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix
open scoped Classical Matrix

noncomputable section

/-- Half of the logarithm of the one-node symbol, with the reflection
that takes the Fourier angles to the project's cell coordinates. -/
def freeSectorReferenceLogFactor (H : Matrix (Fin 2) (Fin 2) ℝ) (z : Circle × Circle) : ℝ :=
  Real.log (freeSectorReferenceSymbol H ((z.1 : ℂ), (z.2⁻¹ : Circle))) / 2

/-- The two actual nodes are translated to the node of the same reference
symbol. The logarithm of the free symbol and both half-logarithms have
the same normalization as the positive square root in KSW (9). -/
def freeSectorNodalLogDifference (ρ : OpenDensitySimplex) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (z : Circle × Circle) : ℝ :=
  freeSectorLogSymbol ρ z -
    freeSectorReferenceLogFactor H (z / freeSectorMomentumPoint (freeFermiMomentum ρ)) -
    freeSectorReferenceLogFactor H (z / freeSectorMomentumPoint (-freeFermiMomentum ρ))

private theorem referenceLogFactor_momentumPoint (H : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ × ℝ) :
    freeSectorReferenceLogFactor H (freeSectorMomentumPoint q) =
      Real.log (freeSectorReferenceAngular H ![q.1, -q.2]) / 2 := by
  simp only [freeSectorReferenceLogFactor, freeSectorReferenceAngular, freeSectorMomentumPoint,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Circle.exp_neg, Circle.coe_exp]

/-- Translating a reciprocal product by a node divides its character by the
node character. This equality is exact for both period orders and all twists. -/
theorem freeSector_sum_characterGrid_div (T : RGTorusShape) (θ p : Circle × Circle)
    (f : Circle × Circle → ℝ) :
    (∑ z ∈ freeSectorCharacterGrid T θ, f (z / p)) =
      ∑ z ∈ freeSectorCharacterGrid T (θ / freeSectorPeriodCharacter T p), f z := by
  apply Finset.sum_nbij' (fun z => z / p) (fun z => z * p)
  · intro z hz
    rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply] at hz ⊢
    rw [map_div, hz, freeSectorPeriodHom_apply]
  · intro z hz
    rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply] at hz ⊢
    rw [map_mul, hz, freeSectorPeriodHom_apply, div_mul_cancel]
  · exact fun z _ => div_mul_cancel z p
  · exact fun z _ => mul_div_cancel_right z p
  · exact fun _ _ => rfl

/-- The two translated reference logarithms can be summed on their separate
relative-character grids. This keeps each fixed-symbol application of KSW (9)
in the character belonging to its own node. -/
theorem freeSector_sum_nodalLogDifference (T : RGTorusShape) (θ : Circle × Circle)
    (ρ : OpenDensitySimplex) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ z ∈ freeSectorCharacterGrid T θ, freeSectorNodalLogDifference ρ M z) =
      (∑ z ∈ freeSectorCharacterGrid T θ, freeSectorLogSymbol ρ z) -
        (∑ z ∈ freeSectorCharacterGrid T (θ / freeSectorMomentumCharacter T (freeFermiMomentum ρ)),
          freeSectorReferenceLogFactor M z) -
        ∑ z ∈ freeSectorCharacterGrid T (θ / freeSectorMomentumCharacter T (-freeFermiMomentum ρ)),
          freeSectorReferenceLogFactor M z := by
  simp only [freeSectorNodalLogDifference, Finset.sum_sub_distrib,
    freeSector_sum_characterGrid_div, freeSectorPeriodCharacter_momentumPoint]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. In the angular lift at either node,
subtracting its translated reference log cancels the logarithmic singularity.
The remaining error, before accounting for the smooth opposite node term,
uses one radius and comparison constant for both densities in the compact set. -/
theorem freeSector_nodalLogDifference_add_remote_le (K : Set OpenDensitySimplex)
    (hK : IsCompact K) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ ρ ∈ K, ∀ σ ∈ K, ∀ δ : ℝ,
      (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
      ∀ (q : ℝ × ℝ), 0 < ‖q‖ → ‖q‖ ≤ r₀ → ∀ positive : Bool,
        let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
        let z := freeSectorMomentumPoint (p + q)
        let M := freeSectorNodeHessian σ
        |freeSectorNodalLogDifference ρ M z +
          freeSectorReferenceLogFactor M (z / freeSectorMomentumPoint (-p))| ≤
          C * (‖q‖ + δ) := by
  obtain ⟨r₀, C, hr₀, hC, hlocal⟩ := freeSector_nodal_log_comparison K hK
  refine ⟨r₀, C / 2, hr₀, by positivity, fun ρ hρ σ hσ δ hδ q hq hqr positive => ?_⟩
  let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
  let z := freeSectorMomentumPoint (p + q)
  let M := freeSectorNodeHessian σ
  have hangle : z / freeSectorMomentumPoint p = freeSectorMomentumPoint q := by
    rw [show z = freeSectorMomentumPoint (p + q) from rfl, add_comm,
      freeSectorMomentumPoint_add, mul_div_cancel_right]
  have h := hlocal ρ hρ σ hσ δ hδ q hq hqr positive
  dsimp only at h
  rw [Real.log_pow] at h
  have hlog : freeSectorLogSymbol ρ z =
      Real.log ‖freeDispersion (freeWeights ρ) (p + q)‖ := by
    rw [freeSectorLogSymbol, show z = freeSectorMomentumPoint (p + q) from rfl,
      freeSectorGridSymbol_momentumPoint]
  have hcancel : freeSectorNodalLogDifference ρ M z +
      freeSectorReferenceLogFactor M (z / freeSectorMomentumPoint (-p)) =
        freeSectorLogSymbol ρ z -
          freeSectorReferenceLogFactor M (z / freeSectorMomentumPoint p) := by
    cases positive <;> simp only [p, Bool.false_eq_true, ite_true, ite_false, neg_neg,
      freeSectorNodalLogDifference] <;> ring
  change |freeSectorNodalLogDifference ρ M z +
    freeSectorReferenceLogFactor M (z / freeSectorMomentumPoint (-p))| ≤ (C / 2) * (‖q‖ + δ)
  rw [hcancel, hlog, hangle, referenceLogFactor_momentumPoint]
  rw [show Real.log ‖freeDispersion (freeWeights ρ) (p + q)‖ -
        Real.log (freeSectorReferenceAngular M ![q.1, -q.2]) / 2 =
      (2 * Real.log ‖freeDispersion (freeWeights ρ) (p + q)‖ -
        Real.log (freeSectorReferenceAngular M ![q.1, -q.2])) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by ring)

end

end TiltedIsing.Impl.RG

end
