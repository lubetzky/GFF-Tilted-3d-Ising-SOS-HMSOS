-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityQuarticExchange
import Mathlib.Tactic

/-! # Extracting the actual local quartic coefficient

Localization identifies external positions while retaining
color and flavor. The Berezin integral on the resulting four generators
extracts precisely `ψb,+ ψw,+ ψb,- ψw,-`, with its normalization.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The local four-generator coefficient, obtained by identifying the
positions of the actual external fields and keeping their flavors. -/
@[expose] noncomputable def diracLocalQuarticCoordinate {n : ℕ} (χ : Fin n → Fin 2) :
    Algebra n →ₗ[ℂ] ℂ :=
  (berezin 2).comp (ExteriorAlgebra.map (gaussianGeneratorMap χ χ)).toLinearMap

theorem diracLocalExchange_pair (i : Fin 2) :
    ExteriorAlgebra.map (diracSelectiveExchange (fun j : Fin 2 => j = 0) (fun _ => 1))
      (pair i i) = if i = 0 then -pair i i else pair i i := by
  change ExteriorAlgebra.map _
    (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
  simp only [map_mul, ExteriorAlgebra.map_apply_ι, diracSelectiveExchange_black,
    diracSelectiveExchange_white, one_smul]
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact generator_anticommute 2 _ _
  · simp only [hi, ite_false]
    rfl

/-- The determinant sign of the local exchange is derived by applying
the general Berezin transformation to the actual normalized quartic. -/
theorem diracLocalExchange_berezin (F : Algebra 2) :
    berezin 2 (ExteriorAlgebra.map
      (diracSelectiveExchange (fun j : Fin 2 => j = 0) (fun _ => 1)) F) = -berezin 2 F := by
  let t := diracSelectiveExchange (fun j : Fin 2 => j = 0) (fun _ => 1)
  have hQ : berezin 2 (pair 0 0 * pair 1 1) = 1 := by
    simpa [List.ofFn_succ] using berezin_diagonal_pairs 2
  have htQ : ExteriorAlgebra.map t (pair 0 0 * pair 1 1) = -(pair 0 0 * pair 1 1) := by
    simp only [map_mul, t, diracLocalExchange_pair]
    norm_num
  have hd := diracBerezin_map_linear t (pair 0 0 * pair 1 1)
  rw [htQ, map_neg, hQ, mul_one] at hd
  rw [diracBerezin_map_linear, ← hd, neg_one_mul]

/-- Local quartic extraction is odd under the actual plus exchange. -/
theorem diracLocalQuarticCoordinate_exchange {n : ℕ}
    (χ : Fin n → Fin 2) (F : Algebra n) :
    diracLocalQuarticCoordinate χ
      (ExteriorAlgebra.map (diracSelectiveExchange (fun i => χ i = 0) (fun _ => 1)) F) =
        -diracLocalQuarticCoordinate χ F := by
  have hm : (gaussianGeneratorMap χ χ).comp
      (diracSelectiveExchange (fun i => χ i = 0) (fun _ => 1)) =
      (diracSelectiveExchange (fun j : Fin 2 => j = 0) (fun _ => 1)).comp
        (gaussianGeneratorMap χ χ) := by
    apply diracGenerator_linear_ext
    · intro i
      simp only [LinearMap.comp_apply, diracSelectiveExchange_black,
        gaussianGeneratorMap_black]
      by_cases hi : χ i = 0 <;> simp [hi]
    · intro i
      simp only [LinearMap.comp_apply, diracSelectiveExchange_white,
        gaussianGeneratorMap_white]
      by_cases hi : χ i = 0 <;> simp [hi]
  simp only [diracLocalQuarticCoordinate, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hm,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, diracLocalExchange_berezin]

/-- The source local quartic coefficient in a finite reference volume,
at the indicated order in the formal coupling. -/
@[expose] noncomputable def diracFiniteLocalQuartic {Site : Type*} [Fintype Site] {n : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (position : Site → ℤ × ℤ)
    (E : (Site × Fin 2) ≃ Fin n) (order : ℕ) : ℂ :=
  diracLocalQuarticCoordinate (fun i => (E.symm i).2)
    (diracConnectedCoefficient (diracFiniteReferenceCovariance D J position E)
      (diracShiftedInteraction (fun x flavor => E (x, flavor))) order)

/-- Every even formal coefficient of the actual local quartic vanishes.
The oddness is deduced from exchange, rather than built into the coefficient. -/
theorem diracFiniteLocalQuartic_even_eq_zero {Site : Type*} [Fintype Site] {n : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (position : Site → ℤ × ℤ)
    (E : (Site × Fin 2) ≃ Fin n) (order : ℕ) (horder : Even order) :
    diracFiniteLocalQuartic D J position E order = 0 := by
  have h := congrArg (diracLocalQuarticCoordinate (fun i => (E.symm i).2))
    (diracFiniteReference_connected_exchange D J position E order)
  rw [diracLocalQuarticCoordinate_exchange, horder.neg_one_pow, one_smul] at h
  change -diracFiniteLocalQuartic D J position E order = diracFiniteLocalQuartic D J position E order at h
  linear_combination -h / 2

end TiltedIsing.Impl.RG
