-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleBound
import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchBound

/-! # Scalar bounds for the moving support-tree activities -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Dimers
open scoped ENNReal

/-- With identity columns every occurrence has one fixed cost. The
same estimate covers thin inputs and the one-edge source endpoints. -/
theorem torusFirstTrees_movingSupportActivity_le_of_ordinary
    {n t : ℕ} (S : SelectedPatchSupport n t) (hS : ∀ j, S.patch j = none)
    (C : FirstStepFamilyConstants) (u rB rW q geometry : ℝ) (coef : ℂ) :
    let white := rW * (Real.exp q * C.externalMass) + max 1 (Real.sqrt (1 + u ^ 2))
    let black := rB * (Real.exp q * C.externalMass) + max 1 (C.rowMass / u)
    let L := max 1 (max white black)
    torusFirstTreesMovingSupportActivity S C u rB rW q geometry coef 1 ≤
      ENNReal.ofReal (‖coef‖ * L ^ (2*n) * Real.exp geometry) := by
  intro white black L
  unfold torusFirstTreesMovingSupportActivity firstNodeCompletedEnvelope
  simp only [hS, ite_true, div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (Real.exp_pos _).le
  rw [show 2*n = n+n by omega, pow_add]
  have hL : 1 ≤ L := le_max_left _ _
  have hw : max 1 white ≤ L := max_le hL ((le_max_left _ _).trans (le_max_right _ _))
  have hb : max 1 black ≤ L := max_le hL ((le_max_right _ _).trans (le_max_right _ _))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hw n)
    (pow_le_pow_left₀ (by positivity) hb n) (by positivity) (by positivity)

/-- The fat activity retains the original entropy determinant. The
size loss from the selected boundary and the independent spatial
reserve both enter the exponent explicitly. -/
theorem torusFirstTrees_movingSupportActivity_le_of_fat
    {n t : ℕ} (S : SelectedPatchSupport n t) (C : FirstStepFamilyConstants)
    (u : ℝ) (hu : 0 < u) (c : ℝ) (hc : 0 ≤ c) (q geometry pressure η ε : ℝ)
    (coef det : ℂ)
    (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2*n))
    (hcoef : ‖coef‖ ≤ Real.exp (ε * (2*n)))
    (hdet : Real.exp ((pressure - η) * n) ≤ ‖det‖) :
    let c₀ := c * Real.exp q * C.externalMass
    let A := 1 + 3 * (C.rowMass / u) +
      (c * Real.exp q) * (3 * Real.exp C.externalExponent * C.externalMass) / Real.sqrt C.scale
    torusFirstTreesMovingSupportActivity S C u (c / Real.sqrt C.scale) (c * Real.sqrt C.scale)
      q geometry coef det ≤ ENNReal.ofReal
        (Real.exp ((-(pressure - η) / 2 + ε + (u ^ 2 / 2 + c₀ * Real.sqrt C.scale) +
          η * Real.log A) * (2*n) + geometry)) := by
  classical
  intro c₀ A
  let exceptional := torusFirstTreesPatchExceptionalSlots S (Equiv.refl (Fin n))
  have hexception (j : Fin n) : j ∈ exceptional ↔ ¬ S.IsWhiteInterior j := by
    change j ∈ Finset.univ.filter (fun i => ¬ S.IsWhiteInterior i) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let b j := if S.patch j = none then C.externalMass
    else if S.IsWhiteInterior j then C.externalMass * C.scale
    else 3 * Real.exp C.externalExponent * C.externalMass
  let g j := if S.patch j = none then C.rowMass / u
    else if S.IsWhiteInterior j then 1 else 3 * (C.rowMass / u)
  let we := c * Real.sqrt C.scale * (Real.exp q * C.externalMass)
  let wg := max 1 (Real.sqrt (1 + u ^ 2))
  let be j := c / Real.sqrt C.scale * (Real.exp q * b j)
  let bg j := max 1 (g j)
  have hs : 0 < Real.sqrt C.scale := Real.sqrt_pos.mpr C.scale_pos
  have hrow : 0 ≤ C.rowMass / u := div_nonneg C.rowMass_pos.le hu.le
  have hwide : C.externalMass ≤ 3 * Real.exp C.externalExponent * C.externalMass := by
    have h₁ := Real.one_le_exp C.externalExponent_pos.le
    exact (one_mul C.externalMass).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) C.externalMass_pos.le)
  have hsize : Real.sqrt C.scale ^ 2 = C.scale := Real.sq_sqrt C.scale_pos.le
  have hA : 1 ≤ A := by
    dsimp [A]
    have h₂ : 0 ≤ (c * Real.exp q) * (3 * Real.exp C.externalExponent * C.externalMass) /
        Real.sqrt C.scale :=
      div_nonneg (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le)
        (mul_nonneg (by positivity) C.externalMass_pos.le)) hs.le
    linarith
  have hsum : ‖coef / det‖ * firstNodeCompletedEnvelope (fun _ => we) (fun _ => wg) be bg ≤
      Real.exp ((-(pressure - η) / 2 + ε + (u ^ 2 / 2 + c₀ * Real.sqrt C.scale) +
        η * Real.log A) * (2*n)) := by
    apply firstNode_fat_completed_le_of_costs exceptional _ _ _ _ pressure η ε u c₀ C.scale A
      coef det (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) C.externalMass_pos.le) hA _ _ _ _ hcoef hdet
    · intro j
      have h₁ : 1 ≤ Real.sqrt (1 + u ^ 2) :=
        (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg u])
      rw [show wg = Real.sqrt (1 + u ^ 2) from max_eq_right h₁]
      dsimp [we, c₀]
      ring_nf
      exact le_rfl
    · intro j hj
      have hi : S.IsWhiteInterior j := Classical.byContradiction fun hn => hj ((hexception j).2 hn)
      have hp : S.patch j ≠ none := hi.1
      simp only [be, bg, b, g, hp, hi, ite_false, ite_true, max_self]
      dsimp [c₀]
      have hscale : C.scale / Real.sqrt C.scale = Real.sqrt C.scale :=
        (div_eq_iff hs.ne').mpr (by nlinarith only [hsize])
      have hb : c / Real.sqrt C.scale * (Real.exp q * (C.externalMass * C.scale)) =
          (c * Real.exp q * C.externalMass) * (C.scale / Real.sqrt C.scale) := by ring
      rw [hb, hscale, add_comm]
    · intro j hj
      have hn := (hexception j).mp hj
      have hg : bg j ≤ 1 + 3 * (C.rowMass / u) := by
        apply max_le (by linarith only [hrow])
        by_cases hp : S.patch j = none
        · simp only [g, hp, ite_true]
          linarith only [hrow]
        · simp only [g, hp, hn, ite_false]
          linarith
      have hb : b j ≤ 3 * Real.exp C.externalExponent * C.externalMass := by
        by_cases hp : S.patch j = none
        · simpa only [b, hp, ite_true] using hwide
        · simp only [b, hp, hn, ite_false, le_refl]
      have he : be j ≤ c / Real.sqrt C.scale *
          (Real.exp q * (3 * Real.exp C.externalExponent * C.externalMass)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos q).le)
          (div_nonneg hc hs.le)
      exact (add_le_add he hg).trans_eq (by dsimp [A]; ring)
    · rwa [torusFirstTreesPatchExceptionalSlots_card]
  rw [Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)

end TiltedIsing.Impl.RG
