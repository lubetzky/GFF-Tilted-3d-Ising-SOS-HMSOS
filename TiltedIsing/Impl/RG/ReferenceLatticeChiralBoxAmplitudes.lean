-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralLocalSobolevComplex
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridPieces
import Mathlib.Tactic

/-! # Summing the local Sobolev energies over the disjoint chart, -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The sum of squared box amplitudes is bounded by nine times the derivative
energy in chart coordinates. There is one amplitude for each half-open square. -/
theorem referenceLatticeChiralGrid_amplitudes_le_chart_energy
    (n : ℕ) (δ : ℝ) (hδ : 1 / 2 ≤ δ)
    (f fx fy fxy : ℝ × ℝ → ℂ)
    (hf : Continuous f) (hfx : Continuous fx) (hfy : Continuous fy) (hfxy : Continuous fxy)
    (h₁ : ∀ x y, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x)
    (h₂ : ∀ x y, HasDerivAt (fun s => f (x, s)) (fy (x, y)) y)
    (h₁₂ : ∀ x y, HasDerivAt (fun s => fx (x, s)) (fxy (x, y)) y) :
    let E := fun z => ‖f z‖ ^ 2 + ‖fy z‖ ^ 2 + (‖fx z‖ ^ 2 + ‖fxy z‖ ^ 2)
    ∃ a : Fin n × Fin n → ℝ,
      (∀ i, 0 ≤ a i) ∧
      (∀ i z, z ∈ referenceLatticeChiralGridBox 1 δ i → ‖f z‖ ≤ a i) ∧
      (∑ i, a i ^ 2) ≤ 9 * ∫ z in (Icc 0 (δ * n) ×ˢ Icc 0 (δ * n)), E z := by
  classical
  intro E
  have hδ' : 0 < δ := by linarith
  let X := fun i : Fin n => δ * (i.val : ℝ)
  let Y := fun i : Fin n => δ * ((i.val : ℝ) + 1)
  let D := fun i : Fin n × Fin n => referenceLatticeChiralGridBox 1 δ i
  let D' := fun i : Fin n × Fin n => Icc (X i.1) (Y i.1) ×ˢ Icc (X i.2) (Y i.2)
  let U := Icc (0 : ℝ) (δ * n) ×ˢ Icc 0 (δ * n)
  have hD (i : Fin n × Fin n) :
      D i = Ico (X i.1) (Y i.1) ×ˢ Ico (X i.2) (Y i.2) := by
    ext z
    simp [D, referenceLatticeChiralGridBox, inv_one, referenceLatticeMatrixApply_one, X, Y]
  have hDeq (i : Fin n × Fin n) :
      (volume : Measure (ℝ × ℝ)).restrict (D i) = volume.restrict (D' i) := by
    rw [hD, show D' i = Icc (X i.1) (Y i.1) ×ˢ Icc (X i.2) (Y i.2) from rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set (Ico_ae_eq_Icc (a := X i.1) (b := Y i.1)),
      Measure.restrict_congr_set (Ico_ae_eq_Icc (a := X i.2) (b := Y i.2))]
  have hEn (z : ℝ × ℝ) : 0 ≤ E z := by dsimp [E]; positivity
  have hEc : Continuous E :=
    ((hf.norm.pow 2).add (hfy.norm.pow 2)).add ((hfx.norm.pow 2).add (hfxy.norm.pow 2))
  have hEI : IntegrableOn E U :=
    hEc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let a := fun i => Real.sqrt (9 * ∫ z in D i, E z)
  have ha (i) : a i ^ 2 = 9 * ∫ z in D i, E z :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg hEn))
  refine ⟨a, fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro i z hz
    change z ∈ D i at hz
    rw [hD] at hz
    have hside (j : Fin n) : 1 / 2 ≤ Y j - X j := by dsimp [X, Y]; linarith
    have h := referenceLatticeChiralLocalSobolevBox_norm_sq_le f fx fy fxy hf hfx hfy hfxy
      h₁ h₂ h₁₂ (X i.1) (Y i.1) (X i.2) (Y i.2) z.1 z.2
      (hside i.1) (hside i.2) ⟨hz.1.1, hz.1.2.le⟩ ⟨hz.2.1, hz.2.2.le⟩
    change ‖f z‖ ^ 2 ≤ 9 * (∫ w in D' i, E w) at h
    rw [← hDeq i, ← ha] at h
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h
  · have hsub (i : Fin n × Fin n) : D i ⊆ U := by
      rw [hD]
      have hbounds (j : Fin n) : 0 ≤ X j ∧ Y j ≤ δ * n := by
        refine ⟨by dsimp [X]; positivity, ?_⟩
        dsimp [Y]
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Nat.succ_le_of_lt j.isLt)) hδ'.le
      intro z hz
      exact ⟨⟨(hbounds _).1.trans hz.1.1, hz.1.2.le.trans (hbounds _).2⟩,
        ⟨(hbounds _).1.trans hz.2.1, hz.2.2.le.trans (hbounds _).2⟩⟩
    have hdisj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      exact hij (referenceLatticeChiralGridBox_eq_of_mem 1 δ hδ' hzi hzj)
    simp_rw [ha, ← Finset.mul_sum]
    rw [← integral_iUnion_fintype (referenceLatticeChiralGridBox_measurableSet 1 δ)
      hdisj (fun i => hEI.mono_set (hsub i))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact setIntegral_mono_set hEI (Filter.Eventually.of_forall hEn)
      (Filter.Eventually.of_forall (iUnion_subset hsub))

end TiltedIsing.Impl.RG
