-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeTerminalGridProjection
public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
public import TiltedIsing.Impl.RG.DiracParityGaussian

/-! # Terminal chart in the physical Gaussian field units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_gridChart_map_eq_of_colourGauge
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {d m : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (f g : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) (u : ℂ) (hu : u ≠ 0)
    (hb : ∀ i, f (blackVector i) = u • g (blackVector i))
    (hw : ∀ i, f (whiteVector i) = u⁻¹ • g (whiteVector i)) :
    ExteriorAlgebra.map f (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) =
      ExteriorAlgebra.map g (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) := by
  have hd := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
  unfold finiteVolumeBBFGridChartPolynomial finiteVolumeJetRowPolynomial
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with hmoment
  · let α := Prod.fst ∘ a
    by_cases hα : InfraredBalancedLabels α
    · simp only [map_smul, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      let scale (i : Fin (n + 2)) := if (α i).val % 2 = 0 then u else u⁻¹
      let ψ i := finiteVolumeBBFGridField Γ grid (a i).1 (a i).2
      have hfield : (fun i => f (ψ i)) = fun i => scale i • g (ψ i) := by
        funext i
        by_cases h : (α i).val % 2 = 0
        · simp only [ψ, finiteVolumeBBFGridField, show (a i).1 = α i from rfl, h, ite_true,
            scale, map_smul, hb]
          exact smul_comm _ _ _
        · simp only [ψ, finiteVolumeBBFGridField, show (a i).1 = α i from rfl, h, ite_false,
            scale, hw]
      change ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => f (ψ i)) =
        ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => g (ψ i))
      rw [hfield, AlternatingMap.map_smul_univ]
      have hprod : ∏ i, scale i = 1 := by
        have hcomplement : (Finset.univ.filter fun i => ¬ (α i).val % 2 = 0) =
            (Finset.univ.filter fun i => (α i).val % 2 = 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        dsimp only [scale]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcomplement, hα, ← mul_pow,
          mul_inv_cancel₀ hu, one_pow]
      rw [hprod, one_smul]
    · have hz : finiteVolumeJetRowSymbol Γ (finiteVolumeJetChartDecode Γ κ ρ s U) n
          (Prod.fst ∘ a) ((fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2)) ∘ a) =
          0 := by
        unfold finiteVolumeJetRowSymbol
        apply Finset.sum_eq_zero
        intro m _
        have hm : (∑' x, finiteVolumeJetChartDecode Γ κ ρ s U n
            (fun i => ((a i).1, m i)) x *
            ∏ j, finiteVolumeJetChargeCharacter
              (a j.succ).1 (finiteVolumeBBFGridMomentum Γ τ
                (infraredLabelFlavor (a j.succ).1, (a j.succ).2))
              (infraredTorusImageEquiv Γ (x j, 0))) = 0 := by
          rw [← (show (∑' x : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ, (0 : ℂ)) = 0 from tsum_zero)]
          apply tsum_congr
          intro x
          rw [hd n (fun i => ((a i).1, m i)) hα x, zero_mul]
        simp only [Function.comp_apply]
        rw [hm, zero_mul]
      rw [hz, mul_zero, zero_smul, map_zero, map_zero]
  · rw [map_zero, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The physical (√N) rescaling of both colours agrees on the balanced
chart with the volume-corrected projection. Thus the bound in terminal
Gaussian units is uniform in the torus (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalPhysicalChart_le
    (b : ℕ) (H lo hi L ρ : ℝ) (hlo : 0 < lo) (hL : 1 ≤ L) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : RGTorusShape) (s κ : ℝ), rgTorusShapeNorm T ≤ H →
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ κ →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
        Fintype.card ((ℤ × ℤ) ⧸ Γ) = rgTorusVolume T →
      ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
      ∀ (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
        {d k : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin k ↪ Fin d), k ≤ b →
      (∀ i a, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum Γ τ (grid (e i))) a| ≤ L * s) →
      ‖ExteriorAlgebra.map
        ((diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
          (lastModeGridRestriction e))
        (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U)‖ ≤ B * ‖U‖ := by
  obtain ⟨B, hB, hp⟩ := lastMode_terminalGridProjection_le b H lo hi L ρ hlo hL hρ
  refine ⟨B, hB, ?_⟩
  intro T s κ hshape hstop htop hκ Γ _ hV U hU p τ d k grid e hk hq
  let N : ℝ := T.scale
  let V : ℝ := rgTorusVolume T
  let r := Real.sqrt (N / V)
  let u := Real.sqrt V
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast T.scale.pos
  have hVpos : 0 < V := by
    dsimp only [V, rgTorusVolume]
    exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hu : 0 < u := Real.sqrt_pos.mpr hVpos
  have hu₂ : u ^ 2 = V := Real.sq_sqrt hVpos.le
  have hr : r * u = Real.sqrt N := by
    dsimp only [r, u]
    rw [← Real.sqrt_mul (div_nonneg hN.le hVpos.le), div_mul_cancel₀ N hVpos.ne']
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hbc : ((u : ℂ)⁻¹) * ((rgTorusVolume T : ℂ) * (r : ℂ)) =
      (Real.sqrt N : ℂ) := by
    have hu₂C : (u : ℂ) ^ 2 = (rgTorusVolume T : ℂ) := by exact_mod_cast hu₂
    rw [← hu₂C, pow_two, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ huC, one_mul,
      mul_comm (u : ℂ), ← Complex.ofReal_mul, hr]
  have hwc : (u : ℂ) * (r : ℂ) = (Real.sqrt N : ℂ) := by
    rw [mul_comm, ← Complex.ofReal_mul, hr]
  let f := (diracScalarGeneratorMap (Real.sqrt N : ℂ) id id (n := k)).comp
    (lastModeGridRestriction e)
  let g : GeneratorSpace d →ₗ[ℂ] GeneratorSpace k := firstStepGaussianLinearGeneratorMap
    (fun j i => if e i = j then (rgTorusVolume T : ℂ) * (r : ℂ) else 0)
    (fun j i => if e i = j then (r : ℂ) else 0)
  have hb (j : Fin d) : f (blackVector j) = (u : ℂ)⁻¹ • g (blackVector j) := by
    simp only [f, g, LinearMap.comp_apply, lastModeGridRestriction,
      firstStepGaussianLinearGeneratorMap_black, map_sum, map_smul, diracScalarGeneratorMap,
      LinearMap.smul_apply, gaussianGeneratorMap_black, id, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [hbc]
  have hw (j : Fin d) : f (whiteVector j) = ((u : ℂ)⁻¹)⁻¹ • g (whiteVector j) := by
    simp only [f, g, LinearMap.comp_apply, lastModeGridRestriction,
      firstStepGaussianLinearGeneratorMap_white, map_sum, map_smul, diracScalarGeneratorMap,
      LinearMap.smul_apply, gaussianGeneratorMap_white, id, Finset.smul_sum, smul_smul, inv_inv]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [hwc]
  change ‖ExteriorAlgebra.map f _‖ ≤ _
  rw [lastMode_gridChart_map_eq_of_colourGauge Γ p τ grid κ ρ s hρ
    (pos_of_mul_pos_right (hlo.trans_le hstop) hN.le) U hU f g (u : ℂ)⁻¹
    (inv_ne_zero huC) hb hw]
  exact hp T s κ hshape hstop htop hκ Γ hV U hU p τ grid e hk hq

/-- Consecutive restrictions to discarded and active modes amount to
restriction along their composed inclusion. -/
theorem lastModeGridRestriction_comp {n m k : ℕ} (e : Fin m ↪ Fin n) (i : Fin k ↪ Fin m) :
    (lastModeGridRestriction i).comp (lastModeGridRestriction e) =
      lastModeGridRestriction (i.trans e) := by
  classical
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro v
  obtain ⟨j, rfl⟩ := (colorSumEquiv n).surjective v
  have he (j : Fin m) : ∀ a, e a = e j ↔ a = j := fun _ => e.injective.eq_iff
  cases j with
  | inl j =>
    rw [Pi.basisFun_apply, colorSumEquiv_inl]
    change lastModeGridRestriction i (lastModeGridRestriction e (blackVector j)) =
      lastModeGridRestriction (i.trans e) (blackVector j)
    by_cases h : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      simp [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_black, he,
        ite_smul, Finset.sum_ite_eq']
    · have hz (a : Fin m) : e a ≠ j := fun ha => h ⟨a, ha⟩
      simp [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_black, hz]
  | inr j =>
    rw [Pi.basisFun_apply, colorSumEquiv_inr]
    change lastModeGridRestriction i (lastModeGridRestriction e (whiteVector j)) =
      lastModeGridRestriction (i.trans e) (whiteVector j)
    by_cases h : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      simp [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_white, he,
        ite_smul, Finset.sum_ite_eq']
    · have hz (a : Fin m) : e a ≠ j := fun ha => h ⟨a, ha⟩
      simp [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_white, hz]

end TiltedIsing.Impl.Transfer
