-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeTerminalChartProjection
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import Mathlib.Tactic

/-! # Rescaled terminal field table on the shifted Fourier grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

/-- Restrict the actual shifted-grid chart to an injectively enumerated
terminal table and rescale its two colours to the same orthonormal field
size. The asymmetry in the grid Fourier transform is compensated by
multiplying the black reindexing by the anchor volume. With bounded
terminal momenta and number of modes, the resulting interaction has a
uniform norm bound linear in the terminal chart norm
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalGridProjection_le
    (b : ℕ) (H lo hi L ρ : ℝ) (hlo : 0 < lo) (hL : 1 ≤ L) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : RGTorusShape) (s κ : ℝ), rgTorusShapeNorm T ≤ H →
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ κ →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
        Fintype.card ((ℤ × ℤ) ⧸ Γ) = rgTorusVolume T →
      ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
      ∀ (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
        {d k : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin k ↪ Fin d), k ≤ b →
      (∀ i a, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum Γ τ (grid (e i))) a| ≤ L * s) →
      let r := Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)
      let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace k :=
        firstStepGaussianLinearGeneratorMap
          (fun j i => if e i = j then (rgTorusVolume T : ℂ) * (r : ℂ) else 0)
          (fun j i => if e i = j then (r : ℂ) else 0)
      ‖ExteriorAlgebra.map f (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U)‖ ≤ B * ‖U‖ := by
  obtain ⟨B, hB₀, hB⟩ := lastMode_terminalChart_project_le b (4 * b) H lo hi L ρ hlo hL hρ
  refine ⟨B, hB₀, ?_⟩
  intro T s κ hshape hlo' hhi' hκ Γ _ hV U hU p τ d k grid e hkb hmoment r f
  let M := Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ
  let ix (a : M) := grid.symm (infraredLabelFlavor a.1, a.2)
  let active := (Finset.univ : Finset M).filter (fun a => ix a ∈ Set.range e)
  let ψ (a : M) := finiteVolumeBBFGridField Γ grid a.1 a.2
  have hvpos : 0 < rgTorusVolume T := rgPeriodBasisVolume_pos T.basis
  have hv : (rgTorusVolume T : ℂ) ≠ 0 := by exact_mod_cast hvpos.ne'
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hex (a : ↥active) : ∃ j, e j = ix a.val := (Finset.mem_filter.mp a.property).2
  let choose (a : ↥active) : Fin 4 × Fin k := (a.val.1, (hex a).choose)
  have hi : Function.Injective choose := by
    intro a b hab
    have h₁ : a.val.1 = b.val.1 := congrArg (fun u : Fin 4 × Fin k => u.1) hab
    have h₂ := congrArg (e ∘ Prod.snd) hab
    change e (hex a).choose = e (hex b).choose at h₂
    rw [(hex a).choose_spec, (hex b).choose_spec] at h₂
    have hchar := congrArg Prod.snd (grid.symm.injective h₂)
    exact Subtype.ext (Prod.ext h₁ hchar)
  have hcard : active.card ≤ 4 * b := by
    have hc := Fintype.card_le_of_injective choose hi
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hc
    exact hc.trans (Nat.mul_le_mul_left _ hkb)
  have hzero (a : M) (ha : a ∉ active) : f (ψ a) = 0 := by
    have ha' (i : Fin k) : e i ≠ ix a := by
      intro hi
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi⟩)
    unfold ψ finiteVolumeBBFGridField
    split_ifs
    · simp only [f, map_smul, firstStepGaussianLinearGeneratorMap_black, show
        grid.symm (infraredLabelFlavor a.1, a.2) = ix a from rfl, ha', ite_false,
        zero_smul, Finset.sum_const_zero, smul_zero]
    · simp only [f, firstStepGaussianLinearGeneratorMap_white, show
        grid.symm (infraredLabelFlavor a.1, a.2) = ix a from rfl, ha', ite_false,
        zero_smul, Finset.sum_const_zero]
  have hfield (a : M) (ha : a ∈ active) : (∑ t, ‖f (ψ a) t‖) ≤ r := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha).2
    have hj' : grid.symm (infraredLabelFlavor a.1, a.2) = e j := hj.symm
    have hsum (i : Fin (2 * k)) :
        ∑ t, ‖((r : ℂ) • (Pi.single i 1 : GeneratorSpace k)) t‖ = r := by
      simp [Pi.smul_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
        Pi.single_apply, apply_ite]
    unfold ψ finiteVolumeBBFGridField
    split_ifs
    · have hb : f (blackVector (e j)) =
          ((rgTorusVolume T : ℂ) * (r : ℂ)) • blackVector j := by
        simp [f, firstStepGaussianLinearGeneratorMap_black, e.injective.eq_iff, ite_smul]
      rw [hj', map_smul, hb, smul_smul, hV, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
      exact (hsum _).le
    · have hw : f (whiteVector (e j)) = (r : ℂ) • whiteVector j := by
        simp [f, firstStepGaussianLinearGeneratorMap_white, e.injective.eq_iff, ite_smul]
      rw [hj', hw]
      exact (hsum _).le
  unfold finiteVolumeBBFGridChartPolynomial
  rw [hV]
  have hkd : k ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  exact hB T s κ hshape hlo' hhi' hκ Γ U p hkd hkb hU M active hcard Prod.fst
    (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2)) ψ f hzero
    (fun a ha t => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
      have hgrid : grid (e i) = (infraredLabelFlavor a.1, a.2) := by
        rw [hi]
        exact grid.apply_symm_apply _
      exact hgrid ▸ hmoment i t)
    hfield

end TiltedIsing.Impl.Transfer
