-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import all TiltedIsing.Impl.Transfer.WitnessEndpointTerminalSiteRows
import Mathlib.Tactic

/-! # Balanced physical Fourier fields in the stopped source words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Redistribute the inverse-volume factor of the black grid table
evenly across the black and white fields. The product of the gauge
factors of a balanced word is one. The derivative factors are transferred
to its single signed coefficient (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledTerminal_balancedJetWord_eq_normalized
    {d f : ℕ} (s : ℝ) (hs : 0 < s) (u : ℂ) (hu : u ≠ 0)
    (a : Fin f → JetLeg) (hbal : InfraredBalancedLabels (fun i => (a i).1))
    (v : Fin f → GeneratorSpace d) (K : ℂ) :
    let γ (i : Fin f) := if (a i).1.val % 2 = 0 then u else u⁻¹
    let field (i : Fin f) := (γ i * ((s : ℂ) ^ (a i).2.order)⁻¹) • v i
    K • ExteriorAlgebra.ιMulti ℂ f v = ((s : ℂ) ^ jetWordOrder a * K) •
      ExteriorAlgebra.ιMulti ℂ f field := by
  classical
  intro γ field
  have hn : (Finset.univ.filter fun i : Fin f => ¬ (a i).1.val % 2 = 0) =
      (Finset.univ.filter fun i : Fin f => (a i).1.val % 2 = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hγ : ∏ i, γ i = 1 := by
    change (Finset.univ.filter fun i => (a i).1.val % 2 = 0).card =
      (Finset.univ.filter fun i => (a i).1.val % 2 = 1).card at hbal
    simp only [γ]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hn, ← hbal, ← mul_pow,
      mul_inv_cancel₀ hu, one_pow]
  let w (i : Fin f) := ((s : ℂ) ^ (a i).2.order)⁻¹ • v i
  have hw : ExteriorAlgebra.ιMulti ℂ f field = ExteriorAlgebra.ιMulti ℂ f w := by
    have he : field = fun i => γ i • w i := funext fun _ => (smul_smul _ _ _).symm
    rw [he, AlternatingMap.map_smul_univ, hγ, one_smul]
  rw [hw]
  exact (hmsosSampledTerminal_jetWord_eq_normalized s hs a v K).1

set_option backward.isDefEq.respectTransparency false in
/-- In the balanced gauge, the normalized terminal jet generator has
the inverse square-root volume of the orthonormal physical table.
This estimate counts only the modes in the terminal inclusion. -/
theorem hmsosSampledTerminal_balancedGridField_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin m ↪ Fin d)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (α : JetLeg) (x : Q[Γ])
    {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hjet : ∀ l i, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum Γ τ (grid (e l))) i| ≤ L * s) :
    let V := (Fintype.card Q[Γ] : ℝ)
    let u := Real.sqrt V
    let γ := if α.1.val % 2 = 0 then (u : ℂ) else (u : ℂ)⁻¹
    let ψ := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α.1 α.2 x
    let field := (γ * ((s : ℂ) ^ α.2.order)⁻¹) • ψ
    (∑ j, ‖lastModeGridRestriction e field j‖) ≤ (m : ℝ) * L ^ α.2.order * u⁻¹ := by
  classical
  intro V u γ ψ field
  have hV : 0 < V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hu : 0 < u := Real.sqrt_pos.mpr hV
  let g : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m := firstStepGaussianLinearGeneratorMap
    (fun j i => if e i = j then (Fintype.card Q[Γ] : ℂ) * (u⁻¹ : ℝ) else 0)
    (fun j i => if e i = j then (u⁻¹ : ℝ) else 0)
  have hBu : (Fintype.card Q[Γ] : ℂ) * (u⁻¹ : ℝ) = (u : ℂ) := by
    have he : V = u * u := (by rw [← pow_two, Real.sq_sqrt hV.le])
    have hh : V * u⁻¹ = u := by rw [he, mul_assoc, mul_inv_cancel₀ hu.ne', mul_one]
    exact_mod_cast hh
  have hG : γ • lastModeGridRestriction e ψ = g ψ := by
    simp only [ψ, finiteVolumeBBFSiteField, map_sum, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [smul_comm γ]
    unfold finiteVolumeBBFGridField
    dsimp only
    by_cases hb : α.1.val % 2 = 0
    · simp only [hb, γ, ite_true, map_smul]
      rw [smul_comm (u : ℂ)]
      congr 1
      simp only [g, hBu, lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_black,
        Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp
    · simp only [hb, γ, ite_false, g, lastModeGridRestriction,
        firstStepGaussianLinearGeneratorMap_white, Finset.smul_sum, smul_smul,
        Complex.ofReal_inv]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp
  have hf : lastModeGridRestriction e field = (((s : ℂ) ^ α.2.order)⁻¹) • g ψ := by
    rw [show field = (γ * ((s : ℂ) ^ α.2.order)⁻¹) • ψ from rfl,
      map_smul, mul_comm γ, ← smul_smul, hG]
  have hb := terminalSiteField_mass Γ grid e τ α.1 α.2 x u⁻¹ ((L * s) ^ α.2.order)
    (inv_nonneg.mpr hu.le) (by positivity) (fun l =>
      jetLegMultiplier_norm_le_of_coordinates _ _ _ _ (hjet l))
  change (∑ j, ‖g ψ j‖) ≤ _ at hb
  rw [hf]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le, ← Finset.mul_sum]
  calc
    _ ≤ (s ^ α.2.order)⁻¹ * ((m : ℝ) * (L * s) ^ α.2.order * u⁻¹) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

end TiltedIsing.Impl.Transfer

end
