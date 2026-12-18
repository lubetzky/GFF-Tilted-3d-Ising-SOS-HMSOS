-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedReflection
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedRegularChart
import Mathlib.Tactic

/-! # Absolute and signed radius factors of the reflected ultraviolet words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ComplexConjugate

private theorem ultraviolet_balancedScaleProducts {k : ℕ} (b : Fin k → Bool)
    (X Y g r : ℂ) (hXY : X * Y = (-g) * (r * r))
    (hbal : (Finset.univ.filter (fun j => b j = true)).card =
      (Finset.univ.filter (fun j => b j = false)).card) :
    (∏ j, if b j then X else Y) = (∏ j, if b j then 1 else -g) * r ^ k := by
  let B := (Finset.univ : Finset (Fin k)).filter (fun j => b j = true)
  let W := (Finset.univ : Finset (Fin k)).filter (fun j => b j = false)
  have hW : (Finset.univ : Finset (Fin k)).filter (fun j => ¬ b j = true) = W := by
    ext j
    cases h : b j <;> simp [h, W]
  have hk : B.card + W.card = k := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun j => b j = true)
    simpa only [B, hW, Finset.card_univ, Fintype.card_fin] using h
  change B.card = W.card at hbal
  rw [Finset.prod_ite, Finset.prod_ite, hW]
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
  change X ^ B.card * Y ^ W.card = (-g) ^ W.card * r ^ k
  have hdeg : B.card + B.card = k := (congrArg (B.card + ·) hbal).trans hk
  rw [← hbal, ← mul_pow, hXY, mul_pow, mul_pow, ← pow_add, hdeg]

set_option backward.isDefEq.respectTransparency false in
/-- The reflected signed chart uses exactly the same exterior word and
coefficient scaling as the dual of the original physical spatial
substitution. The two radii and the Fourier factors cancel pairwise,
leaving the signed gauge and one inverse common radius for each
external occurrence (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletSignedReflection_word
    {T : RGTorusShape} {n d k : ℕ} (y : Fin 3 → ℂ)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (r : ℝ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (j : Fin k → Fin (2 * n))
    (hbal : (Finset.univ.filter (fun i => !(out (j i)).2 = true)).card =
      (Finset.univ.filter (fun i => !(out (j i)).2 = false)).card) :
    let Γ := torusFirstStepModePeriodLattice T
    let y' (i : Fin 3) := conj (y i)
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y')⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b i := !(out (j i)).2
    let x i := -torusFirstStepModeQuotientEquiv T (out (j i)).1
    let φ := lastModeSpatialGridMap y rB rW out grid p
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
      (ExteriorAlgebra.ιMulti ℂ k (fun i => (Pi.single (j i) 1 : GeneratorSpace n))) =
      ((∏ i, if b i then 1 else -torusFirstStepModeGauge y) * (r : ℂ)⁻¹ ^ k) •
        ∑ w : Fin k → Fin 2, ExteriorAlgebra.ιMulti ℂ k
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid')
            (if b i then jetBlackLabel (w i) else jetWhiteLabel (w i)) JetMultiIndex.zero (x i)) := by
  intro Γ y' grid' τ rB rW b x φ
  let g := torusFirstStepModeGauge y
  let g' := torusFirstStepModeGauge y'
  let out' i := ((out i).1, !(out i).2)
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  have hg' : g' = g⁻¹ := by
    have h := (torusFirstStepOrientationCharacter_generators y h₀ h₁ h₂).2
    have h' := (torusFirstStepOrientationCharacter_generators y'
      (by simp [y', h₀]) (by simpa [y'] using h₁) (by simpa [y'] using h₂)).2
    rw [show y' 0 = 1 by simp [y', h₀], mul_one,
      lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂, AddChar.inv_apply',
      h, h₀, mul_one] at h'
    exact h'.symm
  have hmap : (firstBulkDualGeneratorMap d).comp φ =
      g • lastModeSpatialGridMap y' (-rW) rB out' grid' p := by
    rw [lastModeSpatialGridMap_signedReflection y h₀ h₁ h₂ rB rW out grid p,
      LinearMap.comp_smul, smul_smul, mul_inv_cancel₀ hg, one_smul]
  let v : ℂ := Fintype.card (HexCoord ⧸ Γ)
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  let B := v * (f * (N⁻¹ * ((-rW : ℝ) : ℂ)⁻¹))
  let W := v⁻¹ * (f⁻¹ * (v * (g' * (rB : ℂ)⁻¹)))
  have hv : v = N := congrArg (fun n : ℕ => (n : ℂ))
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : f ≠ 0 := by
    change (Real.sqrt (Fintype.card (HexCoord ⧸ Γ) : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hradius : (rB : ℂ) * (rW : ℂ) = (r : ℂ) * r := by
    have h : rB * rW = r * r := by
      dsimp only [rB, rW]
      field_simp [(Real.sqrt_pos_of_pos cut.cutoff.d.2).ne']
    exact_mod_cast h
  have hBW : (g * B) * (g * W) = (-g) * ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) := by
    dsimp only [B, W]
    rw [hv, hg', Complex.ofReal_neg, inv_neg]
    calc
      _ = -(g * (g * g⁻¹) * (N * N⁻¹)^2 * (f * f⁻¹) * ((rB : ℂ)⁻¹ * (rW : ℂ)⁻¹)) := by ring
      _ = _ := by
        rw [mul_inv_cancel₀ hg, mul_inv_cancel₀ hN, mul_inv_cancel₀ hf,
          ← mul_inv, hradius, mul_inv]
        ring
  rw [hmap, ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, LinearMap.smul_apply]
  let U i (w : Fin 2) := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid')
    (if b i then jetBlackLabel w else jetWhiteLabel w) JetMultiIndex.zero (x i)
  have hword (i) :
      g • lastModeSpatialGridMap y' (-rW) rB out' grid' p (Pi.single (j i) 1) =
        (if b i then g * B else g * W) • (∑ w, U i w) := by
    rw [lastModeSpatialGridMap_single, smul_smul]
    change (g * (if b i then B else W)) • (∑ w, U i w) = _
    cases b i <;> rfl
  simp_rw [hword]
  let wedge := (ExteriorAlgebra.ιMulti ℂ k (M := GeneratorSpace d)).toMultilinearMap
  change wedge (fun i => (if b i then g * B else g * W) • (∑ w, U i w)) = _
  rw [wedge.map_smul_univ, wedge.map_sum, ultraviolet_balancedScaleProducts b _ _ g _ hBW hbal]
  rfl

end TiltedIsing.Impl.Transfer
