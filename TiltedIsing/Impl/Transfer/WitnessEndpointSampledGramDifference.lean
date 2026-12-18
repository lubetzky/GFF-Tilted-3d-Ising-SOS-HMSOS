-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import TiltedIsing.Impl.RG.InfraredLocalizationTaylor
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import Mathlib.Tactic

/-! # A Taylor difference in the residual Gram matrix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledLine_waveDifference_le (p x v : ℝ × ℝ) :
    ‖Complex.exp (Complex.I * (momentumPairing p (x + v) : ℂ)) -
        Complex.exp (Complex.I * (momentumPairing p x : ℂ))‖ ≤
      momentumNorm p * momentumNorm v := by
  have he : momentumPairing p (x + v) = momentumPairing p x + momentumPairing p v := by
    simp only [momentumPairing, Prod.fst_add, Prod.snd_add]
    ring
  rw [he, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [show Complex.exp (Complex.I * (momentumPairing p x : ℂ)) *
      Complex.exp (Complex.I * (momentumPairing p v : ℂ)) -
      Complex.exp (Complex.I * (momentumPairing p x : ℂ)) =
    Complex.exp (Complex.I * (momentumPairing p x : ℂ)) *
      (Complex.exp (Complex.I * (momentumPairing p v : ℂ)) - 1) by ring,
    norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (infraredPhase_sub_one_le _).trans (infraredMomentumDot_abs_le p v)

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Moving a leg in the residual Gram matrix of a
shifted-grid shell gains one shell scale times the lift length. The
other labels and the Fourier gauge are preserved. The shape bound,
stopping reserve, and continuum line bound control the reciprocal
spectral mass uniformly. -/
theorem witnessEndpoint_sampledGramEntryDifference_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hcstar : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell j)
    (w : Fin 2) (m m' : JetMultiIndex) (q : Q[Γ]) (v : ℤ × ℤ) :
    let s := infraredScale D.shell j
    let L := max 1 ‖jetAdaptedMomentumInverse D‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    let G := finiteVolumeJetGaugeShell Γ τ (g w) w m m'
    let d := momentumNorm (rgIntegerDisplacement v)
    ‖(τ v)⁻¹ * G (q + (v : Q[Γ])) - G q‖ ≤
      C * s * (2 * L * s) ^ (m.order + m'.order) * (2 * L * s * d) := by
  intro s L C G d
  obtain ⟨S⟩ := hg.1.2
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : 0 < s := S.scale_pos
  let I := AddChar Q[Γ] ℂ
  let r (χ : I) := infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
  let vol : ℝ := (Fintype.card Q[Γ] : ℝ)⁻¹
  have hradius (p : ℝ × ℝ) (hp : g w p ≠ 0) : momentumNorm p ≤ 2 * L * s := by
    let z : ℂ := ⟨p.1, p.2⟩
    have hz := jetShell_adaptedAnnulus_le_lowRadius D le_rfl z (hg.1.1 w hp)
    rw [← jetKernelOneStep_momentumNorm] at hz
    exact hz.trans (by
      rw [show 2 * L * s = L * (2 * s) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hsup (p : ℝ × ℝ) : ‖g w p‖ ≤ c₁ / s := by
    by_cases hp : g w p = 0
    · rw [hp, norm_zero]
      exact div_nonneg S.line_pos.le hs.le
    apply sourceRGShellBounds_symbol_norm_le D j κ c₁ cΓ g w hm hg
    let z : ℂ := ⟨p.1, p.2⟩
    have hz := (jetShell_adaptedAnnulus_le_lowRadius D le_rfl z (hg.1.1 w hp)).trans_lt hm
    exact ⟨(Complex.abs_re_le_norm z).trans hz.le, (Complex.abs_im_le_norm z).trans hz.le⟩
  have hstop' : cstar ≤ N * (L * s) :=
    hstop.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs.le hL) hN.le)
  have hmass : vol * ∑ χ : I, ‖g w (r χ)‖ ≤ C * s := by
    have h := infraredTorus_basis_symbol_mass Γ P B b N (L * s) cstar (c₁ / s)
      hB hb hN (mul_pos hL₀ hs) hcstar (div_nonneg S.line_pos.le hs.le) hstop'
      hupper hlower τ hτ (g w) hsup (fun p hp => by
        by_contra hz
        exact (not_lt_of_ge (hradius p hz)) (by linarith only [hp]))
    refine h.trans_eq ?_
    dsimp only [C]
    field_simp
  let F := jetShellJetSymbol w (g w) m m'
  let wave (χ : I) (x : ℤ × ℤ) := Complex.exp (Complex.I * (momentumPairing (r χ) (x.1, x.2) : ℂ))
  have hG (x : ℤ × ℤ) : G (x : Q[Γ]) = τ x * ((vol : ℂ) * ∑ χ : I, F (r χ) * wave χ x) := by
    let y := infraredTorusImageEquiv Γ ((x : Q[Γ]), 0)
    change τ y * ((Fintype.card Q[Γ] : ℂ)⁻¹ * ∑ χ : I, F (r χ) * wave χ y) = _
    rw [show (vol : ℂ) = (Fintype.card Q[Γ] : ℂ)⁻¹ by simp [vol]]
    simp only [mul_left_comm _ ((Fintype.card Q[Γ] : ℂ)⁻¹), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    have hwave (z : ℤ × ℤ) : wave χ z = (τ z)⁻¹ * χ (z : Q[Γ]) :=
      infraredShiftedCharacter_planeWave Γ τ hτ χ z
    rw [hwave, hwave, show (y : Q[Γ]) = (x : Q[Γ]) from infraredTorusImageEquiv_quotient Γ _ _]
    field_simp [(τ.val_isUnit x).ne_zero, (τ.val_isUnit y).ne_zero]
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [← QuotientAddGroup.mk_add, hG, hG, AddChar.map_add_eq_mul]
  rw [show (τ v)⁻¹ * (τ x * τ v * ((vol : ℂ) * ∑ χ : I, F (r χ) * wave χ (x + v))) =
      τ x * ((vol : ℂ) * ∑ χ : I, F (r χ) * wave χ (x + v)) by
    field_simp [(τ.val_isUnit v).ne_zero]]
  rw [← mul_sub, ← mul_sub, norm_mul, hτ, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by dsimp [vol]; positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by dsimp [vol]; positivity)).trans ?_
  let α := (2 * L * s) ^ (m.order + m'.order) * (2 * L * s * d)
  have hα : 0 ≤ α := mul_nonneg (by positivity) (mul_nonneg (by positivity) (momentumNorm_nonneg _))
  have hterm (χ : I) :
      ‖F (r χ) * wave χ (x + v) - F (r χ) * wave χ x‖ ≤ α * ‖g w (r χ)‖ := by
    by_cases hp : g w (r χ) = 0
    · simp [F, jetShellJetSymbol, hp]
    have hq (i : Fin 2) : |jetMomentumCoordinate (r χ) i| ≤ 2 * L * s := by
      have hr := (infraredExternal_productNorm_le_momentumNorm (r χ)).trans (hradius _ hp)
      fin_cases i
      · exact (norm_fst_le _).trans hr
      · exact (norm_snd_le _).trans hr
    have hF : ‖F (r χ)‖ ≤ (2 * L * s) ^ (m.order + m'.order) * ‖g w (r χ)‖ := by
      unfold F jetShellJetSymbol
      simp only [norm_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (jetLegMultiplier_norm_le_of_coordinates _ _ _ _ hq)
        (jetLegMultiplier_norm_le_of_coordinates _ _ _ _ hq) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    have hwave : ‖wave χ (x + v) - wave χ x‖ ≤ (2 * L * s) * d := by
      have he : rgIntegerDisplacement (x + v) = rgIntegerDisplacement x + rgIntegerDisplacement v := by
        ext <;> simp [rgIntegerDisplacement, Int.cast_add]
      change ‖Complex.exp (Complex.I * (momentumPairing (r χ) (rgIntegerDisplacement (x + v)) : ℂ)) -
        Complex.exp (Complex.I * (momentumPairing (r χ) (rgIntegerDisplacement x) : ℂ))‖ ≤ _
      rw [he]
      exact (sampledLine_waveDifference_le (r χ) (rgIntegerDisplacement x) (rgIntegerDisplacement v)).trans
        (mul_le_mul_of_nonneg_right (hradius _ hp) (momentumNorm_nonneg _))
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul hF hwave (norm_nonneg _)
      (mul_nonneg (by positivity) (norm_nonneg _))).trans_eq (by dsimp [α]; ring)
  calc
    _ ≤ vol * ∑ χ : I, α * ‖g w (r χ)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hterm χ) (by dsimp [vol]; positivity)
    _ = (vol * ∑ χ : I, ‖g w (r χ)‖) * α := by rw [← Finset.mul_sum]; ring
    _ ≤ (C * s) * α := mul_le_mul_of_nonneg_right hmass hα
    _ = _ := by dsimp [α]; ring

end TiltedIsing.Impl.Transfer
