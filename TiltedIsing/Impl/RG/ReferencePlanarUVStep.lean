-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarNormalizedStep
import TiltedIsing.Impl.RG.ReferencePlanarSourceFreeShell
import TiltedIsing.Impl.RG.ReferencePlanarUniformIncomingMass
import Mathlib.Tactic

/-! # Uniform source-free defect recurrence in the square ultraviolet band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The source-free square reference defect has a cutoff- and
volume-uniform one-step bound above the matching scale. The spatial
weight is capped at one throughout this band. -/
theorem referencePlanar_p115_sourceFree_uvStep_le
    (w : ℝ) (hw : 0 < w) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ ε > 0, ∃ δ > 0, ∃ γ₀ > 0, ∃ C ≥ 0, ∃ c > 0,
    ∀ (R : ℝ) (hR : 0 < R) (_hR₁ : 1 ≤ R) (_hL₁ : 1 ≤ w*R)
    (M : ℕ) (h : ℤ) (_hh : 1 ≤ h) (N : ℕ) (_hM : h+(N : ℤ) ≤ M)
    (_hstop : cstar ≤ (w*R)*(2 : ℝ)^h) (γ : ℝ) (_hγ : 0 ≤ γ) (_hγ₀ : γ ≤ γ₀),
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    let D (k : ℤ) (n : ℕ) :=
      referencePlanar_p115_sourceFreeDefectNorm w L hL v M k n 1 δ ε (ENNReal.ofReal γ)
    D (h-1) (1+N) ≤ 9 * D h N + ENNReal.ofReal (C * Real.exp (-c * √L)) := by
  classical
  obtain ⟨κ, hκ, hIncoming⟩ := referencePlanar_p115_uniform_cappedSourceFree_inputs w hw
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hCmix, hBmix, hκ₀, hShell⟩ :=
    referencePlanar_p115_sourceFree_shellIncrement_weightedVariation_le w hw cstar κ hcstar hκ
  let G := 1+B+C₂+B₃+Cmix
  let J := 1+C₁+B₁+B₂+C₃+Bmix
  have hG₁ : 1 ≤ G := by dsimp [G]; linarith
  have hG : 0 < G := zero_lt_one.trans_le hG₁
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let g := Real.sqrt 1000 + Real.sqrt (G/(4/5))
  have hg : 0 < g := by dsimp [g]; positivity
  let ε := 1 / (64*g)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall (x : ℝ) (hx : x ≤ g) : x*ε ≤ 1/64 := by
    calc
      _ ≤ g*ε := mul_le_mul_of_nonneg_right hx hε.le
      _ = _ := by dsimp [ε]; field_simp
  have hsmall₁ : Real.sqrt 1000 * ε ≤ 1/64 :=
    hsmall _ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hsmall₂ : Real.sqrt (G/(4/5)) * ε ≤ 1/64 :=
    hsmall _ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  obtain ⟨γ₀, hγ₀, C, hC, hIn⟩ := hIncoming ε hε hsmall₁
  obtain ⟨c, hc, hStep⟩ := referencePlanar_p115_sourceFree_normalizedStep_le_of_blockBounds
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix hc₁ hc₂ hc₃
  let μ := J/(G/(4/5))
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  let γ₁ := min γ₀ (1 / (1+μ*C))
  have hγ₁ : 0 < γ₁ := lt_min hγ₀ (by positivity)
  let δ := min κ₀ (κ/2)
  have hδ : 0 < δ := lt_min hκ₀ (half_pos hκ)
  let F := 4 * ((1/32 : ℝ) * K₂ + (2+K₂))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨ε, hε, δ, hδ, γ₁, hγ₁, F*C*γ₁, by positivity, c, hc, ?_⟩
  intro R hR hR₁ hL₁ M h hh N hM hstop γ hγ hγγ₁ L hL v D
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
  have hh₀ : 0 ≤ h := by omega
  have hs : (1 : ℝ) ≤ (2 : ℝ)^h := one_le_zpow₀ (by norm_num) hh₀
  have hΓ : 1 ≤ (G * (2 : ℝ)^h)/(4/5) := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4/5)).2
    have hp : (1 : ℝ) ≤ G * (2 : ℝ)^h := by
      simpa only [one_mul] using mul_le_mul hG₁ hs zero_le_one hG.le
    linarith
  have hδκ : δ+c₂/2 ≤ κ := by
    have h := min_le_right κ₀ (κ/2)
    change δ ≤ κ/2 at h
    linarith
  have hμγ : μ * (C*γ) ≤ 1 := by
    have hpos : 0 < 1+μ*C := by positivity
    have h := hγγ₁.trans (min_le_right γ₀ (1/(1+μ*C)))
    have hx := (le_div_iff₀ hpos).mp h
    nlinarith only [hx, hγ]
  have hSmall : ENNReal.ofReal μ * ENNReal.ofReal (C*γ) ≤ 1 := by
    rw [← ENNReal.ofReal_mul hμ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hμγ
  obtain ⟨hMassP, hMassB⟩ := hIn R hR hR₁ hL₁ M h hh₀ N hM 1 δ (δ+c₂/2) γ
    zero_lt_one le_rfl hδ.le (by linarith) hδκ hγ (hγγ₁.trans (min_le_left _ _))
  have lb := hStep w L hL M h 1 N δ v G J ε (ENNReal.ofReal γ)
    hG hJ ⟨hB.le, by dsimp [G]; linarith⟩ ⟨hC₂.le, by dsimp [G]; linarith⟩
    ⟨hB₃.le, by dsimp [G]; linarith⟩ ⟨hCmix.le, by dsimp [G]; linarith⟩
    (by dsimp [J]; linarith) (by dsimp [J]; linarith) (by dsimp [J]; linarith)
    (by dsimp [J]; linarith) (by dsimp [J]; linarith) hK₂.le hε hsmall₂
    1 zero_lt_one le_rfl zero_lt_one hs hδ.le (ENNReal.ofReal (C*γ)) hΓ hSmall hMassB hMassP
  have hblock (r : ℕ) [Nonempty (Fin (r+0))]
      (u : referencePlanar_p115_canonicalExteriors r) (α : Fin u.val.card → Bool × Bool) :=
    hShell (r := r) (d := 2*r) R hR hR₁ M h N hM hh₀ u.val α (referencePlanar_p115_canonicalPin r u)
      δ 1 zero_lt_one hL₁ hstop (le_min le_rfl hs) hδ.le (min_le_left _ _)
  refine (lb ?_).trans ?_
  · intro r instOcc u α
    have H := hblock r u α
    let j := referencePlanar_p115_canonicalPin r u
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    have he (a b c d : VectorMeasure ((Fin u.val.card ⊕ Fin 0) → ℝ × ℝ) ℂ) :
        (a - wrap b) - (c - wrap d) = (a-c) - wrap (b-d) := by rw [map_sub]; abel
    let T (k : ℤ) (n : ℕ) := referenceUV_torusCoefficient (r := r) L hL v
      (Fin.elim0 : Fin 0 → Bool) α M k n j
    let P (k : ℤ) (n : ℕ) := referencePlanar_widthCoefficient (r := r) w
      (Fin.elim0 : Fin 0 → Bool) α k n j
    change (∫⁻ x, referenceUV_torusSteinerWeight (1*L) δ (fun i => (1 : ℝ) • x i) ∂
      ((T (h-1) (1+N) - wrap (P (h-1) (1+N))) - (T h N - wrap (P h N))).variation) ≤ _
    rw [he]
    exact H
  · apply add_le_add le_rfl
    have he : ENNReal.ofReal (Real.exp (-c * √(1 * L))) =
        ENNReal.ofReal (Real.exp (-c * √L)) := by rw [one_mul]
    rw [he]
    have hF' : 4 * ((1/32 : ℝ≥0∞) * ENNReal.ofReal K₂ + (2+ENNReal.ofReal K₂)) =
        ENNReal.ofReal F := by
      unfold F
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (by norm_num) hK₂.le, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hF', ← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc F C γ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγγ₁ (mul_nonneg hF hC)) (Real.exp_nonneg _)

end TiltedIsing.Impl.RG
