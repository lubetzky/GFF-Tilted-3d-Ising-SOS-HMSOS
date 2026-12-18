-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgTorusShape
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The deleted determinant and the normalization `𝓜_N`

Source objects of the finite-volume twisted setup (§5.5.2 [`sec:finite-volume-sources`]), of
`prop:last-mode-source-formula` (Proposition 5.37 [`prop:last-mode-source-formula`]) and of `lem:deleted-determinant-comparison`
(Lemma 5.38 [`lem:deleted-determinant-comparison`]), on the RG torus carrier `RGTorusShape`:

* `rgPeriodBasisVolume`, `rgTorusVolume`: `V_N = |det 𝖡_N|` (§5.5.2 [`sec:finite-volume-sources`]); for the physical diagonal
  basis it is `n(n+Θ₁+Θ₂)` (`rgPeriodBasisVolume_hmsos`, the proof of Theorem 5.44 [`thm:fixed-sector-limit`]);
* `rgMomentumPoint`, `rgMomentumGrid`: the momentum grid
  `𝒫_N(θ) = 𝖡_N^{-T}(2πℤ² + θ) mod 2πℤ²` (§5.5.2 [`sec:finite-volume-sources`]), as a finite subset of the Fourier
  torus `ℝ²/(2πℤ)²`; `rgMomentumPoint_mem_rgMomentumGrid` shows that it contains the image of every
  lattice point, so it is the whole grid;
* `dispersionPressure`: `p_D = ∫_{[-π,π]²} log|D(k)| dk/(2π)²` (Lemma 5.38 [`lem:deleted-determinant-comparison`]);
* `deletedDeterminant`: `D̃_N^θ = ∏_{k ∈ 𝒫_N(θ) ∖ {k_θ^+, k_θ^-}} D(k)` (Proposition 5.37 [`prop:last-mode-source-formula`]), with the
  two deleted modes as parameters;
* `deletedDeterminantNormalization`, `rgDeletedDeterminantNormalization`:
  `𝓜_N = e^{V_N(p_D + Re Δ)}` (Lemma 5.38 [`lem:deleted-determinant-comparison`]);
* `IsLastModePrefactor`: the prefactor form `eq:last-mode-prefactor` (eq. (5.43) [`eq:last-mode-prefactor`]);
* `norm_lastModePrefactor_bounds_of_deletedDeterminant`: the "In particular" clause of
  `lem:deleted-determinant-comparison` (Lemma 5.38 [`lem:deleted-determinant-comparison`]), `C⁻¹𝓜_N ≤ |P_N^θ| ≤ C𝓜_N`, from
  `eq:deleted-determinant-comparison` and `eq:last-mode-prefactor` (conditional helper; both are
  hypotheses, neither is proved here).

The matched dispersion `D` of `thm:matched-bulk-flow` (Theorem 5.29 [`thm:matched-bulk-flow`]) and the bulk scalar `Δ` of
`prop:last-mode-source-formula` are existential in the source ("Existence of a matching is asserted",
Theorem 5.29 [`thm:matched-bulk-flow`]; "There is a bulk scalar `Δ`", Proposition 5.37 [`prop:last-mode-source-formula`]). They are therefore parameters here: a
function `D` on the Fourier torus and a complex number `Δ`. Neither depends on `N`, `θ` or the torus.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG MeasureTheory
open scoped Classical BigOperators

noncomputable section

/-- The Fourier torus `ℝ²/(2πℤ)²`. -/
abbrev FourierTorus : Type := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- The volume `V_N = |det 𝖡_N|` of a period basis (§5.5.2 [`sec:finite-volume-sources`]). -/
def rgPeriodBasisVolume (B : RGPeriodBasis) : ℕ :=
  (B.a * B.d - B.b * B.c).natAbs

/-- The volume `V_N` of an RG torus (§5.5.2 [`sec:finite-volume-sources`]). -/
def rgTorusVolume (T : RGTorusShape) : ℕ :=
  rgPeriodBasisVolume T.basis

/-- For the physical diagonal basis, `V_N = n(n+Θ₁+Θ₂)` (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem rgPeriodBasisVolume_hmsos (n Θ₁ Θ₂ : ℕ+) :
    rgPeriodBasisVolume (hmsosRgPeriodBasis n Θ₁ Θ₂) =
      (n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) := by
  have h : (((n : ℕ) : ℤ) + ((Θ₁ : ℕ) : ℤ)) * (((n : ℕ) : ℤ) + ((Θ₂ : ℕ) : ℤ)) -
      ((Θ₂ : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) =
      (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) := by
    push_cast; ring
  simp only [rgPeriodBasisVolume, hmsosRgPeriodBasis]
  rw [h, Int.natAbs_natCast]

/-- The point `𝖡^{-T}(2πm + θ) mod 2πℤ²` of the momentum grid (§5.5.2 [`sec:finite-volume-sources`]); the real
inverse `𝖡^{-1} = (i_{jl})` is the one carried by the basis. -/
def rgMomentumPoint (B : RGPeriodBasis) (θ : ℝ × ℝ) (m : ℤ × ℤ) : FourierTorus :=
  (((B.i₁₁ * (2 * Real.pi * m.1 + θ.1) + B.i₂₁ * (2 * Real.pi * m.2 + θ.2) : ℝ) :
      AddCircle (2 * Real.pi)),
    ((B.i₁₂ * (2 * Real.pi * m.1 + θ.1) + B.i₂₂ * (2 * Real.pi * m.2 + θ.2) : ℝ) :
      AddCircle (2 * Real.pi)))

/-- The momentum grid `𝒫_N(θ)` (§5.5.2 [`sec:finite-volume-sources`]): the image of `[0,V)²`, which meets every class
of `ℤ²/𝖡^Tℤ²` (`rgMomentumPoint_mem_rgMomentumGrid`). -/
def rgMomentumGrid (B : RGPeriodBasis) (θ : ℝ × ℝ) : Finset FourierTorus :=
  ((Finset.Ico (0 : ℤ) (rgPeriodBasisVolume B)) ×ˢ (Finset.Ico (0 : ℤ) (rgPeriodBasisVolume B))).image
    (rgMomentumPoint B θ)

/-- Cramer's rule for the carried inverse: `det 𝖡 · 𝖡^{-1} = adj 𝖡`. -/
theorem rgPeriodBasis_det_mul_inv (B : RGPeriodBasis) :
    ((B.a * B.d - B.b * B.c : ℤ) : ℝ) * B.i₁₁ = B.d ∧
      ((B.a * B.d - B.b * B.c : ℤ) : ℝ) * B.i₁₂ = -B.b ∧
      ((B.a * B.d - B.b * B.c : ℤ) : ℝ) * B.i₂₁ = -B.c ∧
      ((B.a * B.d - B.b * B.c : ℤ) : ℝ) * B.i₂₂ = B.a := by
  have h11 := B.left₁₁
  have h12 := B.left₁₂
  have h21 := B.left₂₁
  have h22 := B.left₂₂
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (B.d : ℝ) * h11 - (B.b : ℝ) * h21
  · linear_combination (B.d : ℝ) * h12 - (B.b : ℝ) * h22
  · linear_combination (B.a : ℝ) * h21 - (B.c : ℝ) * h11
  · linear_combination (B.a : ℝ) * h22 - (B.c : ℝ) * h12

/-- Periodicity of the grid map under `m ↦ m + V q`. -/
theorem rgMomentumPoint_add_volume_mul (B : RGPeriodBasis) (θ : ℝ × ℝ) (m q : ℤ × ℤ) :
    rgMomentumPoint B θ (m.1 + rgPeriodBasisVolume B * q.1, m.2 + rgPeriodBasisVolume B * q.2) =
      rgMomentumPoint B θ m := by
  obtain ⟨h11, h12, h21, h22⟩ := rgPeriodBasis_det_mul_inv B
  set δ : ℤ := B.a * B.d - B.b * B.c with hδ
  have hV : ((rgPeriodBasisVolume B : ℤ) = δ ∨ (rgPeriodBasisVolume B : ℤ) = -δ) := by
    rcases Int.natAbs_eq δ with h | h
    · left; simp only [rgPeriodBasisVolume, ← hδ]; omega
    · right; simp only [rgPeriodBasisVolume, ← hδ]; omega
  obtain ⟨σ, hσ, hσV⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (rgPeriodBasisVolume B : ℤ) = σ * δ := by
    rcases hV with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hVr : ((rgPeriodBasisVolume B : ℕ) : ℝ) = (σ : ℝ) * (δ : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) hσV
    push_cast at h
    exact h
  simp only [rgMomentumPoint, Prod.mk.injEq]
  constructor
  · rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    refine ⟨σ * (q.1 * B.d - q.2 * B.c), ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    linear_combination (-(2 * Real.pi) * (σ : ℝ)) * ((q.1 : ℝ) * h11 + (q.2 : ℝ) * h21) -
      (2 * Real.pi) * ((q.1 : ℝ) * B.i₁₁ + (q.2 : ℝ) * B.i₂₁) * hVr
  · rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    refine ⟨σ * (-(q.1 * B.b) + q.2 * B.a), ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    linear_combination (-(2 * Real.pi) * (σ : ℝ)) * ((q.1 : ℝ) * h12 + (q.2 : ℝ) * h22) -
      (2 * Real.pi) * ((q.1 : ℝ) * B.i₁₂ + (q.2 : ℝ) * B.i₂₂) * hVr

/-- The volume of a period basis is positive (the basis is invertible). -/
theorem rgPeriodBasisVolume_pos (B : RGPeriodBasis) : 0 < rgPeriodBasisVolume B := by
  obtain ⟨h11, h12, h21, h22⟩ := rgPeriodBasis_det_mul_inv B
  unfold rgPeriodBasisVolume
  rw [Int.natAbs_pos]
  intro h0
  rw [h0] at h11 h12 h21 h22
  push_cast at h11 h12 h21 h22
  have hd : (B.d : ℝ) = 0 := by linarith
  have hb : (B.b : ℝ) = 0 := by linarith
  have h := B.left₁₁
  rw [hb] at h
  have ha : (B.a : ℝ) = 0 := by linarith
  rw [ha] at h
  norm_num at h

/-- Every lattice point lands in the grid: `rgMomentumGrid` is the whole of `𝒫_N(θ)`. -/
theorem rgMomentumPoint_mem_rgMomentumGrid (B : RGPeriodBasis) (θ : ℝ × ℝ) (m : ℤ × ℤ) :
    rgMomentumPoint B θ m ∈ rgMomentumGrid B θ := by
  have hV : (0 : ℤ) < (rgPeriodBasisVolume B : ℤ) := by exact_mod_cast rgPeriodBasisVolume_pos B
  refine Finset.mem_image.2 ⟨(m.1 % (rgPeriodBasisVolume B : ℤ), m.2 % (rgPeriodBasisVolume B : ℤ)),
    ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hV.ne', Int.emod_lt_of_pos _ hV⟩,
      ⟨Int.emod_nonneg _ hV.ne', Int.emod_lt_of_pos _ hV⟩⟩
  · have h := rgMomentumPoint_add_volume_mul B θ
      (m.1 % (rgPeriodBasisVolume B : ℤ), m.2 % (rgPeriodBasisVolume B : ℤ))
      (m.1 / (rgPeriodBasisVolume B : ℤ), m.2 / (rgPeriodBasisVolume B : ℤ))
    simp only [Int.emod_add_mul_ediv] at h
    exact h.symm

/-- The pressure `p_D = ∫_{[-π,π]²} log|D(k)| dk/(2π)²` of a dispersion (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
def dispersionPressure (Dk : FourierTorus → ℂ) : ℝ :=
  (∫ k in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
      Real.log ‖Dk ((k.1 : AddCircle (2 * Real.pi)), (k.2 : AddCircle (2 * Real.pi)))‖) /
    (2 * Real.pi) ^ 2

/-- The deleted determinant `D̃_N^θ = ∏_{k ∈ 𝒫_N(θ) ∖ {k⁺, k⁻}} D(k)` (Proposition 5.37 [`prop:last-mode-source-formula`]). The two
deleted modes `k⁺, k⁻` (the grid points nearest to the two zeros) are parameters. -/
def deletedDeterminant (B : RGPeriodBasis) (θ : ℝ × ℝ) (Dk : FourierTorus → ℂ)
    (kp km : FourierTorus) : ℂ :=
  ∏ k ∈ rgMomentumGrid B θ \ {kp, km}, Dk k

/-- The normalization `𝓜_N = e^{V_N(p_D + Re Δ)}` (Lemma 5.38 [`lem:deleted-determinant-comparison`]), from the volume `V_N`, the pressure
`p_D` and the bulk scalar `Δ`. -/
def deletedDeterminantNormalization (V : ℕ) (pD : ℝ) (Δ : ℂ) : ℝ :=
  Real.exp ((V : ℝ) * (pD + Δ.re))

/-- `𝓜_N` on an RG torus, for a dispersion `D` and a bulk scalar `Δ` (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
def rgDeletedDeterminantNormalization (T : RGTorusShape) (Dk : FourierTorus → ℂ) (Δ : ℂ) : ℝ :=
  deletedDeterminantNormalization (rgTorusVolume T) (dispersionPressure Dk) Δ

theorem deletedDeterminantNormalization_pos (V : ℕ) (pD : ℝ) (Δ : ℂ) :
    0 < deletedDeterminantNormalization V pD Δ :=
  Real.exp_pos _

theorem rgDeletedDeterminantNormalization_pos (T : RGTorusShape) (Dk : FourierTorus → ℂ)
    (Δ : ℂ) : 0 < rgDeletedDeterminantNormalization T Dk Δ :=
  Real.exp_pos _

/-- The prefactor form `eq:last-mode-prefactor` (eq. (5.43) [`eq:last-mode-prefactor`]):
`P = ξ e^{V Δ} N^{-2} D̃ e^{r}` with `|ξ| = 1` and `|r| ≤ ρ` (the source's `ρ = C d_β`). -/
def IsLastModePrefactor (P : ℂ) (N V : ℕ) (Δ Dt : ℂ) (ρ : ℝ) : Prop :=
  ∃ ξ r : ℂ, ‖ξ‖ = 1 ∧ ‖r‖ ≤ ρ ∧
    P = ξ * Complex.exp ((V : ℂ) * Δ) * ((N : ℂ) ^ 2)⁻¹ * Dt * Complex.exp r

/-- The "In particular" clause of `lem:deleted-determinant-comparison` (Lemma 5.38 [`lem:deleted-determinant-comparison`]):
from `eq:deleted-determinant-comparison` (`hlow`, `hup`) and `eq:last-mode-prefactor` (`hP`),
`(C e^ρ)⁻¹ 𝓜_N ≤ |P_N^θ| ≤ C e^ρ 𝓜_N`. Conditional helper: both inputs are hypotheses. -/
theorem norm_lastModePrefactor_bounds_of_deletedDeterminant {P Δ Dt : ℂ} {N V : ℕ} {pD C ρ : ℝ}
    (hN : 0 < N) (hC : 0 < C)
    (hlow : C⁻¹ * ((N : ℝ) ^ 2 * Real.exp (V * pD)) ≤ ‖Dt‖)
    (hup : ‖Dt‖ ≤ C * ((N : ℝ) ^ 2 * Real.exp (V * pD)))
    (hP : IsLastModePrefactor P N V Δ Dt ρ) :
    (C * Real.exp ρ)⁻¹ * deletedDeterminantNormalization V pD Δ ≤ ‖P‖ ∧
      ‖P‖ ≤ C * Real.exp ρ * deletedDeterminantNormalization V pD Δ := by
  obtain ⟨ξ, r, hξ, hr, rfl⟩ := hP
  have hNr : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hre : |r.re| ≤ ρ := (Complex.abs_re_le_norm r).trans hr
  have hnorm : ‖ξ * Complex.exp ((V : ℂ) * Δ) * ((N : ℂ) ^ 2)⁻¹ * Dt * Complex.exp r‖ =
      Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp r.re * ‖Dt‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hξ, Complex.norm_exp, Complex.norm_exp, norm_inv,
      norm_pow, Complex.norm_natCast]
    have : ((V : ℂ) * Δ).re = (V : ℝ) * Δ.re := by simp
    rw [this]
    ring
  have hM : deletedDeterminantNormalization V pD Δ =
      Real.exp ((V : ℝ) * pD) * Real.exp ((V : ℝ) * Δ.re) := by
    rw [deletedDeterminantNormalization, ← Real.exp_add]; ring_nf
  rw [hnorm, hM]
  have hA : 0 < Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp r.re := by positivity
  have hρ1 : Real.exp r.re ≤ Real.exp ρ := Real.exp_le_exp.2 (le_of_abs_le hre)
  have hρ2 : Real.exp (-ρ) ≤ Real.exp r.re := Real.exp_le_exp.2 (neg_le_of_abs_le hre)
  have hEpos := Real.exp_pos ((V : ℝ) * Δ.re)
  have hPpos := Real.exp_pos ((V : ℝ) * pD)
  constructor
  · calc (C * Real.exp ρ)⁻¹ * (Real.exp ((V : ℝ) * pD) * Real.exp ((V : ℝ) * Δ.re))
        = Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp (-ρ) *
            (C⁻¹ * ((N : ℝ) ^ 2 * Real.exp ((V : ℝ) * pD))) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp r.re *
            (C⁻¹ * ((N : ℝ) ^ 2 * Real.exp ((V : ℝ) * pD))) := by
          gcongr
      _ ≤ Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp r.re * ‖Dt‖ :=
          mul_le_mul_of_nonneg_left hlow hA.le
  · calc Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp r.re * ‖Dt‖
        ≤ Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp r.re *
            (C * ((N : ℝ) ^ 2 * Real.exp ((V : ℝ) * pD))) :=
          mul_le_mul_of_nonneg_left hup hA.le
      _ ≤ Real.exp ((V : ℝ) * Δ.re) * ((N : ℝ) ^ 2)⁻¹ * Real.exp ρ *
            (C * ((N : ℝ) ^ 2 * Real.exp ((V : ℝ) * pD))) := by
          gcongr
      _ = C * Real.exp ρ * (Real.exp ((V : ℝ) * pD) * Real.exp ((V : ℝ) * Δ.re)) := by
          field_simp

/-! ### Statements

* `norm_lastModePrefactor_bounds_of_deletedDeterminant` (CONDITIONAL helper). Source:
  `lem:deleted-determinant-comparison`, "In particular, with `𝓜_N = e^{V_N(p_D + Re Δ)}`,
  `C⁻¹𝓜_N ≤ |P_N^θ| ≤ C𝓜_N`" (Lemma 5.38 [`lem:deleted-determinant-comparison`]). Statement: for `N > 0`, `C > 0`, if
  `C⁻¹ N² e^{V p_D} ≤ |D̃| ≤ C N² e^{V p_D}` (`eq:deleted-determinant-comparison`, premises `hlow`, `hup`)
  and `P = ξ e^{VΔ} N^{-2} D̃ e^{r}` with `|ξ| = 1`, `|r| ≤ ρ` (`eq:last-mode-prefactor`, premise `hP`), then
  `(C e^ρ)⁻¹ 𝓜 ≤ |P| ≤ C e^ρ 𝓜` with `𝓜 = deletedDeterminantNormalization V p_D Δ`. The constant `C e^ρ`
  depends only on `C` and `ρ` (the source's `ρ = C d_β`). Premises: both source displays; neither is
  proved in the repository.
* `rgPeriodBasisVolume_hmsos` (PROVEN): `V_N = n(n+Θ₁+Θ₂)` for the physical diagonal basis (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]).
* `rgMomentumPoint_mem_rgMomentumGrid` (PROVEN): every point `𝖡^{-T}(2πm + θ)` lies in `rgMomentumGrid`,
  so `rgMomentumGrid 𝖡 θ` is the grid `𝒫_N(θ)` of §5.5.2 [`sec:finite-volume-sources`].
-/

end

end TiltedIsing.Impl.Transfer
