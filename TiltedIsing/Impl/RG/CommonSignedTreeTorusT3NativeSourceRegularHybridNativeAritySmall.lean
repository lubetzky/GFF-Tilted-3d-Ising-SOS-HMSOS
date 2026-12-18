-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth
import Mathlib.Tactic

/-! # The arity smallness of the native defect

The defect `twoSlotDiag_defect_le` carries `Λ (u + θ b_j) ≤ 1/2` with `Λ = c₁/C.cΓ`,
`θ = s_j ((Cp/C.cΓ) factor)/Λ` and `b_j = (7/6)^j B₀` (the all-scales word budget at growth
`7/6`, `runningSourceFieldDifference_allScales_sevenSixths`). The constant `factor` is chosen
from `(Hs, K, c₁, I, lo, C)` only (the parameter `s₀` of the defect enters only `cd`).

* `nativeArity_le_half`: `Λ u ≤ 1/4` and `s₀ B₀ (Cp/C.cΓ) factor ≤ 1/4` (`s₀ = dStar = s_0`)
  give the premise at every shell, since `s_j (7/6)^j ≤ s₀`.
* `nativeSeedMass_small_of_radius`: the seed mass of the geometric-seed route
  (`runningSourceFieldDifference_allScales_of_geometricSeed_and_sampledCaps`:
  `A·LR/(1−LR) ≤ B₀` and the auxiliary `(4M/s₀)(r²/(1−r))(t/(1−t)) ≤ B₀`, `t = R/σ`) is
  `O(R)` for fixed `A, L, σ, M, r`; so `s₀ B₀ k ≤ 1/4` for every pack radius `R ≤ R₀`.

Dependence on the scale cap. `A, L` come from `sourceField_initialTaylor_of_outerCaps`, whose
`A ≥ 16 Bmax dMax²/(sMin²(1−dMax))` with `sMin ≤ s ≤ cap`, `dMax ≥ 2ρ√s`: so `A` (hence `B₀` at a
fixed `R`) does depend on the cap, `s₀·A ≳ ρ² Bmax`. The premise is nevertheless satisfiable: the
pack radius `R` is free (`R < σ`, `LR < 1`) and is chosen after `A, L`, i.e. after the cap.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

/-- **The arity premise at every shell** from two shell-independent smallness conditions. -/
theorem nativeArity_le_half (D : InfraredShellData) (j : ℕ)
    {Λ u Cp cΓ factor B₀ : ℝ} (hΛ : 0 < Λ) (hB₀ : 0 ≤ B₀) (hk : 0 ≤ (Cp / cΓ) * factor)
    (hu : Λ * u ≤ 1 / 4) (hB : D.dStar.val * B₀ * ((Cp / cΓ) * factor) ≤ 1 / 4) :
    let s := infraredScale D j
    let θ := s * ((Cp / cΓ) * factor) / Λ
    Λ * (u + θ * ((7 / 6 : ℝ) ^ j * B₀)) ≤ 1 / 2 := by
  intro s θ
  have hg := nativeVacuum_scale_mul_growth_le D (by norm_num) nativeFixedMarkGrowth_le j
  have hw := dyadicWeight_three_quarters_le_one j
  have hd : 0 ≤ D.dStar.val := D.dStar.property.le
  have hsg : s * (7 / 6 : ℝ) ^ j ≤ D.dStar.val :=
    hg.trans ((mul_le_mul_of_nonneg_left hw hd).trans_eq (mul_one _))
  have hEq : Λ * (u + θ * ((7 / 6 : ℝ) ^ j * B₀)) =
      Λ * u + (s * (7 / 6 : ℝ) ^ j) * B₀ * ((Cp / cΓ) * factor) := by
    simp only [θ]
    field_simp
  rw [hEq]
  have h2 : (s * (7 / 6 : ℝ) ^ j) * B₀ * ((Cp / cΓ) * factor) ≤
      D.dStar.val * B₀ * ((Cp / cΓ) * factor) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsg hB₀) hk
  linarith

/-- **The seed mass is `O(R)`.** For fixed seed constants the two lower bounds on `B₀` of the
geometric-seed all-scales lemma, multiplied by `s₀ k`, are at most `1/4` for every small pack
radius `R`. -/
theorem nativeSeedMass_small_of_radius {A L σ s₀ M r k : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (hσ : 0 < σ) (hs₀ : 0 < s₀) (hM : 0 ≤ M) (hr₁ : r < 1) (hk : 0 ≤ k) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < σ ∧ L * R₀ < 1 ∧ ∀ R : ℝ, 0 < R → R ≤ R₀ →
      s₀ * (A * (L * R) / (1 - L * R) +
        (4 * M / s₀) * (r ^ 2 / (1 - r)) * ((R / σ) / (1 - R / σ))) * k ≤ 1 / 4 := by
  set Q : ℝ := s₀ * A * L + 4 * M * (r ^ 2 / (1 - r)) / σ with hQ
  have hr' : 0 < 1 - r := by linarith
  have hQ0 : 0 ≤ Q := by positivity
  set R₀ : ℝ := min (min (1 / (2 * L)) (σ / 2)) (1 / (8 * (Q * k + 1))) with hR₀
  have hQk : 0 < Q * k + 1 := by positivity
  have hR₀pos : 0 < R₀ := by positivity
  have hR₀L : R₀ ≤ 1 / (2 * L) := (min_le_left _ _).trans (min_le_left _ _)
  have hR₀σ : R₀ ≤ σ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hR₀Q : R₀ ≤ 1 / (8 * (Q * k + 1)) := min_le_right _ _
  have hLR₀ : L * R₀ ≤ 1 / 2 := by
    calc L * R₀ ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hR₀L hL.le
      _ = 1 / 2 := by field_simp
  refine ⟨R₀, hR₀pos, by linarith, by linarith, ?_⟩
  intro R hR hRR
  have hLR : L * R ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hRR hL.le).trans hLR₀
  have ht : R / σ ≤ 1 / 2 := by
    rw [div_le_iff₀ hσ]
    linarith
  have hLR' : 0 < 1 - L * R := by linarith
  have ht' : 0 < 1 - R / σ := by linarith
  have h1 : A * (L * R) / (1 - L * R) ≤ 2 * (A * L * R) := by
    rw [div_le_iff₀ hLR']
    have : 0 ≤ A * L * R := by positivity
    nlinarith
  have h2 : (R / σ) / (1 - R / σ) ≤ 2 * (R / σ) := by
    rw [div_le_iff₀ ht']
    have : 0 ≤ R / σ := by positivity
    nlinarith
  have hc : 0 ≤ (4 * M / s₀) * (r ^ 2 / (1 - r)) := by positivity
  have hsum : s₀ * (A * (L * R) / (1 - L * R) +
      (4 * M / s₀) * (r ^ 2 / (1 - r)) * ((R / σ) / (1 - R / σ))) ≤ 2 * R * Q := by
    have h3 : s₀ * (A * (L * R) / (1 - L * R) +
        (4 * M / s₀) * (r ^ 2 / (1 - r)) * ((R / σ) / (1 - R / σ))) ≤
        s₀ * (2 * (A * L * R) + (4 * M / s₀) * (r ^ 2 / (1 - r)) * (2 * (R / σ))) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc)) hs₀.le
    refine h3.trans_eq ?_
    rw [hQ]
    field_simp
  have hRQ : R * (Q * k + 1) ≤ 1 / 8 := by
    have := (mul_le_mul_of_nonneg_right hRR hQk.le).trans
      (mul_le_mul_of_nonneg_right hR₀Q hQk.le)
    calc R * (Q * k + 1) ≤ 1 / (8 * (Q * k + 1)) * (Q * k + 1) := this
      _ = 1 / 8 := by field_simp
  calc _ ≤ 2 * R * Q * k := mul_le_mul_of_nonneg_right hsum hk
    _ ≤ 2 * (R * (Q * k + 1)) := by nlinarith
    _ ≤ 1 / 4 := by linarith

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

