-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedHigh
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedSuffix
import Mathlib.Tactic

/-! # Simultaneous full and higher-degree memories of a marked seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem mixedMark_memory_step {q d E x m y : ℝ} (hq : 0 ≤ q) (hqd : d < q)
    (hy : 0 ≤ y) (n : ℕ) :
    d * (q ^ n * (y + E / (q - d) * x * m)) + E * x * (q ^ n * m) ≤
      q ^ (n + 1) * (y + E / (q - d) * x * m) := by
  have hdiv : (q - d) * (E / (q - d)) = E := by field_simp [sub_ne_zero.mpr hqd.ne']
  have h := mul_nonneg (sub_nonneg.mpr hqd.le) (mul_nonneg (pow_nonneg hq n) hy)
  rw [pow_succ]
  linear_combination (-q ^ n * x * m) * hdiv + h

/-- The full and the higher-degree masses share the three-quarter
memory. A higher-degree descendant is paid by its initial higher-degree
mass or by one ordinary activity at a branch. The bounds apply to the
same ordered mixed successor family. -/
theorem printedPreparedMixedMarkSuffix_highMass_of_seed_and_sides
    (D : InfraredShellData) (c₁ cΓ : ℝ) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ X C : ℝ, 1 ≤ b₀ ∧ 0 < X ∧ 0 < C ∧ ∀ b : ℝ, b₀ ≤ b →
      ∀ (k N : ℕ)
        (ordinary : ℕ → Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi))
        (g : ℕ → JetKernelOneStepPairingData chartCellFermi) (ζ : ℕ → ℂ)
        (seed : Σ J : Type, J → JetKernel chartCellFermi) (x m y : ℝ),
        0 ≤ x → x ≤ X → 0 ≤ m → 0 ≤ y → (∀ i, (seed.2 i).IsIrrelevant) →
        (∑' i, wickJoinedNormAt (seed.2 i) κ b (infraredScale D k)) ≤ ENNReal.ofReal m →
        (∑' i, wickJoinedNormAt (chartHigherDegree (seed.2 i)) κ b (infraredScale D k)) ≤
          ENNReal.ofReal y →
        (∀ n < N,
          let l := k + n
          let s := infraredScale D l
          let R := ordinary l
          Nonempty (JetKernelTreeShellControl (g l)
            (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧ ‖ζ l - 1‖ ≤ 1 / 96 ∧
          (∑' i, wickJoinedNormAt (R.2.1 i) κ b s) +
            (∑' i, wickJoinedNormAt (R.2.2 i) κ b s) ≤ ENNReal.ofReal x) →
        ∀ n ≤ N, let M := printedPreparedMixedMarkSuffix D k ordinary g ζ seed n
          (∑' i, wickJoinedNormAt (M.2 i) κ b (infraredScale D (k + n))) ≤
            ENNReal.ofReal (m * memory (3 / 4) (k + n) k) ∧
          (∑' i, wickJoinedNormAt (chartHigherDegree (M.2 i)) κ b (infraredScale D (k + n))) ≤
            ENNReal.ofReal ((y + C * x * m) * memory (3 / 4) (k + n) k) := by
  obtain ⟨cap, hcap, H⟩ := printedPreparedMixedMark_receivingStep D
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨B, hB, H⟩ := H κ hκ hk
  let B' := max 1 B
  have hB' : 0 < B' := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨b₀, X, hb₀, hX, hSmall, hReserve⟩ := mixedMark_choose_reserves B' c₁ cΓ hB' h₁ hΓ
  let q := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let d := jetFlowDecay
  let lam := c₁ / cΓ
  let C := 2 * lam / (q - d)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hdq : d < q := by
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr hdq)
  refine ⟨b₀, X, C, hb₀, hX, hC, ?_⟩
  intro b hb k N ordinary g ζ seed x m y hx hxX hm hy hSeedI hSeed hSeedHigh hData
  obtain ⟨hCoef, hGuard⟩ := hReserve b hb
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have H := jetKernelOneStep_le_self_constant 0
    norm_num at H
    dsimp only [L]
    positivity
  have hTerm : 0 ≤ L + 2 * lam * X := by positivity
  have hMono : L + 2 * lam * x ≤ L + 2 * lam * X :=
    add_le_add (le_refl L) (mul_le_mul_of_nonneg_left hxX (show 0 ≤ 2 * lam by positivity))
  have hAx : lam * x ≤ 1 := (mul_le_mul_of_nonneg_left hxX hlam.le).trans hSmall
  have hFull : c + B * (L + 2 * lam * x) ≤ d :=
    (add_le_add (le_refl c) ((mul_le_mul_of_nonneg_left hMono hB.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 B) hTerm))).trans hCoef
  have hHigh : c + L ≤ d :=
    (add_le_add (le_refl c) (calc
      L ≤ 1 * (L + 2 * lam * X) := by
        rw [one_mul]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ B' * (L + 2 * lam * X) := mul_le_mul_of_nonneg_right (le_max_left 1 B) hTerm)).trans hCoef
  let F := printedPreparedMixedMarkSuffix D k ordinary g ζ seed
  let Y := y + C * x * m
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hMass (n : ℕ) (hn : n ≤ N) :
      (∀ i, ((F n).2 i).IsIrrelevant) ∧
        (∑' i, wickJoinedNormAt ((F n).2 i) κ b (infraredScale D (k + n))) ≤
          ENNReal.ofReal (q ^ n * m) ∧
        (∑' i, wickJoinedNormAt (chartHigherDegree ((F n).2 i)) κ b (infraredScale D (k + n))) ≤
          ENNReal.ofReal (q ^ n * Y) := by
    induction n with
    | zero =>
      have hInitHigh := hSeedHigh.trans (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (show 0 ≤ C * x * m by positivity)))
      simpa only [F, printedPreparedMixedMarkSuffix, Nat.add_zero, pow_zero, one_mul] using
        And.intro hSeedI (And.intro hSeed hInitHigh)
    | succ n ih =>
      let l := k + n
      let R := ordinary l
      have ⟨⟨S⟩, hz, hSide⟩ := hData n (by omega)
      obtain ⟨hI, hM, hY'⟩ := ih (by omega)
      have hm' := mul_nonneg (pow_nonneg hq n) hm
      have hy' := mul_nonneg (pow_nonneg hq n) hY
      have hres := hGuard (ζ l) hz
      obtain ⟨hNextI, hNext⟩ := H b (hb₀.trans hb) l S (ζ l) hz hres
        R.2.1 R.2.2 (F n).2 hx hm' hAx hSide hM hI
      have hNextHigh := printedPreparedMixedMark_high_receivingStep D l S hκ.le (hb₀.trans hb)
        (ζ l) hz hres R.2.1 R.2.2 (F n).2 hx hm' hy' hAx hSide hM hY'
      refine ⟨hNextI, hNext.trans (ENNReal.ofReal_le_ofReal ?_),
        hNextHigh.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · calc
          _ ≤ q * (q ^ n * m) := mul_le_mul_of_nonneg_right (hFull.trans hdq.le) hm'
          _ = _ := by rw [pow_succ]; ring
      · calc
          _ ≤ d * (q ^ n * Y) + 2 * lam * x * (q ^ n * m) :=
            add_le_add (mul_le_mul_of_nonneg_right hHigh hy') le_rfl
          _ ≤ _ := mixedMark_memory_step hq hdq hy n
  intro n hn M
  have he : memory (3 / 4) (k + n) k = q ^ n := by
    unfold memory q
    rw [Nat.add_sub_cancel_left, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he, mul_comm m, mul_comm Y]
  exact (hMass n hn).2

end TiltedIsing.Impl.Reference.GMT17Printed
