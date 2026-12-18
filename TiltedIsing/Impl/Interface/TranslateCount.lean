-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.TranslateColumns
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Counting physical band translates

The integer translations allowed by the two fixed slabs are counted as in
the proof of Proposition 6.19 [`prop:physical-interface-law`], including when the allowed set is empty.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

/-- Integer points of a real closed interval, with the empty-interval convention. -/
noncomputable def bandIntegerInterval (a b : ℝ) : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋

theorem mem_bandIntegerInterval (a b : ℝ) (k : ℤ) :
    k ∈ bandIntegerInterval a b ↔ a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b := by
  simp only [bandIntegerInterval, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- Rounding the two endpoints costs at most one integer in either direction. -/
theorem bandIntegerInterval_card_bounds (a b : ℝ) :
    b - a - 1 ≤ ((bandIntegerInterval a b).card : ℝ) ∧
      ((bandIntegerInterval a b).card : ℝ) ≤ max 0 (b - a + 1) := by
  have hfloor := Int.floor_le b
  have hfloor' := Int.lt_floor_add_one b
  have hceil := Int.le_ceil a
  have hceil' := Int.ceil_lt_add_one a
  have hcard : (bandIntegerInterval a b).card = (⌊b⌋ + 1 - ⌈a⌉).toNat :=
    Int.card_Icc _ _
  constructor
  · have hc : ⌊b⌋ + 1 - ⌈a⌉ ≤ ((bandIntegerInterval a b).card : ℤ) := by
      rw [hcard]
      omega
    have hcR : (⌊b⌋ : ℝ) + 1 - ⌈a⌉ ≤ ((bandIntegerInterval a b).card : ℝ) := by
      exact_mod_cast hc
    linarith
  · by_cases ht : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
    · have hc : ((bandIntegerInterval a b).card : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := by
        rw [hcard]
        omega
      have hcR : ((bandIntegerInterval a b).card : ℝ) = (⌊b⌋ : ℝ) + 1 - ⌈a⌉ := by
        exact_mod_cast hc
      exact (by linarith : ((bandIntegerInterval a b).card : ℝ) ≤ b - a + 1).trans
        (le_max_right _ _)
    · have hc : (bandIntegerInterval a b).card = 0 := by rw [hcard]; omega
      rw [hc, Nat.cast_zero]
      exact le_max_left _ _

/-- A vertical translate fits the physical band exactly when its occupied cube centres
are at or below the top cutoff and its vacant centres at or above the bottom cutoff
(Definition 1.1 [`def:3dIsing`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
def InterfaceFitsBand (n Θ₁ Θ₂ : ℕ+) (σ : (ℤ × ℤ × ℤ) → Bool) (M : ℕ)
    (k : ℤ) : Prop :=
  (∀ c, σ c = true → interfaceTiltedHeight n Θ₁ Θ₂ c + (k : ℝ) ≤ M) ∧
    (∀ c, σ c = false → -(M : ℝ) ≤ interfaceTiltedHeight n Θ₁ Θ₂ c + (k : ℝ))

/-- The source `b_M(I)`: the number of integer vertical translates satisfying the two
physical band cutoffs (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
noncomputable def interfaceBandTranslateCount (n Θ₁ Θ₂ : ℕ+)
    (σ : (ℤ × ℤ × ℤ) → Bool) (M : ℕ) : ℕ :=
  {k : ℤ | InterfaceFitsBand n Θ₁ Θ₂ σ M k}.ncard

/-- Translation of a physical spin configuration by an integer vertical displacement. -/
def interfaceVerticalTranslate (σ : (ℤ × ℤ × ℤ) → Bool) (k : ℤ) :
    (ℤ × ℤ × ℤ) → Bool := fun c => σ (c + (0, 0, -k))

/-- The cutoff condition defining the count agrees exactly with the frozen configuration
space, including cube centres lying on a cutoff level. -/
theorem interfaceFitsBand_iff_translate_mem (n Θ₁ Θ₂ : ℕ+) (N M : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (k : ℤ) :
    InterfaceFitsBand n Θ₁ Θ₂ σ M k ↔
      interfaceVerticalTranslate σ k ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  have hshift (c : ℤ × ℤ × ℤ) :
      interfaceTiltedHeight n Θ₁ Θ₂ (c + (0, 0, -k)) + k =
        interfaceTiltedHeight n Θ₁ Θ₂ c := by
    rw [interfaceTiltedHeight_vertical, Int.cast_neg]
    ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro c
      have hp := hσ.1 (c + (0, 0, -k))
      simpa [interfaceVerticalTranslate, Prod.add_def, sub_eq_add_neg,
        add_assoc, add_left_comm, add_comm] using hp
    · intro c hc
      have hh := (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M c).mp hc
      change σ (c + (0, 0, -k)) = true
      by_contra hn
      have hf := h.2 _ (Bool.eq_false_of_not_eq_true hn)
      rw [hshift] at hf
      linarith
    · intro c hc
      have hh := (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M c).mp hc
      change σ (c + (0, 0, -k)) = false
      by_contra hn
      have ht := h.1 _ (Bool.eq_true_of_not_eq_false hn)
      rw [hshift] at ht
      linarith
  · intro h
    have hcancel (c : ℤ × ℤ × ℤ) :
        interfaceVerticalTranslate σ k (c + (0, 0, k)) = σ c := by
      simp [interfaceVerticalTranslate, Prod.add_def]
    constructor
    · intro c hc
      by_contra hn
      have htop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (c + (0, 0, k)) := by
        rw [inTopSlab_iff_interfaceTiltedHeight, interfaceTiltedHeight_vertical]
        exact lt_of_not_ge hn
      have hf := h.2.2 _ htop
      rw [hcancel, hc] at hf
      contradiction
    · intro c hc
      by_contra hn
      have hbottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (c + (0, 0, k)) := by
        rw [inBottomSlab_iff_interfaceTiltedHeight, interfaceTiltedHeight_vertical]
        exact lt_of_not_ge hn
      have ht := h.2.1 _ hbottom
      rw [hcancel, hc] at ht
      contradiction

/-- An occupied-to-vacant anchor crossing gives a finite interval containing all fitting
translates, independently of the anchor's absolute height. -/
theorem interfaceBandShifts_subset_interval (n Θ₁ Θ₂ : ℕ+)
    (σ : (ℤ × ℤ × ℤ) → Bool) (M : ℕ)
    (d : ℤ × ℤ × ℤ) (hd : σ d = true) (hd' : σ (d + TiltedIsing.unitVec 2) = false) :
    {k : ℤ | InterfaceFitsBand n Θ₁ Θ₂ σ M k} ⊆
      (bandIntegerInterval (-(M : ℝ) - interfaceTiltedHeight n Θ₁ Θ₂ d - 1)
        ((M : ℝ) - interfaceTiltedHeight n Θ₁ Θ₂ d) : Set ℤ) := by
  intro k hk
  apply (mem_bandIntegerInterval _ _ _).mpr
  have htop := hk.1 d hd
  have hbottom := hk.2 _ hd'
  rw [interfaceTiltedHeight_unit] at hbottom
  norm_num at hbottom
  constructor <;> linarith

/-- The quantitative interval count after the geometric range estimate. -/
theorem interfaceBandTranslateCount_bound (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N σ) (M : ℕ) :
    |(interfaceBandTranslateCount n Θ₁ Θ₂ σ M : ℝ) - 2 * M| ≤
      2 * (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
        (TiltedIsing.isingEnergy n σ : ℝ) + 2 := by
  classical
  obtain ⟨d, hd, hd'⟩ := exists_vertical_crossing n Θ₁ Θ₂ N σ hσ
  let a := interfaceTiltedHeight n Θ₁ Θ₂ d
  let w := (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
    (TiltedIsing.isingEnergy n σ : ℝ)
  let S := {k : ℤ | InterfaceFitsBand n Θ₁ Θ₂ σ M k}
  have hupper := interfaceBandShifts_subset_interval n Θ₁ Θ₂ σ M d hd hd'
  have hfinite : S.Finite := (Finset.finite_toSet _).subset hupper
  have hbound := interface_spin_height_bounds n Θ₁ Θ₂ N σ hσ hNB d hd hd'
  have hlower : (bandIntegerInterval (-(M : ℝ) - a + w) ((M : ℝ) - a - w) : Set ℤ) ⊆ S := by
    intro k hk
    have hk' := (mem_bandIntegerInterval _ _ _).mp hk
    constructor
    · intro c hc
      have h := hbound.1 c hc
      change interfaceTiltedHeight n Θ₁ Θ₂ c ≤ a + w at h
      linarith
    · intro c hc
      have h := hbound.2 c hc
      change a - w ≤ interfaceTiltedHeight n Θ₁ Θ₂ c at h
      linarith
  have hcardLower := Set.ncard_le_ncard hlower hfinite
  have hcardUpper := Set.ncard_le_ncard hupper (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcardLower hcardUpper
  have hcardLowerR : ((bandIntegerInterval (-(M : ℝ) - a + w)
      ((M : ℝ) - a - w)).card : ℝ) ≤ S.ncard := by exact_mod_cast hcardLower
  have hcardUpperR : (S.ncard : ℝ) ≤ ((bandIntegerInterval (-(M : ℝ) - a - 1)
      ((M : ℝ) - a)).card : ℝ) := by exact_mod_cast hcardUpper
  have hlo := (bandIntegerInterval_card_bounds (-(M : ℝ) - a + w) ((M : ℝ) - a - w)).1
  have hhi := (bandIntegerInterval_card_bounds (-(M : ℝ) - a - 1) ((M : ℝ) - a)).2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  suffices |(S.ncard : ℝ) - 2 * M| ≤ 2 * w + 2 by
    simpa only [S, w, interfaceBandTranslateCount, mul_assoc] using this
  rw [show ((M : ℝ) - a) - (-(M : ℝ) - a - 1) + 1 = 2 * M + 2 by ring,
    max_eq_right (by positivity)] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **`eq:interface-translate-count`**, eq. (6.32) [`eq:interface-translate-count`].
For a fixed upper slope bound, one constant works for every rooted bubble-free physical
interface and every band half-height. The finite-cutoff witness specifies the source's
finite-area physical interface carrier, and the root is the column magnetization at zero.
-/
theorem interfaceTranslateCount (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+),
      ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s → ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s →
      ∀ σ : (ℤ × ℤ × ℤ) → Bool,
      (∃ N : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N σ) →
      TiltedIsing.columnHeight σ (0, 0) = 0 → ∀ M : ℕ,
      |(interfaceBandTranslateCount n Θ₁ Θ₂ σ M : ℝ) - 2 * M| ≤
        C * ((TiltedIsing.isingEnergy n σ : ℝ) + 1) := by
  refine ⟨4 + 4 * s, by positivity, ?_⟩
  intro n Θ₁ Θ₂ h₁ h₂ σ hσ _hroot M
  obtain ⟨N, hσ, hNB⟩ := hσ
  have h := interfaceBandTranslateCount_bound n Θ₁ Θ₂ N σ hσ hNB M
  have hA : 0 ≤ (TiltedIsing.isingEnergy n σ : ℝ) := by positivity
  have hk : 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ 1 + 2 * s :=
    by linarith
  have hmul := mul_le_mul_of_nonneg_right hk hA
  exact h.trans (by nlinarith)

end TiltedIsing.Impl.Interface

end
