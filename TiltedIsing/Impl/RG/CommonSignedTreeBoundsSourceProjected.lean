-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceAlternation
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceScaleGap

import Mathlib.Tactic

/-! # The alternating source-bilinear remainder on the chart -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Localize each ordered source-relative sector, then apply the
normalized exterior projection to its output occurrences. -/
@[expose] noncomputable def sourceBilinearF54Remainder (D : AdaptedInfraredCutoffData)
    (k : ℕ) (K : SourceBilinearKernel) : SourceBilinearKernel :=
  sourceBilinearAlternating (fun α =>
    @sourceBilinearSpatialRemainder (jetF54SamplingKernel D) D.shell k (K α))

private abbrev FieldSector := (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ)

private noncomputable def sectorMass (κ s : ℝ)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ) : ENNReal :=
  ∑' z : FieldSector, ENNReal.ofReal (‖K z.1 z.2‖ * s ^ (∑ i, (z.1 i).order) *
    jetPositionWeight κ s (sourceBilinearAnchor z.2).val)

private theorem sourceBilinearMass_eq_sum (κ s : ℝ)
    (K : SourceBilinearKernel) :
    sourceBilinearMass κ s K = ∑ α, sectorMass κ s (K α) := by
  let E := Equiv.prodAssoc (Fin 2 → Fin 4) (Fin 2 → JetMultiIndex) (Fin 2 → ℤ × ℤ)
  unfold sourceBilinearMass
  rw [← E.symm.tsum_eq, ENNReal.tsum_prod', tsum_fintype]
  apply Finset.sum_congr rfl
  intro α _
  apply tsum_congr
  intro z
  change ENNReal.ofReal (s ^ (∑ i, (z.1 i).order) *
      jetPositionWeight κ s (sourceBilinearAnchor z.2).val) * ‖K α z.1 z.2‖ₑ =
    ENNReal.ofReal (‖K α z.1 z.2‖ * s ^ (∑ i, (z.1 i).order) *
      jetPositionWeight κ s (sourceBilinearAnchor z.2).val)
  rw [← ofReal_norm, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

private theorem sector_summable {κ s : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ)
    (h : sectorMass κ s K < ⊤) (m : Fin 2 → JetMultiIndex) :
    Summable fun x => ‖K m x‖ := by
  let A : ℝ := s ^ (∑ i, (m i).order)
  have hA : 0 < A := pow_pos hs _
  have h₁ (x : Fin 2 → ℤ × ℤ) : 1 ≤ jetPositionWeight κ s (sourceBilinearAnchor x).val :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hb : (ENNReal.ofReal A * ∑' x, ‖K m x‖ₑ) ≤ sectorMass κ s K := by
    rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' x, ENNReal.ofReal (‖K m x‖ * A *
          jetPositionWeight κ s (sourceBilinearAnchor x).val) := by
        apply ENNReal.tsum_le_tsum
        intro x
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hA.le]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm A]
        exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hA.le) (h₁ x)
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun x : Fin 2 → ℤ × ℤ => (m, x)) (fun _ _ h' => congrArg Prod.snd h')
        (fun z : FieldSector => ENNReal.ofReal (‖K z.1 z.2‖ * s ^ (∑ i, (z.1 i).order) *
          jetPositionWeight κ s (sourceBilinearAnchor z.2).val))
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  intro htop
  have hc : ENNReal.ofReal A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hA
  rw [htop, ENNReal.mul_top hc] at hb
  exact h.ne (top_le_iff.mp hb)

private theorem symbol_scale (z : ℂ)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ) :
    sourceBilinearSymbol α (fun m x => z * K m x) q = z * sourceBilinearSymbol α K q := by
  simp only [sourceBilinearSymbol, Finset.mul_sum, mul_assoc, tsum_mul_left]

private theorem sourceBilinearSymbol_permute_of_alternating (K : SourceBilinearKernel)
    (hK : ∀ α m x (π : Equiv.Perm (Fin 2)),
      K (α ∘ π) (m ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * K α m x)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (π : Equiv.Perm (Fin 2)) :
    sourceBilinearSymbol (α ∘ π) (K (α ∘ π)) (q ∘ π) =
      (Equiv.Perm.sign π : ℂ) * sourceBilinearSymbol α (K α) q := by
  rw [← sourceBilinearSymbol_comp K α q π]
  simp_rw [hK]
  exact symbol_scale _ α q (K α)

private theorem sourceColor_permute {α : Fin 2 → Fin 4}
    (hα : (α 0).val % 2 ≠ (α 1).val % 2) (π : Equiv.Perm (Fin 2)) :
    ((α ∘ π) 0).val % 2 ≠ ((α ∘ π) 1).val % 2 := by
  have hh (i j : Fin 2) (h : i ≠ j) : (α i).val % 2 ≠ (α j).val % 2 := by
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hα
    · exact Ne.symm hα
    · exact (h rfl).elim
  exact hh _ _ (fun h => (by decide : (0 : Fin 2) ≠ 1) (π.injective h))

private theorem sourceBilinear_remainder_permute (loc : Loc) (K : SourceBilinearKernel)
    (hK : ∀ α m x (π : Equiv.Perm (Fin 2)),
      K (α ∘ π) (m ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * K α m x)
    (α : Fin 2 → Fin 4) (hα : (α 0).val % 2 ≠ (α 1).val % 2)
    (q : Fin 2 → ℝ × ℝ) (π : Equiv.Perm (Fin 2)) :
    loc.remainder (n := 2) (m := 1) (α ∘ π)
        (sourceBilinearSymbol (α ∘ π) (K (α ∘ π))) (q ∘ π) =
      (Equiv.Perm.sign π : ℂ) * loc.remainder (n := 2) (m := 1) α
        (sourceBilinearSymbol α (K α)) q := by
  have h := sourceBilinearSymbol_permute_of_alternating K hK α
  have hz : (0 : Fin 2 → ℝ × ℝ) ∘ π = 0 := by funext i; rfl
  have h₀ := h 0 π
  rw [hz] at h₀
  simp only [Loc.remainder, loc.project_source_bilinear (α ∘ π) (sourceColor_permute hα π),
    loc.project_source_bilinear α hα, h q π, h₀, mul_sub]

private theorem sourceBilinearAlternating_remainder_of_summable (loc : Loc)
    (K L : SourceBilinearKernel)
    (hK : ∀ α m x (π : Equiv.Perm (Fin 2)),
      K (α ∘ π) (m ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * K α m x)
    (hs : ∀ α m, Summable (fun x => ‖L α m x‖))
    (α : Fin 2 → Fin 4) (hα : (α 0).val % 2 ≠ (α 1).val % 2)
    (q : Fin 2 → ℝ × ℝ)
    (hL : ∀ π : Equiv.Perm (Fin 2), sourceBilinearSymbol (α ∘ π) (L (α ∘ π)) (q ∘ π) =
      loc.remainder (n := 2) (m := 1) (α ∘ π)
        (sourceBilinearSymbol (α ∘ π) (K (α ∘ π))) (q ∘ π)) :
    sourceBilinearSymbol α (sourceBilinearAlternating L α) q =
      loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α (K α)) q := by
  rw [sourceBilinearAlternating_symbol_of_summable L α q hs]
  let V := loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α (K α)) q
  have he (π : Equiv.Perm (Fin 2)) :
      (Equiv.Perm.sign π : ℂ) * ((Equiv.Perm.sign π : ℂ) * V) = V := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  calc
    _ = (((2 : ℕ).factorial : ℂ))⁻¹ * ∑ _π : Equiv.Perm (Fin 2), V := by
      refine congrArg ((((2 : ℕ).factorial : ℂ))⁻¹ * ·) (Finset.sum_congr rfl fun π _ => ?_)
      rw [hL π, sourceBilinear_remainder_permute loc K hK α hα q π]
      exact he π
    _ = _ := by
      simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, Nat.factorial_two, V]

/-- An alternating spatial remainder represents the actual `(2,1)`
subtraction on the full adapted slow region. The sum over field
orders and retained derivatives has the same scale gain. -/
theorem sourceBilinearF54Remainder_spec (D : AdaptedInfraredCutoffData) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ j d : ℕ, 1 ≤ d → ∀ (loc : Loc) (K : SourceBilinearKernel),
      (∀ α m x (π : Equiv.Perm (Fin 2)),
        K (α ∘ π) (m ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * K α m x) →
      let s := infraredScale D.shell j
      let t := infraredScale D.shell (j + d)
      sourceBilinearMass κ s K < ⊤ →
      let R := sourceBilinearF54Remainder D (j + d) K
      (∀ (α : Fin 2 → Fin 4), (α 0).val % 2 ≠ (α 1).val % 2 →
        ∀ q : Fin 2 → ℝ × ℝ,
        (∀ i, momentumNorm (q i) ≤ jetEnlargedSamplingRadius D (j + d)) →
        sourceBilinearSymbol α (R α) q =
          loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α (K α)) q) ∧
      sourceBilinearMass κ t R ≤ ENNReal.ofReal (C / (2 : ℝ) ^ d) * sourceBilinearMass κ s K := by
  obtain ⟨κ₀, hκ₀, hb⟩ := sourceBilinear_f54_spatialGain D
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκc
  obtain ⟨C, hC, hB⟩ := hb κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro j d hd loc K hK s t hM R
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  let L (α : Fin 2 → Fin 4) :=
    @sourceBilinearSpatialRemainder (jetF54SamplingKernel D) D.shell (j + d) (K α)
  have hIn (α : Fin 2 → Fin 4) : sectorMass κ s (K α) < ⊤ := by
    rw [sourceBilinearMass_eq_sum κ s K] at hM
    exact (Finset.single_le_sum (f := fun β => sectorMass κ s (K β))
      (fun _ _ => bot_le) (Finset.mem_univ α)).trans_lt hM
  have hRow (α : Fin 2 → Fin 4) :
      sectorMass κ t (L α) ≤ ENNReal.ofReal (C / (2 : ℝ) ^ d) * sectorMass κ s (K α) := by
    let β : Fin 2 → Fin 4 := fun i => if i = 0 then 0 else 1
    have hβ : (β 0).val % 2 ≠ (β 1).val % 2 := by decide
    exact (hB j d hd loc β hβ (K α) (hIn α)).2
  have hL (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
      Summable (fun x => ‖L α m x‖) :=
    sector_summable ht hκ.le (L α)
      ((hRow α).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hIn α))) m
  refine ⟨?_, ?_⟩
  · intro α hα q hq
    apply sourceBilinearAlternating_remainder_of_summable loc K L hK hL α hα q
    intro π
    exact (hB j d hd loc (α ∘ π) (sourceColor_permute hα π) (K (α ∘ π))
      (hIn (α ∘ π))).1 (q ∘ π) (fun i => hq (π i))
  · have he : R = sourceBilinearAlternating L := rfl
    rw [he]
    apply (sourceBilinearAlternating_mass_le L κ t).trans
    rw [sourceBilinearMass_eq_sum κ t L, sourceBilinearMass_eq_sum κ s K, Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => hRow α

end TiltedIsing.Impl.RG.Packet3
