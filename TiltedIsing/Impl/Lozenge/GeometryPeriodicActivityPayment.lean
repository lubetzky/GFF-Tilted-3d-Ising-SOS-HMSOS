-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicMixedBudget
public import TiltedIsing.Impl.Lozenge.GeometryMixedThinNumerics

/-! # Periodic good-footprint payment by the actual defect excess

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Each actual periodic fiber atom
has excess at least twice the supported square count, including whole
quotient supports. Thus the same half-temperature extraction works.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
noncomputable section
open scoped Classical
attribute [local instance] Classical.propDecidable
local instance periodicActivityPaymentSiteEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Minimum excess for an actual atom on its specified quotient support. -/
theorem quotientSpecifiedSupport_minExcess (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (σ : {s : QuotientOneStepFiber Q S // quotientFiberDefectSupport Q S s = (D : Set _)}) :
    2 * D.card ≤ quotientFiberExcess Q S σ.val := by
  have he : quotientFiberDefectSupportFinset Q S σ.val = D := by
    apply Finset.coe_injective
    simpa [quotientFiberDefectSupportFinset] using σ.property
  simpa only [he] using quotientFiberExcess_ge_two_card Q S σ.val

/-- One support's good-footprint mass, retaining the source strict cutoff. -/
def periodicSupportGoodMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B : ℝ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : ℝ :=
  if periodicFootprintBad φ B D then 0 else (periodicFootprintPattern φ D).card

/-- The mass payment inequality on an actual quotient fiber atom. -/
theorem periodicSupportGoodMass_payment {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B p : ℝ)
    (hβ : 0 ≤ β) (hp : 0 ≤ p) (hpay : p * B ≤ β / 4)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E : ℕ) (hE : 2 * D.card ≤ E) :
    p * periodicSupportGoodMass φ B D ≤ β / 2 * E := by
  have hEr : 2 * (D.card : ℝ) ≤ E := by exact_mod_cast hE
  have hc : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  unfold periodicSupportGoodMass
  split_ifs with hb
  · simp only [mul_zero]
    positivity
  · have hgood : ((periodicFootprintPattern φ D).card : ℝ) < B * D.card :=
      lt_of_not_ge hb
    have h₁ := mul_le_mul_of_nonneg_left hgood.le hp
    have h₂ := mul_le_mul_of_nonneg_right hpay hc
    have h₃ := mul_le_mul_of_nonneg_left hEr hβ
    nlinarith

/-- Each actual periodic activity pays the good-footprint mass by
reserving half its inverse temperature. -/
theorem periodicHmsosDefectActivity_goodMass_decay {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B p : ℝ)
    (hβ : 0 ≤ β) (hp : 0 ≤ p) (hpay : p * B ≤ β / 4)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicHmsosDefectActivity φ β D ≤
      ENNReal.ofReal (Real.exp (-p * periodicSupportGoodMass φ B D)) *
        periodicHmsosDefectActivity φ (β / 2) D := by
  unfold periodicHmsosDefectActivity
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro σ
  split_ifs with hm
  · have hE := quotientSpecifiedSupport_minExcess (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight D σ
    have hmass := periodicSupportGoodMass_payment φ β B p hβ hp hpay D _ hE
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold quotientFiberBoltzmannWeight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  · simp

/-- Extraction over an unordered compatible family; multiplicities in
the good mass are retained exactly. -/
theorem periodicMixedFamily_goodMass_decay {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B p : ℝ)
    (hβ : 0 ≤ β) (hp : 0 ≤ p) (hpay : p * B ≤ β / 4)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    (∏ D ∈ F, periodicHmsosDefectActivity φ β D) ≤
      ENNReal.ofReal (Real.exp (-p * periodicMixedGoodMass φ (fun D : F => D.val) B)) *
        ∏ D ∈ F, periodicHmsosDefectActivity φ (β / 2) D := by
  calc
    _ ≤ ∏ D ∈ F, (ENNReal.ofReal (Real.exp (-p * periodicSupportGoodMass φ B D)) *
        periodicHmsosDefectActivity φ (β / 2) D) := by
      apply Finset.prod_le_prod'
      intro D hD
      exact periodicHmsosDefectActivity_goodMass_decay φ β B p hβ hp hpay D
    _ = _ := by
      rw [Finset.prod_mul_distrib,
        ← ENNReal.ofReal_prod_of_nonneg (fun D _ => Real.exp_nonneg _),
        ← Real.exp_sum,← Finset.mul_sum]
      congr 3
      congr 1
      exact (Finset.sum_coe_sort F (periodicSupportGoodMass φ B)).symm

/-- The source thin extraction on the actual periodic coefficient. -/
theorem periodicMixedThinCoefficient_le_extractedBudget {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B L R d p : ℝ) (hR : 2 ≤ R)
    (hβ : 0 ≤ β) (hp : 0 ≤ p) (hpay : p * B ≤ β / 4)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P ≤
      ENNReal.ofReal (Real.exp (-p * d * P.card)) *
        interfaceFirstBudgetSum (β / 2) (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight (periodicPatternBudgetPatch φ P) := by
  rw [interfaceFirstBudgetSum_eq_tsum,← ENNReal.tsum_mul_left]
  unfold periodicMixedThinCoefficient
  apply ENNReal.tsum_le_tsum
  intro F
  by_cases hf : IsPeriodicMixedSummand φ B L R hR P F ∧
      d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B
  · simp only [if_pos hf,if_pos (periodicMixedSummand_mem_firstBudget φ B L R hR P F hf.1)]
    apply (periodicMixedFamily_goodMass_decay φ β B p hβ hp hpay F).trans
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hf.2 hp]
    · split_ifs with hmem
      · apply Finset.prod_le_prod'
        intro D hD
        exact periodicHmsosDefectActivity_le φ (β / 2) D
      · exact False.elim (hmem (periodicMixedSummand_mem_firstBudget φ B L R hR P F hf.1))
  · simp only [if_neg hf]
    exact bot_le

end
end TiltedIsing.Impl.Lozenge
