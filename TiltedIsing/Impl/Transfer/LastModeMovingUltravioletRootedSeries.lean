-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedCount
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletHistorySum
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic

/-! # The regular ultraviolet tree series in the actual Fourier quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter
open scoped Classical ENNReal Topology

/-- The doubled support edge and the active size envelopes of the
regular comparison have a common rooted tree bound of order
`exp (-c * β ^ (2/5))`. The estimate sums all input orders on the
actual Fourier quotient, uniformly over the physical torus shapes
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingVacuum_regularRootedSeries_rate_uniform_of_rowMass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (K pressure : ℝ) (hp : 0 < pressure)
    (rowMass : ℝ) (hMass : 0 < rowMass) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori),
    ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
    Cf.rowMass ≤ rowMass →
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let activity (P : TorusFirstTreesSmallPattern A T) :=
      lastMode_movingVacuumActiveActivity Q K pressure (A.planarLift T hT P.val P.property)
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    ∀ x, firstTreePatternSeries support activity edge x ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := lastMode_movingVacuum_regularRootedActivity_rate A K pressure hp
  let u := pressure / 16
  have hu : 0 < u := by dsimp only [u]; positivity
  let G := 8 * rowMass
  have hG : 0 < G := mul_pos (by norm_num) hMass
  let δ (β : ℝ) := C * Real.exp (-c * Real.rpow β (2 / 5))
  have hsmall : ∀ᶠ β : ℝ in atTop, δ β < u / (8 * (G + 1)) :=
    (firstBulkRate_tendsto_zero C c hc).eventually
      (gt_mem_nhds (show 0 < u / (8 * (G + 1)) by positivity))
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  filter_upwards [hbound, hsmall] with β hbound hsmall
  intro hβ ξ hξ Q T hT ι Cf D hRow Γ mode support activity edge
  let base := (Equiv.neg (HexCoord ⧸ rgPeriodLattice T.basis)).trans
    (torusFirstStepModeQuotientEquiv T).toEquiv
  let e : QuotientHexVertex (rgPeriodLattice T.basis) ≃ QuotientHexVertex Γ :=
    base.prodCongr (Equiv.refl Bool)
  have he (v : QuotientHexVertex (rgPeriodLattice T.basis)) : e v = mode v := rfl
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Finite (QuotientHexVertex Γ) := Finite.of_equiv _ e
  letI : DecidableEq (QuotientHexVertex Γ) := fun a b => Classical.propDecidable (a = b)
  have hrow (x : QuotientHexVertex Γ) : (∑' y, edge x y) ≤ ENNReal.ofReal G := by
    have hsum : (∑' y, edge x y) = (2 : ℝ≥0∞) * ∑' y, lastMode_movingVacuumSupportEdge D Γ x y :=
      ENNReal.tsum_mul_left
    rw [hsum]
    have h := (lastMode_movingVacuumSupportEdge_bounds D Γ).2 x
    refine (mul_le_mul_of_nonneg_left h bot_le).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [G]
    linarith only [hRow]
  have hsum (x : QuotientHexVertex Γ) :
      (∑' P, if x ∈ support P then
        activity P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support P) else 0) ≤
      ENNReal.ofReal (δ β) := by
    letI : DecidableEq (QuotientHexVertex Γ) := fun a b => instDecidableEqProd a b
    let x' := e.symm x
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective x'.1
    let r : HexVertex := (z, x'.2)
    have hr : quotientHex (rgPeriodLattice T.basis) r = x' := Prod.ext hz rfl
    have hs (P : TorusFirstTreesSmallPattern A T) :
        x ∈ support P ↔ quotientHex (rgPeriodLattice T.basis) r ∈ rgTorusPatternSupport P.val := by
      unfold support
      rw [hr, ← e.apply_symm_apply x, he]
      constructor
      · intro hx₀
        obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hx₀
        have hvx : v = x' := e.injective (by simpa only [he] using hEq)
        rwa [← hvx]
      · exact Finset.mem_image_of_mem _
    have hw (P : TorusFirstTreesSmallPattern A T) :
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support P) =
          ENNReal.ofReal (Real.exp (u * (2 * (rgTorusPatternSize P.val : ℝ)))) := by
      unfold support
      rw [firstTreeExpWeight_ofReal _ hu.le, Finset.card_image_of_injective _
        (fun a b h => e.injective (by simpa only [he] using h)),
        rgTorusPatternSupport_card, Nat.cast_mul, Nat.cast_ofNat]
    let weight (P : TorusFirstTreesSmallPattern A T) :=
      ENNReal.ofReal (Real.exp (u * (2 * (rgTorusPatternSize P.val : ℝ))))
    let rooted : Set (TorusFirstTreesSmallPattern A T) :=
      {P | quotientHex (rgPeriodLattice T.basis) r ∈ rgTorusPatternSupport P.val}
    let term (P : TorusFirstTreesSmallPattern A T) := activity P * weight P
    calc
      _ = ∑' P, rooted.indicator term P := by
        apply tsum_congr
        intro P
        by_cases h : x ∈ support P
        · rw [ite_eq_left h, Set.indicator_of_mem (show P ∈ rooted from (hs P).mp h), hw]
        · rw [ite_eq_right h, Set.indicator_of_notMem (show P ∉ rooted from fun hh => h ((hs P).mpr hh))]
      _ = ∑' P : ↥rooted, term P.val := (tsum_subtype rooted term).symm
      _ ≤ _ := hbound hβ ξ hξ Q T hT r
  have hδ : 0 ≤ δ β := by dsimp only [δ]; positivity
  have hreal : 4 * (G * δ β / u) ≤ 1 / 2 := by
    have he' := (lt_div_iff₀ (show 0 < 8 * (G + 1) by positivity)).mp hsmall
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    nlinarith
  have hratio : 4 * (ENNReal.ofReal G * ENNReal.ofReal (δ β) / ENNReal.ofReal u) ≤ 2⁻¹ := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hu,
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    norm_num at h ⊢
    exact h
  intro x
  refine (firstTreePatternSeries_bound support activity edge u hu _ _ hrow hsum x).trans ?_
  refine (ENNReal.div_le_div_left (tsub_le_tsub_left hratio 1) _).trans_eq ?_
  have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [hhalf, div_eq_mul_inv, inv_inv, mul_comm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  unfold δ
  ring

/-- The doubled support edge and the active size envelopes of the
regular comparison have a common rooted tree bound of order
`exp (-c * β ^ (2/5))`. The estimate sums all input orders on the
actual Fourier quotient, uniformly over the physical torus shapes
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularRootedSeries_rate_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (K pressure : ℝ) (hp : 0 < pressure)
    (C₁ : FirstStepFamilyConstants) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori),
    ∀ {ι : Type*} (D : FirstStepFamilyData ι C₁),
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let activity (P : TorusFirstTreesSmallPattern A T) :=
      lastMode_movingVacuumActiveActivity Q K pressure (A.planarLift T hT P.val P.property)
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    ∀ x, firstTreePatternSeries support activity edge x ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, H⟩ :=
    lastMode_movingVacuum_regularRootedSeries_rate_uniform_of_rowMass A K pressure hp C₁.rowMass C₁.rowMass_pos
  refine ⟨C, c, hC, hc, H.mono fun _ H hβ ξ hξ Q T hT _ D => H hβ ξ hξ Q T hT D le_rfl⟩

/-- Specialize the common rooted series to one numerical family. -/
theorem lastMode_movingVacuum_regularRootedSeries_rate
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (K pressure : ℝ) (hp : 0 < pressure)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori),
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let activity (P : TorusFirstTreesSmallPattern A T) :=
      lastMode_movingVacuumActiveActivity Q K pressure (A.planarLift T hT P.val P.property)
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    ∀ x, firstTreePatternSeries support activity edge x ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, hseries⟩ :=
    lastMode_movingVacuum_regularRootedSeries_rate_uniform A K pressure hp C₁
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hseries] with β hseries
  intro hβ ξ hξ Q T hT
  exact hseries hβ ξ hξ Q T hT D

end TiltedIsing.Impl.Transfer
