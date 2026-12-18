-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellCarrier
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform

/-! # Packaging the ordinary and marked comparisons on a shared label set -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- At each depth the two signed mass limits give the incoming comparison
for the marked shell. The bundled period words agree with the actual
representatives for all sufficiently large periods. -/
theorem nativePositionWords_comparison_of_sector_limits
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (T : ℝ → ℝ) (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (u : ℝ → NativePositionWords labels) (v : NativePositionPlaneWords labels κ ρ R)
    (hCmp : ∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
      (labels.directions m) (u L m - (v m).val)) atTop (𝓝 0)) :
    ∃ U : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R,
      (∀ᶠ L in atTop, ∀ m, (U L m).val = u L m) ∧
      Tendsto (fun L => ∑ m, nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ v m))
        atTop (𝓝 0) := by
  classical
  let M (L : ℝ) (m : Fin 2) := nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
    (labels.directions m) (u L m)
  let U (L : ℝ) : NativePositionPeriodWords labels (T L) κ ρ R :=
    fun m => if h : M L m < ⊤ then ⟨u L m, h⟩ else 0
  have hFinite (m : Fin 2) : ∀ᶠ L in atTop, M L m < ⊤ := by
    have h := nativeJetFamilyMassAt_price_eventually_le_of_comparison
      (labels.degree m) (labels.even m) (fun l => ⟨.inl ⟨0, labels.positive m l⟩⟩)
      (labels.directions m) T κ ρ ρ R hκ hρ le_rfl (fun L => u L m) (v m).val (hCmp m) 1 (by simp)
    filter_upwards [h] with L hL
    exact hL.trans_lt (ENNReal.add_lt_top.mpr ⟨(v m).property, ENNReal.one_lt_top⟩)
  have hU : ∀ᶠ L in atTop, ∀ m, (U L m).val = u L m := by
    filter_upwards [hFinite 0, hFinite 1] with L h₀ h₁ m
    have hm : M L m < ⊤ := by fin_cases m <;> assumption
    exact congrArg Subtype.val (dite_eq_left hm)
  refine ⟨U, hU, ?_⟩
  have hReal (m : Fin 2) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hCmp m)
  have hSum := (hReal 0).add (hReal 1)
  rw [ENNReal.toReal_zero, add_zero] at hSum
  apply hSum.congr'
  filter_upwards [hU] with L hL
  rw [Fin.sum_univ_two]
  simp only [Function.comp_apply, nativeJetFamilyRealNorm, AddSubgroup.coe_sub, hL]
  rfl

/-- A limit over positive periods gives the same full real-period limit.
The extension of the family at nonpositive periods can be arbitrary. -/
theorem nativeJetFamilyMassAt_tendsto_of_positivePeriods
    {I : Type*} {m : ℕ} (f : I → ℕ) (T : ℝ → ℝ)
    (κ ρ s r : ℝ) (hT : ∀ L > 0, 0 < r*T L)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) {a : ℝ≥0∞}
    (h : Tendsto (fun L : {v : ℝ // 0 < v} =>
      haveI : Fact (0 < r*T L.val) := ⟨hT L.val L.property⟩
      nativeJetFamilyMass f (T L.val) κ ρ s r dirs (U L.val))
      (comap Subtype.val atTop) (𝓝 a)) :
    Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ s r dirs (U L)) atTop (𝓝 a) := by
  have hm : map (Subtype.val : {v : ℝ // 0 < v} → ℝ) (comap Subtype.val atTop) = atTop := by
    rw [Filter.map_comap, Subtype.range_coe_subtype, inf_eq_left, le_principal_iff]
    exact Ioi_mem_atTop 0
  rw [← hm, tendsto_map'_iff]
  refine h.congr fun L => ?_
  change _ = nativeJetFamilyMassAt f (T L.val) κ ρ s r dirs (U L.val)
  simp only [nativeJetFamilyMassAt, dite_eq_left (hT L.val L.property)]

end TiltedIsing.Impl.Reference.Packet7R1
