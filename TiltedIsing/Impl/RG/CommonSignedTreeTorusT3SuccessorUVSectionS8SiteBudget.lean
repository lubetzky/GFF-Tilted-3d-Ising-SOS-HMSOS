-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatCharts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusPressureCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Receiver
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusRootCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPressure
import Mathlib.Tactic

/-! # The empty-word torus site budget at the selected source scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped Classical ENNReal NNReal Topology

/-- The empty-word pressure charts retain the exponential rates of the thin
and fat site sums. The site threshold is common to the weights and twists. -/
theorem s8TorusEmptyWordSite_rate_of_pressure
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p M σ Cd cd : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσp : σ ≤ p/4)
    (hCd : 0 < Cd) (hcd : cd ≤ F.c₀) (hcdFat : cd ≤ (3*p/32)*F.c₀) :
    ∃ B > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ hβ : β ∈ (F.slice β).betaRange, ∃ Nsite : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {T : RGTorusShape} (hT : T ∈ (F.slice β).tori), Nsite ≤ T.scale →
      ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
      ∃ chart : (P : RGTorusPattern T) → Bool → TorusFirstTreesInputChart P,
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        let coeff tag P := vacuumTorusEndpointSplitMass Q hT w y tag
          (.inl P : TorusFirstTreesInput T ∅)
        let det tag P := ‖((chart P tag).patchMatrix w y).det‖
        (∀ P tag, coeff tag P ≠ 0 → det tag P ≠ 0) ∧
        ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' P : RGTorusPattern T, if x ∈ rgTorusPatternSupport P then
            ∑ tag, vacuumTorusReservedEndpointCost σ (p/16) M (chart P tag).n
              (Fintype.card (chart P tag).selected.Residual) (coeff tag P) (det tag P)
            else 0) ≤ ENNReal.ofReal (B * coefficientRgMovingScale Cd cd β) := by
  let η := p/16
  let A := 1 + (4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  let δ := p / (16 * (1+Real.log A))
  have hlog := Real.log_nonneg hA
  have hδ : 0 < δ := div_pos hp (by positivity)
  have hδlog : δ * (1+Real.log A) = p/16 := by dsimp only [δ]; field_simp
  let K := Real.exp (σ+η) * A
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hA
  obtain ⟨Cthin, hCthin, hThin⟩ := torusFirstTrees_thinRootedSum_expBound_indexed F K η hK hη.le
  obtain ⟨Cfat, hCfat, hFat⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope
    F (p/2) η (by positivity) hη.le (by dsimp only [η]; linarith)
  have heps := (tendsto_order.1 F.epsilon_tendsto_zero).2 (p/32) (by positivity)
  have hpacks := coefficientRgTorusFatCharts_uniform_of_externalInputs F hexistence hparity δ hδ
  refine ⟨(Cthin+Cfat)/Cd, by positivity, ?_⟩
  filter_upwards [heps, hpacks, hThin, hFat, eventually_ge_atTop (1 : ℝ)] with β heps hpacks hThin hFat hβ₁
  intro hβ
  obtain ⟨Npack, hpacks⟩ := hpacks hβ
  obtain ⟨Nfat, hFat⟩ := hFat hβ
  refine ⟨max Npack Nfat, ?_⟩
  intro ξ hξ Q T hT hSize w hw
  let enough := (le_max_left Npack Nfat).trans hSize
  let pack := hpacks w ξ hξ Q T hT enough
  let fat (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if h : Q.torusFatPart T hT P ≠ 0 then (pack P h).choose else TorusFirstTreesInputChart.ordinary P
  let chart (P : RGTorusPattern T) (tag : Bool) : TorusFirstTreesInputChart P :=
    if tag then fat P else TorusFirstTreesInputChart.ordinary P
  refine ⟨chart, ?_⟩
  intro y hy₀ hy₁ hy₂ coeff det
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hfat (P : RGTorusPattern T) (h : Q.torusFatPart T hT P ≠ 0) :
      (Fintype.card (chart P true).selected.Residual : ℝ) ≤ δ * P.1.card ∧
        Real.exp ((p-δ)*P.1.card) ≤ det true P := by
    have hs := (pack P h).choose_spec
    have hgain := hs.2.2 y hy₀ hy₁ hy₂
    change (Fintype.card (fat P).selected.Residual : ℝ) ≤ δ * P.1.card ∧
      Real.exp ((p-δ)*P.1.card) ≤ ‖((fat P).patchMatrix w y).det‖
    unfold fat
    rw [dite_eq_left h]
    exact ⟨hs.1, (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (sub_le_sub_right hw _) (Nat.cast_nonneg _))).trans hgain⟩
  have hfat0 (P : RGTorusPattern T) (h : Q.torusFatPart T hT P = 0) :
      coeff true P = 0 := by simp [coeff, vacuumTorusEndpointSplitMass, rgTorusLabelledFatCoefficient, h]
  have hord (P : RGTorusPattern T) : det false P = 1 := by
    simp [det, chart, TorusFirstTreesInputChart.ordinary_patchMatrix]
  refine ⟨fun P tag h => ?_, ?_⟩
  · cases tag
    · rw [hord]
      exact one_ne_zero
    · exact ne_of_gt ((Real.exp_pos _).trans_le (hfat P (fun hz => h (hfat0 P hz))).2)
  let part tag P := vacuumTorusReservedEndpointCost σ η M (chart P tag).n
    (Fintype.card (chart P tag).selected.Residual) (coeff tag P) (det tag P)
  obtain ⟨Q', hparts⟩ := rgTorusLabelledCoefficient_bounds (F.slice β) β hβ ξ hξ
  have hThinEq (P : RGTorusPattern T) : Q.torusThinPart T hT P = Q'.torusThinPart T hT P := by
    rw [Q.torus_thin_part_definition T hT P, Q'.torus_thin_part_definition T hT P]
  have hFatEq (P : RGTorusPattern T) : Q.torusFatPart T hT P = Q'.torusFatPart T hT P := by
    rw [Q.torus_fat_part_definition T hT P, Q'.torus_fat_part_definition T hT P]
  have hthin (P : RGTorusPattern T) :
      part false P ≤ ENNReal.ofReal ((K * rgFermionThinRate (F.slice β) β)^(2*rgTorusPatternSize P)) := by
    have he : (chart P false).n = rgTorusPatternSize P := (chart P false).size_eq
    have hcoef : coeff false P ≤ rgFermionThinRate (F.slice β) β^(2*rgTorusPatternSize P) := by
      simp only [coeff, vacuumTorusEndpointSplitMass, Bool.false_eq_true, ite_false,
        rgTorusLabelledThinCoefficient, hThinEq]
      have h := (hparts T hT w y hy P).1
      rw [rgTorusPatternSupport_card] at h
      exact h
    let bad := Fintype.card (chart P false).selected.Residual
    change vacuumTorusReservedEndpointCost σ η M (chart P false).n bad (coeff false P)
      (det false P) ≤ _
    rw [he, hord]
    have hb : bad ≤ rgTorusPatternSize P :=
      (Fintype.card_subtype_le _).trans_eq ((Fintype.card_fin _).trans he)
    exact vacuumTorusReservedEndpointCost_thin_le hη hσ (Real.exp_nonneg _) hb hcoef
  have hzero P (h : Q.torusFatPart T hT P = 0) : part true P = 0 := by
    simp [part, vacuumTorusReservedEndpointCost, hfat0 P h]
  have hfatMass (P : RGTorusPattern T) :
      part true P ≤ ENNReal.ofReal (Real.exp (-(p/2)*rgTorusPatternSize P)) := by
    by_cases hn : Q.torusFatPart T hT P = 0
    · rw [hzero P hn]
      exact bot_le
    have he : (chart P true).n = rgTorusPatternSize P := (chart P true).size_eq
    have hcoef : coeff true P ≤ Real.exp (2 * (F.slice β).epsilon β * rgTorusPatternSize P) := by
      simp only [coeff, vacuumTorusEndpointSplitMass, ite_true, rgTorusLabelledFatCoefficient, hFatEq]
      have h := (hparts T hT w y hy P).2
      rw [rgTorusPatternSupport_card, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h.trans_eq (by ring_nf)
    let bad := Fintype.card (chart P true).selected.Residual
    change vacuumTorusReservedEndpointCost σ η M (chart P true).n bad (coeff true P)
      (det true P) ≤ _
    rw [he]
    exact vacuumTorusReservedEndpointCost_fat_le hη (norm_nonneg _) hcoef (hfat P hn).2 (hfat P hn).1
      (by
        change σ + η + 2 * (F.slice β).epsilon β + δ*(1+Real.log A) ≤ p/2
        dsimp only [η]
        linarith only [hσp, heps, hδlog, hp])
  intro x
  have hthinSum := hThin hβ ξ hξ Q T hT (part false) hthin x
  have hfatSum := hFat ξ hξ Q T hT ((le_max_right ..).trans hSize) (part true) hzero hfatMass x
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hFatSize : F.c₀ * Real.rpow β (2/5) ≤ (F.slice β).fatSize β := by
    have hRoot : Real.rpow β (2/5) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
    calc
      _ ≤ F.c₀ * Real.sqrt β := mul_le_mul_of_nonneg_left hRoot F.c₀_pos.le
      _ ≤ (F.slice β).c₀ * Real.sqrt β :=
        mul_le_mul_of_nonneg_right (F.c₀_bound β hβ) (Real.sqrt_nonneg _)
      _ ≤ _ := (F.slice β).fatSize_lower β hβ
  have hThinExp : -F.c₀ * Real.rpow β (2/5) ≤ -cd * Real.rpow β (2/5) :=
    mul_le_mul_of_nonneg_right (neg_le_neg hcd) (Real.rpow_nonneg hβ₀ _)
  have hFatExp : -(p/2 - 2*η) / 4 * (F.slice β).fatSize β ≤ -cd * Real.rpow β (2/5) := by
    rw [show -(p/2 - 2*η) / 4 = -(3*p/32) by dsimp only [η]; ring]
    calc
      _ ≤ -(3*p/32) * (F.c₀ * Real.rpow β (2/5)) :=
        mul_le_mul_of_nonpos_left hFatSize (neg_nonpos.mpr (show 0 ≤ 3*p/32 by positivity))
      _ = -((3*p/32) * F.c₀) * Real.rpow β (2/5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hcdFat) (Real.rpow_nonneg hβ₀ _)
  calc
    _ ≤ (∑' P : RGTorusPattern T, if x ∈ rgTorusPatternSupport P then
          part false P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) (rgTorusPatternSupport P)
          else 0) +
        (∑' P : RGTorusPattern T, if x ∈ rgTorusPatternSupport P then
          part true P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) (rgTorusPatternSupport P)
          else 0) := by
      rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro P
      split_ifs with hx
      · rw [Fintype.sum_bool, ← add_mul]
        have hweight : 1 ≤ TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η)
            (rgTorusPatternSupport P) := by
          rw [firstTreeExpWeight_ofReal η hη.le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
            (mul_nonneg hη.le (Nat.cast_nonneg _)))
        change part true P + part false P ≤ (part false P + part true P) * _
        rw [add_comm (part true P) (part false P)]
        exact le_mul_of_one_le_right' hweight
      · simp
    _ ≤ ENNReal.ofReal (Cthin * Real.exp (-F.c₀ * Real.rpow β (2/5))) +
        ENNReal.ofReal (Cfat * Real.exp (-(p/2 - 2*η) / 4 * (F.slice β).fatSize β)) :=
      add_le_add hthinSum hfatSum
    _ ≤ ENNReal.ofReal ((Cthin+Cfat)/Cd * coefficientRgMovingScale Cd cd β) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hThinRate := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hThinExp) hCthin.le
      have hFatRate := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hFatExp) hCfat.le
      calc
        _ ≤ Cthin * Real.exp (-cd * Real.rpow β (2/5)) +
            Cfat * Real.exp (-cd * Real.rpow β (2/5)) := add_le_add hThinRate hFatRate
        _ = _ := by
          unfold coefficientRgMovingScale
          rw [← mul_assoc, div_mul_cancel₀ _ hCd.ne', add_mul]

/-- Use the selected pressure and source rate on each certified receiving tuple.
The seed floor is raised above the pressure chart threshold at the same temperature. -/
theorem s8Selection_nativeSiteBudget_afterPressureFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (N : ℕ) {p M σ : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσp : σ ≤ p/4)
    (hPressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (hcd : S.cd.val ≤ F.D.c₀) (hcdFat : S.cd.val ≤ (3*p/32)*F.D.c₀) :
    ∃ B > (0 : ℝ), ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange,
      ∃ Nsite : ℕ, ∀ Nseed, max N Nsite ≤ Nseed →
        UVSectionLongNativeSeedFloor Nsite Nseed ∧
        ∀ x : S8ReceiverTuple S Nseed β,
          UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p/16) M σ B := by
  obtain ⟨B, hB, hSite⟩ := s8TorusEmptyWordSite_rate_of_pressure F.D hexistence hparity
    hp hM hσ hσp S.Cd.property hcd hcdFat
  refine ⟨B, hB, ?_⟩
  filter_upwards [hSite] with β hSite
  intro hβ
  obtain ⟨Nsite, hSite⟩ := hSite hβ
  refine ⟨Nsite, fun Nseed hSeed => ⟨(le_max_right ..).trans hSeed, ?_⟩⟩
  intro x
  let T := x.p.T
  let w := (S.P.K x.p.i).weights
  let y := x.p.G.twist
  have hw : p ≤ freeDimerPressure w := by
    simpa only [w, S.P.weight_eq x.p.i] using hPressure x.p.i
  obtain ⟨charts, hCharts⟩ := hSite x.p.ξ.val
    (coefficientRgSlopeMemSlice F.range x.p.ξ.property β) x.p.cert x.p.hT
    ((le_max_right ..).trans (hSeed.trans x.p.size)) w hw
  obtain ⟨hDet, hBudget⟩ := hCharts y x.p.unit.1 x.p.unit.2.1 x.p.unit.2.2
  unfold UVSectionLongNativeSiteBudget
  dsimp only [s8DatumOfTuple]
  simp only [Finset.image_empty]
  let chart (z : TorusFirstTreesInput T ∅) (tag : Bool) :
      TorusFirstTreesInputChart (torusFirstTreesInputPattern z) :=
    match z with
    | .inl P => charts P tag
    | .inr e => (Finset.notMem_empty e.val e.property).elim
  refine ⟨chart, ?_, ?_⟩
  · intro z tag
    cases z with
    | inl P => exact hDet P tag
    | inr e => exact (Finset.notMem_empty e.val e.property).elim
  · intro z
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [Sum.isLeft, Bool.false_eq_true, and_false, ite_false, tsum_zero, add_zero]
    refine (ENNReal.tsum_le_tsum fun P => ?_).trans (hBudget z)
    simp only [and_true, torusFirstTreesInputSupport]
    split_ifs with hp₁ hp₂
    · apply le_of_eq
      change ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize (.inl P : TorusFirstTreesInput T ∅))) *
        ENNReal.ofReal (uvUnaryTorusPatchActivity x.p.cert x.p.hT w y (p/16) M chart (.inl P)) = _
      rw [uvUnaryTorusPatchActivity_ofReal x.p.cert x.p.hT w y (by positivity : 0 < p/16) chart,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tag _
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hSize : vacuumTorusInputSize (.inl P : TorusFirstTreesInput T ∅) =
          ((charts P tag).n : ℝ) := by
        change (P.1.card : ℝ) = ((charts P tag).n : ℝ)
        exact congrArg (fun n : ℕ => (n : ℝ)) (charts P tag).size_eq.symm
      rw [hSize] <;> rfl
    all_goals first | contradiction | exact bot_le

/-- The native receiver, long-principal entry, and both long-native site
guarantees use one selection. The pressure chart threshold is chosen at the
temperature of the receiving tuple. -/
theorem s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : {x : ℝ // 0 < x}) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (p : {x : ℝ // 0 < x}) (N : ℕ) (budget : ℝ≥0)
      (rate : {x : ℝ // 0 < x}) (lo I c₁ cΓ C : ℝ),
      S.H = H ∧ 0 < budget ∧ 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      S8SelectedNativeComparison S lo I c₁ cΓ ∧ S8SelectedCausalMatch S C ∧
      (∀ ξ : F.K, ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, ∃ T ∈ (F.D.slice β).tori, n ≤ T.scale) ∧
      (∀ Nseed ≥ N, LongPrincipalInput S.P (fun β (x : S8ReceiverTuple S Nseed β) => x.p.T)
        (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate ∧
        S8NativeSectionReceiver S Nseed) ∧
      ∀ (M σ : ℝ), 0 ≤ M → 0 ≤ σ → σ ≤ p.val/4 →
        ∃ B > (0 : ℝ), ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange,
          ∃ Nsite : ℕ, ∀ Nseed, max N Nsite ≤ Nseed →
            UVSectionLongNativeSeedFloor Nsite Nseed ∧
            ∀ x : S8ReceiverTuple S Nseed β,
              UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val/16) M σ B := by
  obtain ⟨S, p, N, budget, rate, lo, I, c₁, cΓ, C, hH, hcd, hcdFat, hPressure, hBudget,
    hlo, hI, hc₁, hcΓ, hC, hComparison, hMatch, hTori, hReceiver⟩ :=
    s8Selection_exists_withLongPrincipalAndNativeReceiver F hF W hexistence hparity hbulk
      hBrouwer hPrinted H hShape
  refine ⟨S, p, N, budget, rate, lo, I, c₁, cΓ, C, hH, hBudget, hlo, hI, hc₁, hcΓ, hC,
    hComparison, hMatch, hTori, hReceiver, fun M σ hM hσ hσp => ?_⟩
  exact s8Selection_nativeSiteBudget_afterPressureFloor S hexistence hparity N p.property hM
    hσ hσp hPressure hcd hcdFat

/-- The receiving datum inherits both long-native chart caps from its selection. -/
theorem s8DatumOfTuple_longNativeChartCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {Nseed : ℕ} {β : ℝ} (x : S8ReceiverTuple S Nseed β) :
    UVSectionLongNativeChartCaps (s8DatumOfTuple S x) :=
  S.longNativeChartCaps

end TiltedIsing.Impl.RG.Packet3
