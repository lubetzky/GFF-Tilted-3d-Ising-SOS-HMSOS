-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactSpatialRates
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMarkedNorm
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceZeroRooted
import Mathlib.Tactic

/-! # Quantitative marked norm at the reserved field weight

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The quantitative interaction budget and
the cost of the free source are retained through the actual moving
Taylor coefficients on the indexed slice.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter Lozenge Dimers
open scoped ENNReal NNReal Topology

private theorem markedNorm_mono_radius
    (K : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) {ρ r : ℝ≥0} (hr : ρ ≤ r) :
    firstBulkSourceMarkedNorm K a c ρ ≤ firstBulkSourceMarkedNorm K a c r := by
  unfold firstBulkSourceMarkedNorm
  refine iSup_mono fun z => ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun μ => ?_
  by_cases hz : z ∈ firstBulkSourceMarkedSupport S μ
  · simp only [hz, ite_true]
    apply ENNReal.ofReal_le_ofReal
    have hc := c.property.le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ ρ.property (by exact_mod_cast hr) _
  · simp only [hz, ite_false, le_refl]

/-- The compact numerical class controls the actual indexed moving
Taylor kernel at the full prescribed field weight. All norm constants
and the source radius precede temperature, weight and family parameter. -/
theorem movingFirstStepBulkKernel_markedRate_slice_uniform_of_inputs_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val)
    {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c.val P₀ d G E a₀ M R) :
    ∃ (a : {x : ℝ // 0 < x}) (r : ℝ≥0) (B q : ℝ),
      2*a.val ≤ a₀ ∧ 2*a.val ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < B ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ, ∀ i (y : α i),
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
      ∀ ρ : ℝ≥0, ρ ≤ r →
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites y) a c ρ ≤
          ENNReal.ofReal (B*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ))) := by
  obtain ⟨u,a,r,hu,ha,hae,ha₁,hr,hr₁,_,L,T,C₀,q,H,hC₀,hq,hH,_,_,_,_,hcriterion⟩ :=
    sourceCombinedSpatialRate_slice_uniform_of_inputs_and_externalInputs hexistence hparity K F h
  obtain ⟨r',hr',hsum⟩ :=
    coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
      hexistence hparity K F (h.unitDegree hc)
  let A : {x : ℝ // 0 < x} := ⟨a,ha⟩
  let B := 2 * (1 + 72 * Real.exp (2*a)) * (C₀ * (1 + H) + H)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A,⟨r,hr.le⟩,B,q,hae,ha₁,hr,hr₁,hB,hq,?_⟩
  have hsmall := (tendsto_order.1 (firstBulkRate_tendsto_zero C₀ q hq)).2 r hr
  filter_upwards [hcriterion,hsum,hsmall] with β hβcrit hβsum hβsmall
  intro hβ ξ hξ Q i y L' T' sites ρ hρ
  let D := K i
  let e := Real.exp (-q*Real.rpow β (2/5))
  let δ := C₀*e
  have hδ : 0 < δ := by dsimp [δ,e]; positivity
  let rρ := max (ρ : ℝ) δ
  have hrρ : 0 < rρ := hδ.trans_le (le_max_right _ _)
  have hrρr : rρ ≤ r := max_le hρ hβsmall.le
  let b := 2*(δ+H*rρ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let N := ENNReal.ofReal b
  have han := hae.trans (h.external_exponent i)
  obtain ⟨W,Bg,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet,_,hseries⟩ := hβcrit hβ ξ hξ Q i y W Bg hgram (fun _ => 1) (by simp)
  obtain ⟨hactive,hrooted⟩ := movingFirstStepRootedCriterion_of_finiteCarriers
    Q D L (T i) y a c.val hrρ W Bg hdet (hseries rρ hrρ.le hrρr).2
  have hzero := movingFirstStepSignedKernel_anchoredNorm_le_of_sourceRooted
    Q D L (T i) sites y A c rρ hrρ.le han ha₁ _ _ W Bg hgram hactive
    (show N ≠ ⊤ from ENNReal.ofReal_ne_top) hrooted
  rw [movingFirstStepBulkKernel_packing_independent Q D L L' (T i) T' sites y]
  refine (markedNorm_mono_radius _ A c (show ρ ≤ (⟨rρ,hrρ.le⟩ : ℝ≥0) from le_max_left _ _)).trans ?_
  have hmarked := movingFirstStepBulkKernel_markedNorm_le_of_rooted
    Q D L (T i) sites y A c ⟨rρ,hrρ.le⟩ han ha₁ hr'
    (hβsum hβ ξ hξ Q i y L (T i) sites) _ _ W Bg hgram hactive hzero hrooted
  refine hmarked.trans ?_
  change 2 * (N * (18 * ENNReal.ofReal (Real.exp (2*a)))) +
    N * (1 + 36 * ENNReal.ofReal (Real.exp (2*a))) ≤ _
  have hconvert : 2 * (N * (18 * ENNReal.ofReal (Real.exp (2*a)))) +
      N * (1 + 36 * ENNReal.ofReal (Real.exp (2*a))) =
        ENNReal.ofReal ((1 + 72 * Real.exp (2*a)) * b) := by
    dsimp only [N]
    rw [ENNReal.ofReal_mul' hb,
      ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72)]
    simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    ring
  rw [hconvert]
  apply ENNReal.ofReal_le_ofReal
  have hρ' : 0 ≤ (ρ : ℝ) := ρ.property
  have hsumρ : rρ ≤ (ρ : ℝ) + δ :=
    max_le (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_left hρ')
  have hbr : b ≤ 2 * ((C₀*(1+H))*e + H*(ρ : ℝ)) := by
    dsimp only [b,δ] at *
    nlinarith [mul_le_mul_of_nonneg_left hsumρ hH]
  have he := (Real.exp_pos (-q*Real.rpow β (2/5))).le
  have hcost : (C₀*(1+H))*e + H*(ρ : ℝ) ≤ (C₀*(1+H)+H)*(e+(ρ : ℝ)) := by
    nlinarith [mul_nonneg (show 0 ≤ C₀*(1+H) from by positivity) hρ',
      mul_nonneg hH (show 0 ≤ e from he)]
  calc
    (1 + 72 * Real.exp (2*a)) * b ≤
        (1 + 72 * Real.exp (2*a)) * (2 * ((C₀*(1+H))*e + H*(ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ ≤ (1 + 72 * Real.exp (2*a)) * (2 * ((C₀*(1+H)+H)*(e+(ρ : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (by norm_num)) (by positivity)
    _ = _ := by unfold B; ring

end TiltedIsing.Impl.RG.Weak51

