-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedPlanarParts
public import TiltedIsing.Impl.Reference.W4MarkedUntrimmedNeutral
public import TiltedIsing.Impl.Reference.W4MarkedPlaneSize
public import TiltedIsing.Impl.Reference.W4MarkedWickMass
public import TiltedIsing.Impl.Reference.W4MarkedPlaneMassUniform
public import TiltedIsing.Impl.Reference.W4PlaneSeedIdentificationProof
public import TiltedIsing.Impl.Reference.W4FirstShellAnalyticData
import Mathlib.Tactic

/-! # The analytic data of the one-source first shell

Proof of `Packet7W4MarkedAnalyticData`: for every member there is a coupling radius, before the
chart, below which the untrimmed one-source rows of the first shell are flavour neutral or zero
(`selectedMarkedUntrimmedRows_neutral_uniform`), have finite first moments
(`markedFamilyMass_firstMoments`) and have trimmed fermion restrictions with the plane size data
(`planeLabelSizeData_markedTrimRows`). The input is the finite plane mass of the sector-one
seed (`packet7W1SelectedCombinedPlaneSeed_sectorOne_planeMass_lt_top`), the small plane mass of
the ordinary seed words (`packet7W4_exists_seedData_ordinaryZeroWords`) and the one-source Wick mass
(`selectedPositionMarkedWickCoefficient_mass_lt_top`). -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TwoBlock
  TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Weak51

/-- The outgoing field normalization of a one-source family costs at most the doubling of the
degree weight when `‖ζ⁻¹‖ ≤ 2`. -/
theorem markedFamilyMass_normalize_le {I : Type*} (f : I → ℕ) (κ ρ s r : ℝ) (hρ : 0 ≤ ρ)
    (hs : 0 < s) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) (ζ : ℂ) (hζ : ‖ζ⁻¹‖ ≤ 2) :
    nativeJetPlaneFamilyMass (m := 1) f κ ρ s r dirs (fun l => (ζ⁻¹ ^ (f l / 2)) • U l) ≤
      nativeJetPlaneFamilyMass (m := 1) f κ (2 * ρ) s r dirs U := by
  unfold nativeJetPlaneFamilyMass
  apply ENNReal.tsum_le_tsum
  intro l
  let n := f l
  have hInv : ‖ζ⁻¹‖ ^ (n / 2) ≤ (2 : ℝ) ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hζ _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← mul_assoc, ← ofReal_norm, norm_pow,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc ρ ^ n * (Real.sqrt s) ^ n * s ^ (ordinaryJetOrder (dirs l) + 1) / s ^ 2 * ‖ζ⁻¹‖ ^ (n / 2)
      ≤ ρ ^ n * (Real.sqrt s) ^ n * s ^ (ordinaryJetOrder (dirs l) + 1) / s ^ 2 * 2 ^ n :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by rw [mul_pow]; ring

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The derivative lists of the combined base have length at most two (they are empty). -/
private theorem combinedBase_directions_length' (G : AdaptedInfraredCutoffData) (n : Fin 2)
    (l : (Packet7W1SelectedCombinedBase G 1).1 n)
    (k : Fin ((Packet7W1SelectedCombinedBase G 1).2.degree n l)) :
    ((Packet7W1SelectedCombinedBase G 1).2.directions n l k).length ≤ 2 := by
  revert l k
  refine Fin.cases ?_ (fun j => ?_) n
  · intro l k
    exact Nat.zero_le 2
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    intro l k
    exact Nat.zero_le 2

/-- The depth-zero engineering scale is one. -/
private theorem scale_zero_eq : ((2 : ℝ) ^ 0)⁻¹ = 1 := by norm_num

/-- A finite one-source plane family mass stays finite after a constant rescaling of the rows. -/
theorem markedFamilyMass_smul_lt_top {I : Type*} (f : I → ℕ) (κ ρ s r : ℝ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) (c : ℂ)
    (h : nativeJetPlaneFamilyMass (m := 1) f κ ρ s r dirs U < ⊤) :
    nativeJetPlaneFamilyMass (m := 1) f κ ρ s r dirs (fun l => c • U l) < ⊤ := by
  have heq : nativeJetPlaneFamilyMass (m := 1) f κ ρ s r dirs (fun l => c • U l) =
      ‖c‖ₑ * nativeJetPlaneFamilyMass (m := 1) f κ ρ s r dirs U := by
    unfold nativeJetPlaneFamilyMass
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      ← enorm_eq_nnnorm]
    ring
  rw [heq]
  exact ENNReal.mul_lt_top enorm_lt_top h

/-- **Finite plane mass of the untrimmed one-source rows.**  For every member and every degree
weight `ρt ≥ 1` there are a spatial exponent `κ > 0` and a coupling radius, before the chart, such
that the untrimmed one-source carry and Wick rows of the first shell step from the combined plane
seed have finite plane family mass at weight `ρt` and scale one. -/
theorem packet7W4MarkedUntrimmedMass_small (P : VacuumPacketOneMember W support s b)
    (ρt : ℝ) (hρt : 1 ≤ ρt) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
      nativeJetPlaneFamilyMass (m := 1)
        (nativePositionMarkedUntrimmedDegree
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2) κ ρt 1 1
        (nativePositionMarkedUntrimmedDirections
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2)
        (nativePositionMarkedUntrimmedRows
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2
          (packet7C3SelectedChart P i) g 0
          (packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g 1
            (packet7W4OrdinaryZeroWords P i g))) < ⊤ := by
  classical
  obtain ⟨θ, Γ, κw, hθ, hΓ, hκw, HW⟩ := selectedPositionMarkedWickCoefficient_mass_lt_top P
  let A : ℝ := 2 * ρt + 4 * Real.sqrt Γ + 1
  have hsq := Real.sqrt_nonneg Γ
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  obtain ⟨dO, CO, κO, hdO, hCO, hκO, HO⟩ := packet7W4_exists_seedData_ordinaryZeroWords P A hA1
  obtain ⟨κ1, d1, hκ1, hd1, H1⟩ :=
    packet7W1SelectedCombinedPlaneSeed_sectorOne_planeMass_lt_top P (2 * A) (by linarith)
  obtain ⟨κ2, d2, hκ2, hd2, H2⟩ :=
    packet7W1SelectedCombinedPlaneSeed_sectorOne_planeMass_lt_top P (2 * ρt) (by linarith)
  have hρt0 : 0 < ρt := by linarith
  obtain ⟨rz, hrz, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  let κ : ℝ := min κw (min κO (min κ1 κ2))
  have hκ : 0 < κ := lt_min hκw (lt_min hκO (lt_min hκ1 hκ2))
  have hκw' : κ ≤ κw := min_le_left _ _
  have hκO' : κ ≤ κO := (min_le_right _ _).trans (min_le_left _ _)
  have hκ1' : κ ≤ κ1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hκ2' : κ ≤ κ2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hdθ : 0 < 1 / (2 * (θ * CO)) := by positivity
  refine ⟨κ, min (min dO (min d1 d2)) (min rz (1 / (2 * (θ * CO)))), hκ,
    lt_min (lt_min hdO (lt_min hd1 hd2)) (lt_min hrz hdθ), ?_⟩
  intro i g hg
  simp only [lt_min_iff] at hg
  obtain ⟨⟨hgO, hg1, hg2⟩, hgz, hgθ⟩ := hg
  let D := packet7C3SelectedChart P i
  have hρt0 : 0 < ρt := by linarith
  have hzr : g ∈ Metric.ball (0 : ℂ) rz := by
    rw [Metric.mem_ball, dist_zero_right]; exact hgz
  have hz : ‖nativeStepRatio D g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]; exact (hratio i g hzr).trans (by norm_num)
  have hζ : ‖(nativeDivisor D g 0)⁻¹‖ ≤ 2 := by
    have h1 : nativeDivisor D g 0 = 1 + nativeStepRatio D g 0 := rfl
    have h2 : (1 / 2 : ℝ) ≤ ‖nativeDivisor D g 0‖ := by
      rw [h1]
      have := norm_sub_norm_le (1 : ℂ) (-(nativeStepRatio D g 0))
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; exact h2)
  obtain ⟨seedT, hdata⟩ := HO i g hgO κ hκ hκO'
  have hE0le := hdata.2.2.1
  have hM1 := H1 i g hg1.le κ hκ1' (packet7W4OrdinaryZeroWords P i g)
  have hM2 := H2 i g hg2.le κ hκ2' (packet7W4OrdinaryZeroWords P i g)
  have hE1n := (markedFamilyMass_normalize_le _ κ A 1 1 (by linarith) one_pos _ _
    (nativeDivisor D g 0) hζ).trans_lt hM1
  have hE0lt := hE0le.trans_lt ENNReal.ofReal_lt_top
  have hE0lt' : nativeJetPlaneFamilyMass (m := 0)
      ((Packet7W1SelectedCombinedBase D 1).2.degree 0) κ A 1 1
      ((Packet7W1SelectedCombinedBase D 1).2.directions 0)
      ((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) 0) < ⊤ :=
    hE0lt
  have hsmall : ENNReal.ofReal θ * nativeJetPlaneFamilyMass (m := 0)
      ((Packet7W1SelectedCombinedBase D 1).2.degree 0) κ A 1 1
      ((Packet7W1SelectedCombinedBase D 1).2.directions 0)
      ((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) 0) ≤ 1 / 2 := by
    have h1 : θ * (CO * ‖g‖) ≤ 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (θ * CO))).mp hgθ
      nlinarith
    calc _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (CO * ‖g‖) := mul_le_mul' le_rfl hE0le
      _ = ENNReal.ofReal (θ * (CO * ‖g‖)) := (ENNReal.ofReal_mul hθ.le).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h1
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hWin : ∀ n l, (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ) ^ 0)⁻¹ • y)
      ∂((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) n l).variation)
      < ⊤ := by
    intro n
    refine Fin.cases (motive := fun n => ∀ l, (∫⁻ y, referencePlanar_steinerWeight κ
      (((2 : ℝ) ^ 0)⁻¹ • y)
      ∂((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) n l).variation)
      < ⊤) ?_ (fun n' => ?_) n
    · intro l
      simpa [scale_zero_eq] using scaledSteinerMass_lt_top_of_planeFamilyMass
        ((Packet7W1SelectedCombinedBase D 1).2.degree 0)
        ((Packet7W1SelectedCombinedBase D 1).2.directions 0)
        ((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) 0)
        κ A 1 1 hκ.le (by linarith) one_pos
        (fun l => (Packet7W1SelectedCombinedBase D 1).2.positive 0 l) hE0lt'.ne l
    · have hn : n' = 0 := Fin.eq_zero n'
      subst hn
      intro l
      simpa [scale_zero_eq] using markedFamilyMass_steiner_lt_top
        ((Packet7W1SelectedCombinedBase D 1).2.degree 1) κ (2 * A) 1 1 (by linarith) one_pos
        ((Packet7W1SelectedCombinedBase D 1).2.directions 1)
        ((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) 1)
        hM1.ne l
  have hdirs : ∀ n l k, ((Packet7W1SelectedCombinedBase D 1).2.directions n l k).length ≤ 2 :=
    combinedBase_directions_length' D
  have hW := HW i g 0 hz κ hκ.le hκw' (Packet7W1SelectedCombinedBase D 1).2
    (packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) hdirs hWin
    ρt A hρt0 (by dsimp [A]; linarith) (by dsimp [A]; linarith) (by dsimp [A]; linarith)
    (by
      have h4 : Real.sqrt Γ ≤ A / 4 := by dsimp [A]; linarith
      calc Γ = Real.sqrt Γ ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ (A / 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2)
    (by simpa [scale_zero_eq] using hE0lt') (by simpa [scale_zero_eq] using hE1n)
    (by simpa [scale_zero_eq] using hsmall)
  simp only [scale_zero_eq] at hW
  have hUnt : nativeJetPlaneFamilyMass (m := 1)
      (nativePositionMarkedUntrimmedDegree (Packet7W1SelectedCombinedBase D 1).2) κ ρt 1 1
      (nativePositionMarkedUntrimmedDirections (Packet7W1SelectedCombinedBase D 1).2)
      (nativePositionMarkedUntrimmedRows (Packet7W1SelectedCombinedBase D 1).2 D g 0
        (packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g))) < ⊤ := by
    unfold nativeJetPlaneFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have h := (markedFamilyMass_normalize_le _ κ ρt 1 1 hρt0.le one_pos _ _
        (nativeDivisor D g 0) hζ).trans_lt hM2
      unfold nativeJetPlaneFamilyMass at h
      exact h
    · unfold nativeJetPlaneFamilyMass at hW
      exact hW
  exact hUnt

/-- **The sector-one analytic data on a small disc.**  For every member there is a coupling radius,
before the chart, such that `Packet7W4MarkedAnalyticData P i g` holds for every chart and every
coupling of modulus below it: flavour neutrality of the untrimmed one-source rows
(`selectedMarkedUntrimmedRows_neutral_uniform`), finite first moments of their fermion slots
(from the finite plane mass of the carry and Wick rows) and the plane size data of the fermion
restrictions of their Taylor trims at the radius `2 * infraredScale D.shell 0`. -/
theorem packet7W4MarkedAnalyticData_small (P : VacuumPacketOneMember W support s b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
      Packet7W4MarkedAnalyticData P i g := by
  classical
  have hCs : 1 ≤ planeSizeConst support := one_le_planeSizeConst support
  let c : ℝ := 4 * planeSizeConst support
  let ρt : ℝ := c ^ 2
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  have hρt : 1 ≤ ρt := by dsimp [ρt]; nlinarith
  obtain ⟨κ, r1, hκ, hr1, HU⟩ := packet7W4MarkedUntrimmedMass_small P ρt hρt
  obtain ⟨dN, hdN, hNeut⟩ := selectedMarkedUntrimmedRows_neutral_uniform P
  refine ⟨min r1 dN, lt_min hr1 hdN, ?_⟩
  intro i g hg
  have hUnt := HU i g (lt_of_lt_of_le hg (min_le_left _ _))
  have hgN : ‖g‖ < dN := lt_of_lt_of_le hg (min_le_right _ _)
  let D := packet7C3SelectedChart P i
  have hρt0 : 0 < ρt := by linarith
  have hdirs : ∀ n l k, ((Packet7W1SelectedCombinedBase D 1).2.directions n l k).length ≤ 2 :=
    combinedBase_directions_length' D
  have hdeg : ∀ ℓ, 0 < nativePositionMarkedUntrimmedDegree (Packet7W1SelectedCombinedBase D 1).2 ℓ := by
    rintro (l | x)
    · exact (Packet7W1SelectedCombinedBase D 1).2.positive 1 l
    · exact x.2.val.degree_pos
  have hlen : ∀ ℓ k, (nativePositionMarkedUntrimmedDirections
      (Packet7W1SelectedCombinedBase D 1).2 ℓ k).length ≤ 2 := by
    rintro (l | x) k
    · exact hdirs 1 l k
    · exact hdirs _ _ _
  refine ⟨hNeut i g hgN, ?_, ?_⟩
  · intro ℓ l
    exact markedFamilyMass_firstMoments _ κ ρt 1 1 hκ.le hρt0 one_pos one_pos _ _ hUnt.ne ℓ l
  · have hRs : planeSlotConst D * (2 * infraredScale D.shell 0) ≤ c * (1 / 2) := by
      have h := planeSlotConst_selected_le P i
      have hsc : infraredScale D.shell 0 = D.shell.dStar.val := by simp [infraredScale]
      rw [hsc]
      have h' : planeSlotConst D * (2 * D.shell.dStar.val) ≤ planeSizeConst support :=
        h.trans (le_max_right _ _)
      dsimp only [c]
      linarith
    have hR : 0 ≤ 2 * infraredScale D.shell 0 := by
      have : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
      positivity
    exact planeLabelSizeData_markedTrimRows D _ _ _ _ hdeg hlen hκ hρt0 one_pos
      ((markedFamilyMass_half_le _ κ ρt 1 hρt0.le one_pos _ _).trans_lt
        (ENNReal.mul_lt_top (by norm_num) hUnt)) hR hc1 hRs le_rfl

/-- **Size data of the untrimmed one-source rows.**  For every member there is a coupling radius,
before the chart, below which the fermion restrictions of the untrimmed one-source rows of the
first shell, rescaled by any constant `b₀`, have the plane size data at the momentum radius
`2 * infraredScale D.shell 0`: the input `hsize` of the untrimmed integration step. -/
theorem packet7W4MarkedUntrimmedSizeData_small (P : VacuumPacketOneMember W support s b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
      ∀ b₀ : ℂ, PlaneLabelSizeData (packet7C3SelectedChart P i)
        (nativePositionMarkedUntrimmedDegree
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2)
        (nativePositionMarkedUntrimmedDirections
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2)
        (markedPush (nativePositionMarkedUntrimmedDegree
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2)
          (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows
            (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2
            (packet7C3SelectedChart P i) g 0
            (packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g 1
              (packet7W4OrdinaryZeroWords P i g)) ℓ))
        (2 * infraredScale (packet7C3SelectedChart P i).shell 0) := by
  classical
  have hCs : 1 ≤ planeSizeConst support := one_le_planeSizeConst support
  let ρt : ℝ := planeSizeConst support ^ 2
  have hρt : 1 ≤ ρt := by dsimp [ρt]; nlinarith
  obtain ⟨κ, r1, hκ, hr1, HU⟩ := packet7W4MarkedUntrimmedMass_small P ρt hρt
  refine ⟨r1, hr1, fun i g hg b₀ => ?_⟩
  have hUnt := HU i g hg
  let D := packet7C3SelectedChart P i
  have hdirs : ∀ n l k, ((Packet7W1SelectedCombinedBase D 1).2.directions n l k).length ≤ 2 :=
    combinedBase_directions_length' D
  have hlen : ∀ ℓ k, (nativePositionMarkedUntrimmedDirections
      (Packet7W1SelectedCombinedBase D 1).2 ℓ k).length ≤ 2 := by
    rintro (l | x) k
    · exact hdirs 1 l k
    · exact hdirs _ _ _
  have hRs : planeSlotConst D * (2 * infraredScale D.shell 0) ≤ planeSizeConst support * 1 := by
    have h := planeSlotConst_selected_le P i
    have hsc : infraredScale D.shell 0 = D.shell.dStar.val := by simp [infraredScale]
    rw [hsc, mul_one]
    exact h.trans (le_max_right _ _)
  have hR : 0 ≤ 2 * infraredScale D.shell 0 := by
    have : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
    positivity
  exact planeLabelSizeData_markedPush D _ _
    (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows (Packet7W1SelectedCombinedBase D 1).2 D g 0
      (packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) ℓ)
    hκ.le (by positivity) one_pos hlen (markedFamilyMass_smul_lt_top _ κ ρt 1 1 _ _ b₀ hUnt).ne hR
    hCs hRs le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
