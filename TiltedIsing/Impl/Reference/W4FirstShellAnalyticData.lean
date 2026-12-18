-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellClosedPhysical
public import TiltedIsing.Impl.Reference.W4FirstShellPretrimFinite
public import TiltedIsing.Impl.Reference.W4UniformFirstShell
public import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
public import TiltedIsing.Impl.Reference.PlaneUntrimmedMass
public import TiltedIsing.Impl.Reference.PlaneUntrimmedWick
public import TiltedIsing.Impl.Reference.PlaneLabelMassPlane
public import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
public import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource
import Mathlib.Tactic

/-! # Analytic data of the first shell on the physical seed words

Plane masses of the seed words and of their untrimmed Wick coefficients, the two
`PlaneLabelSizeData`, the history integrability `PlaneHintAt`, and the derivative-length and
neutrality data of the untrimmed rows, on a coupling disc independent of the chart. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Plane masses of the seed words and of their untrimmed Wick coefficients.**  For every
degree weight `a ≥ 1` there are a spatial exponent `κ₀` and a coupling radius `d`, both before the
chart, such that for every chart, every `‖g‖ < d` and every `κ ≤ κ₀` the plane family masses
at weight `a` and scale one of the seed words at depth zero and of their ordinary untrimmed Wick
coefficients are finite. -/
theorem selectedSeedWords_planeMass_lt_top
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0) κ a 1 1
        (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) < ⊤ ∧
      nativeJetPlaneFamilyMass
        (fun x : NativePositionOrdinaryWickIndex
          (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (nativePositionOrdinaryTrackSeedLabels.2.colors 0) => x.2.val.degree) κ a 1 1
        (fun x => x.2.val.directions (fun v => (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (x.1.2 v)))
        (nativePositionOrdinaryWickCoefficient (packet7C3SelectedChart P i) g 0
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0)) < ⊤ := by
  classical
  obtain ⟨θ, Γ, κw, hθ, hΓ, hκw, HW⟩ := selectedPositionOrdinaryWickCoefficient_mass_lt_top P
  obtain ⟨rz, hrz, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  let A : ℝ := 2 * a + 4 * Real.sqrt Γ + 1
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_nonneg Γ
    dsimp only [A]; linarith
  obtain ⟨dA, CA, κA, hdA, hCA, hκA, HA⟩ := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P A hA1
  obtain ⟨da, Ca, κa, hda, hCa, hκa, Ha⟩ := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P a ha
  refine ⟨min κw (min κA κa), min (min dA da) (min rz (1 / (2 * (θ * CA)))), lt_min hκw (lt_min hκA hκa),
    lt_min (lt_min hdA hda) (lt_min hrz (by positivity)), ?_⟩
  intro i g hg κ hκ hκ₀
  have hκw' : κ ≤ κw := hκ₀.trans (min_le_left _ _)
  have hκA' : κ ≤ κA := hκ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκa' : κ ≤ κa := hκ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgA : ‖g‖ < dA := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hga : ‖g‖ < da := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hgr : g ∈ Metric.ball (0 : ℂ) rz := by
    rw [Metric.mem_ball, dist_zero_right]; exact hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hgθ : ‖g‖ < 1 / (2 * (θ * CA)) := hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]
    exact (hratio i g hgr).trans (by norm_num)
  obtain ⟨_, V, hpin, _, _, hmassA, _⟩ := HA i g hgA κ hκ hκA'
  obtain ⟨_, V', hpin', _, _, hmassa, _⟩ := Ha i g hga κ hκ hκa'
  have hVA : V 0 = selectedOrdinaryUVSeedWords P i g 0 := hpin.1
  have hVa : V' 0 = selectedOrdinaryUVSeedWords P i g 0 := hpin'.1
  rw [hVA] at hmassA
  rw [hVa] at hmassa
  refine ⟨hmassa.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hsmall : ENNReal.ofReal θ *
      nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0) κ A 1 1
        (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) ≤ 1 / 2 := by
    refine (mul_le_mul' le_rfl hmassA).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    have h1 : θ * (CA * ‖g‖) ≤ 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (θ * CA))).mp hgθ
      nlinarith
    calc ENNReal.ofReal (θ * (CA * ‖g‖)) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h1
      _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hW := HW i g 0 hz κ hκ.le hκw'
    (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
    (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
    (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
    (selectedOrdinaryUVSeedWords P i g 0)
    (fun l => nativePositionOrdinaryTrackSeedLabels.2.positive 0 l)
    (fun l => nativePositionOrdinaryTrackSeedLabels.2.even 0 l)
    (fun _ _ => Nat.zero_le 2) a A (by linarith) (by linarith) (by
      have := Real.sqrt_nonneg Γ
      dsimp only [A]; linarith) (by
      dsimp only [A]; have := Real.sqrt_nonneg Γ; linarith) (by
      have h4 : Real.sqrt Γ ≤ A / 4 := by dsimp only [A]; have := Real.sqrt_nonneg Γ; linarith
      calc Γ = Real.sqrt Γ ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ (A / 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2)
    (by simpa using hmassA.trans_lt ENNReal.ofReal_lt_top) (by simpa using hsmall)
  simpa using hW

/-- The momentum-slot constant of the plane size data: `max 1 (64 ‖pair⁻¹‖² support²)`. -/
@[expose] noncomputable def planeSizeConst (support : ℝ) : ℝ :=
  max 1 (64 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 *
    support ^ 2)

theorem one_le_planeSizeConst (support : ℝ) : 1 ≤ planeSizeConst support := le_max_left _ _

/-- The size data of the seed words and of their untrimmed Wick coefficients at the momentum
radius `2 * infraredScale D.shell 0`, in terms of the masses at weight `2 * planeSizeConst ^ 2`. -/
theorem selectedSeedWords_sizeData_of_mass
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) {κ : ℝ} (hκ : 0 < κ)
    (hU : nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0) κ
        (2 * planeSizeConst support ^ 2) 1 1
        (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) < ⊤)
    (hW : nativeJetPlaneFamilyMass
        (fun x : NativePositionOrdinaryWickIndex
          (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (nativePositionOrdinaryTrackSeedLabels.2.colors 0) => x.2.val.degree) κ
        (2 * planeSizeConst support ^ 2) 1 1
        (fun x => x.2.val.directions (fun v => (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (x.1.2 v)))
        (nativePositionOrdinaryWickCoefficient (packet7C3SelectedChart P i) g 0
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0)) < ⊤) :
    PlaneLabelSizeData (packet7C3SelectedChart P i)
      (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
      (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
      (selectedOrdinaryUVSeedWords P i g 0) (2 * infraredScale (packet7C3SelectedChart P i).shell 0) ∧
    PlaneLabelSizeData (packet7C3SelectedChart P i)
      (fun x : NativePositionOrdinaryWickIndex
        (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
        (nativePositionOrdinaryTrackSeedLabels.2.colors 0) => x.2.val.degree)
      (fun x => x.2.val.directions (fun v => (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (x.1.2 v)))
      (nativePositionOrdinaryWickCoefficient (packet7C3SelectedChart P i) g 0
        (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0)) (2 * infraredScale (packet7C3SelectedChart P i).shell 0) := by
  have hc : 1 ≤ planeSizeConst support := one_le_planeSizeConst support
  have hρ : 0 < 2 * planeSizeConst support ^ 2 := by positivity
  have hρc : planeSizeConst support ^ 2 ≤ 2 * planeSizeConst support ^ 2 := by
    nlinarith [sq_nonneg (planeSizeConst support)]
  have hR : 0 ≤ 2 * infraredScale (packet7C3SelectedChart P i).shell 0 := by
    have : 0 < infraredScale (packet7C3SelectedChart P i).shell 0 :=
      div_pos (packet7C3SelectedChart P i).shell.dStar.property (by positivity)
    positivity
  have hRs : planeSlotConst (packet7C3SelectedChart P i) *
      (2 * infraredScale (packet7C3SelectedChart P i).shell 0) ≤ planeSizeConst support * 1 := by
    have h := planeSlotConst_selected_le P i
    have hsc : infraredScale (packet7C3SelectedChart P i).shell 0 =
        (packet7C3SelectedChart P i).shell.dStar.val := by simp [infraredScale]
    rw [hsc, mul_one]
    exact h.trans (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · exact planeLabelSizeData_of_planeMass (packet7C3SelectedChart P i) _ _ _ hκ.le hρ one_pos
      (fun l => nativePositionOrdinaryTrackSeedLabels.2.positive 0 l)
      (fun _ _ => by exact Nat.zero_le 2) hU.ne (R := 2 * infraredScale (packet7C3SelectedChart P i).shell 0) hR hc hRs hρc
  · exact planeLabelSizeData_of_planeMass (packet7C3SelectedChart P i) _ _ _ hκ.le hρ one_pos
      (fun x => x.2.val.degree_pos) (fun _ _ => by exact Nat.zero_le 2) hW.ne (R := 2 * infraredScale (packet7C3SelectedChart P i).shell 0) hR hc hRs hρc

/-- **The two `PlaneLabelSizeData` of the first shell, on small members.**  The premises
`hSizeU` and `hSizeW` of `packet7W4_firstShellConservedSums_of_depthZeroInvariant`, for the seed
words of the selected endpoint and their untrimmed Wick coefficients. -/
theorem selectedSeedWords_sizeData_small (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧ ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
        PlaneLabelSizeData (packet7C3SelectedChart P i)
          (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0)
          (2 * infraredScale (packet7C3SelectedChart P i).shell 0) ∧
        PlaneLabelSizeData (packet7C3SelectedChart P i)
          (fun x : NativePositionOrdinaryWickIndex
            (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
            (nativePositionOrdinaryTrackSeedLabels.2.colors 0) => x.2.val.degree)
          (fun x => x.2.val.directions
            (fun v => (nativePositionOrdinaryTrackSeedLabels.2.directions 0) (x.1.2 v)))
          (nativePositionOrdinaryWickCoefficient (packet7C3SelectedChart P i) g 0
            (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
            (selectedOrdinaryUVSeedWords P i g 0))
          (2 * infraredScale (packet7C3SelectedChart P i).shell 0) := by
  refine ⟨1, one_pos, fun W s b P _ => ?_⟩
  have ha : 1 ≤ 2 * planeSizeConst support ^ 2 := by
    have := one_le_planeSizeConst support
    nlinarith
  obtain ⟨κ₀, d, hκ₀, hd, H⟩ := selectedSeedWords_planeMass_lt_top P _ ha
  refine ⟨d / 2, half_pos hd, fun i g hg => ?_⟩
  obtain ⟨hU, hW⟩ := H i g (lt_of_le_of_lt hg (half_lt_self hd)) κ₀ hκ₀ le_rfl
  exact selectedSeedWords_sizeData_of_mass P i g hκ₀ hU hW

/-- **`PlaneHintAt` of the first shell, on small members.**  The premise `hHint` of
`packet7W4_firstShellConservedSums_of_depthZeroInvariant`: the history densities of the retained
subsets of the seed words are integrable, for every degree `m + 2` and every order `r + 1`. -/
theorem selectedSeedWords_planeHintAt_small (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧ ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
        ∀ m r, PlaneHintAt P i 0 (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0) g m r (0 : Fin (r + 1)) 1 := by
  refine ⟨1, one_pos, fun W s b P _ => ?_⟩
  have ha : 1 ≤ 2 * planeSizeConst support ^ 2 := by
    have := one_le_planeSizeConst support
    nlinarith
  obtain ⟨κ₀, d, hκ₀, hd, H⟩ := selectedSeedWords_planeMass_lt_top P _ ha
  obtain ⟨κH, hκH, HH⟩ := planeHintAt_of_spatialMass P
  obtain ⟨rz, hrz, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  refine ⟨min (d / 2) (rz / 2), lt_min (half_pos hd) (half_pos hrz), fun i g hg m r => ?_⟩
  have hgd : ‖g‖ < d := lt_of_le_of_lt (hg.trans (min_le_left _ _)) (half_lt_self hd)
  have hgr : g ∈ Metric.ball (0 : ℂ) rz := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hg.trans (min_le_right _ _)) (half_lt_self hrz)
  have hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]
    exact (hratio i g hgr).trans (by norm_num)
  have hκ : 0 < min κ₀ κH := lt_min hκ₀ hκH
  obtain ⟨hU, _⟩ := H i g hgd (min κ₀ κH) hκ (min_le_left _ _)
  have hρ : 0 < 2 * planeSizeConst support ^ 2 := by linarith
  have hfin : ∀ l, IsFiniteMeasure (selectedOrdinaryUVSeedWords P i g 0 l).variation :=
    fun _ => complexMeasure_isFiniteMeasure_variation _
  have := HH i g 0 hz (min κ₀ κH) hκ.le (min_le_right _ _)
    (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
    (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
    (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
    (selectedOrdinaryUVSeedWords P i g 0)
    (fun l => nativePositionOrdinaryTrackSeedLabels.2.positive 0 l)
    (fun _ _ => by exact Nat.zero_le 2) (fun l => by
      have := scaledSteinerMass_lt_top_of_planeFamilyMass
        (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
        (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) (min κ₀ κH) _ 1 1 hκ.le hρ one_pos
        (fun l => nativePositionOrdinaryTrackSeedLabels.2.positive 0 l) (by simpa using hU.ne) l
      simpa using this) m r (0 : Fin (r + 1)) 1
  exact this

/-- The plane family mass of the untrimmed carry and Wick rows is the sum of the masses of the
carry rows and of the Wick rows. -/
theorem untrimmedRows_planeMass_lt_top
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {I : Type*} (f : I → ℕ)
    (col : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ) (κ ρ r : ℝ)
    (hU : nativeJetPlaneFamilyMass f κ ρ r r dirs U < ⊤)
    (hW : nativeJetPlaneFamilyMass
      (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree) κ ρ r r
      (fun x => x.2.val.directions (fun v => dirs (x.1.2 v)))
      (nativePositionOrdinaryWickCoefficient D g j dirs U) < ⊤) :
    nativeJetPlaneFamilyMass (m := 0) (nativePositionOrdinaryUntrimmedDegree f col) κ ρ r r
      (nativePositionOrdinaryUntrimmedDirections f col dirs)
      (nativePositionOrdinaryUntrimmedRows f col D g j dirs U) < ⊤ := by
  unfold nativeJetPlaneFamilyMass
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  exact ENNReal.add_lt_top.mpr ⟨hU, hW⟩

/-- **Flavour neutrality of the untrimmed carry and Wick rows.**  The rows of a flavour neutral
family with the history integrability `PlaneHintAt` are flavour neutral or zero: a retained subset
with non-neutral colours of neutral blocks has vanishing coefficient. -/
theorem untrimmedRows_flavourNeutral
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1 / 2)
    {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [hfin : ∀ l, IsFiniteMeasure (U l).variation]
    (hU : ∀ l, PlaneFlavourNeutral (packet7C3SelectedChart P i) (col l) ∨ U l = 0)
    (hint : ∀ m r, PlaneHintAt P i j f col dirs U g m r (0 : Fin (r + 1)) 1) :
    ∀ l, PlaneFlavourNeutral (packet7C3SelectedChart P i)
        (nativePositionOrdinaryUntrimmedColors f col l) ∨
      nativePositionOrdinaryUntrimmedRows f col (packet7C3SelectedChart P i) g j dirs U l = 0 := by
  classical
  intro l
  cases l with
  | inl l => exact hU l
  | inr x =>
    obtain ⟨⟨r, p⟩, K, hKpos⟩ := x
    by_cases hKn : PlaneFlavourNeutral (packet7C3SelectedChart P i) K.colors
    · exact Or.inl hKn
    · refine Or.inr ?_
      change K.coefficient (nativePositionShellGeometryP (packet7C3SelectedChart P i) g j) 0
        (fun v => dirs (p v)) (noSource r) (fun v => U (p v)) (fun _ => 1)
        ((r + 1 : ℕ) : ℂ)⁻¹ = 0
      by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart P i) (col (p v))
      · refine K.coefficient_eq_zero_of_not_neutral (packet7C3SelectedChart P i) g j hz 0 _ _ _
          _ _ hall hKn ?_
        obtain ⟨t, ht⟩ := K.degree_even
        have hpos := K.degree_pos
        have hm : K.degree = (K.degree - 2) + 2 := by omega
        intro H
        have h1 := (hint (K.degree - 2) r p hall K hm H).const_mul
          (((r + 1 : ℕ) : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹ *
            ∏ v : Fin (r + 1), (fun _ : Fin (r + 1) => (1 : ℂ)) v ^ (f (p v) / 2))
        refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
        simp only [one_mul]
      · obtain ⟨v, hv⟩ := not_forall.mp hall
        exact K.coefficient_eq_zero_of_exists_zero (packet7C3SelectedChart P i) g j 0 _ _ _ _ _ v
          ((hU (p v)).resolve_left hv)

/-- **Exact momentum support of `bulk` at shell zero.**  Shell-zero version of
`bulk_exactMomentumSupport_one_of_shellBounds` (the same proof with `J = 0`, via
`packet7C3Seeded_exactMomentumSupport_of_shellBounds`). -/
theorem bulk_exactMomentumSupport_zero_of_shellBounds
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hI : (packet7C3SampledOrdinarySeed G (ν g)
      (1 + packet7C3SelectedNativeRatios G g 0)).ExactMomentumSupport
        (jetEnlargedSamplingRadius G 0))
    (hz : ‖packet7C3SelectedNativeRatios G g 0‖ < 1)
    (hreserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hS : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0))
      κ (infraredScale G.shell 0) c₁ cΓ))
    (hV : (bulk G ν g 0).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal x) :
    (bulk G ν g 0).ExactMomentumSupport (jetEnlargedSamplingRadius G 0) := by
  classical
  let z := packet7C3SelectedNativeRatios G g
  have hirr := packet7C3SampledOrdinarySeed_isIrrelevant G (ν g) (1 + z 0)
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  have hI' : (JetKernel.trim (packet7C3SampledOrdinarySeed G (ν g) (1 + z 0)) G.shell 0
      ).ExactMomentumSupport (jetEnlargedSamplingRadius G 0) := by
    rw [JetKernel.IsIrrelevant.trim_eq hirr]
    exact hI
  have key := packet7C3Seeded_exactMomentumSupport_of_shellBounds G
    (fun k => packet7C3ComplexQuartic G k g) z
    (JetKernel.trim (packet7C3SampledOrdinarySeed G (ν g) (1 + z 0)) G.shell 0) 0
    hκ hρ hx hsmall hI' (fun k hk => by rw [Nat.le_zero.mp hk]; exact hz)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) hreserve
    (fun k hk => by rw [Nat.le_zero.mp hk]; exact hS)
  have h1 := (key (fun k hk => by
    rw [Nat.le_zero.mp hk] at *
    have h := hV
    rw [bulk_eq_localize_add_jetFlowFromWithSampling] at h
    exact h) 0 le_rfl).1
  rw [bulk_eq_localize_add_jetFlowFromWithSampling]
  exact h1

end TiltedIsing.Impl.Reference.Packet7R1
