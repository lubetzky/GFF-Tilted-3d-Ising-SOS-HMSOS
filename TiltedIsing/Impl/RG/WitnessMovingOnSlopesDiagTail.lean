-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagCount
import TiltedIsing.Impl.RG.HeightCurrentGaussianLimit
import TiltedIsing.Impl.RG.CoefficientRgWeakEventMass
import Mathlib.Tactic

/-! # Assemblies from the diagonal-torus bundle 

Copies of `Packet6WitnessMovingOnSlopesAtWitnessTail` for `Packet6MovingCardsAtWitnessOnSlopesDiag` (the one-insertion bound on
the matched moving first step, one shared exponent, the canonical normalization bound restricted to `ξ ∈ F.K` and diagonal tori). -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

local instance packet6WitnessTailMatchingFintypeOnSlopesDiag (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

private def packet6NormalizedWeightOnSlopesDiag (w : LiquidHoneycombWeights) : NormalizedLiquidWeight :=
  ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩

private theorem packet6NormalizedWeight_toLiquidOnSlopesDiag (w : LiquidHoneycombWeights) :
    (packet6NormalizedWeightOnSlopesDiag w).toLiquidHoneycombWeights = w := by
  cases w
  rfl

private theorem packet6NormalizedWeightSet_compactOnSlopesDiag
    (W : CoefficientRgCompactLiquidWeightSet) :
    IsCompact (packet6NormalizedWeightOnSlopesDiag '' W.weights) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [Set.image_image]
  let coords (z : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
  have hc : Continuous coords :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  convert W.coordinates_compact.image hc using 1
  rw [Set.image_image]
  rfl

private theorem packet6SlopeDensityMap_continuousOnSlopesDiag
    (F : Family) (hK : CompactPositiveSlopes F.K) :
    Continuous (fun θ : F.K => coefficientRgOpenDensityOfSlopes θ.1.1 θ.1.2
      (hK.2 θ.1 θ.2)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h₁ : Continuous (fun θ : F.K => θ.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun θ : F.K => θ.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hd : Continuous (fun θ : F.K => 1 + θ.1.1 + θ.1.2) :=
    (continuous_const.add h₁).add h₂
  have hn (θ : F.K) : 1 + θ.1.1 + θ.1.2 ≠ 0 := by
    have hp := hK.2 θ.1 θ.2
    exact ne_of_gt (by linarith [hp.1, hp.2])
  fin_cases i
  · change Continuous (fun θ : F.K => θ.1.1 / (1 + θ.1.1 + θ.1.2))
    exact h₁.div hd hn
  · change Continuous (fun θ : F.K => θ.1.2 / (1 + θ.1.1 + θ.1.2))
    exact h₂.div hd hn
  · change Continuous (fun θ : F.K => 1 / (1 + θ.1.1 + θ.1.2))
    exact continuous_const.div hd hn

private theorem packet6TuningRate_tendsto_zeroOnSlopesDiag
    (C₀ c₀ C₁ : ℝ) (hc₀ : 0 < c₀) :
    Tendsto (fun β : ℝ => C₁ * coefficientRgMovingScale C₀ c₀ β)
      atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hc₀)).const_mul
      (C₁ * C₀)
  simpa [coefficientRgMovingScale, Function.comp_def, neg_mul, mul_assoc, mul_left_comm,
    mul_comm] using h

/-- Conditional assembly statement for the supplied-mark conclusion.
For each compact weight set, the first input packages the separate
one-insertion bound and canonical normalization lower bound. The other
analytic inputs are fixed-zero tuning and central-sector lower bound;
the parity and free-law inputs discharge the theorem.
The standing source inputs `Admissible F` and `F.marks = some m` are fixed
parameters. -/
def Packet6WitnessTailConditionalAssemblyOnSlopesDiag (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (_hF : Admissible F) (_hm : F.marks = some m) : Prop :=
  (∀ K : Set NormalizedLiquidWeight, IsCompact K → Packet6MovingCardsAtWitnessOnSlopesDiag F m K) →
    Packet6FixedZeroTuningPremise F →
      Packet6InteractingCentralSectorPremise F →
        HoneycombTorusParitySignInput → FreeLiquidLawExistenceInput → WitnessTail F m

/-- Conditional assembly with the C.3 tuning and central-sector
statements. The bundle is the diagonal one: the one-insertion bound is on the matched moving first step with
the witness at one shared exponent, and the canonical normalization bound is restricted to slopes in `F.K`
and diagonal tori (`Packet6CanonicalNormalizationLowerBoundPremiseOnDiagonal`). -/
def Packet6WitnessTailConditionalAssemblyC3OnSlopesDiag (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (_hF : Admissible F) (_hm : F.marks = some m) : Prop :=
  (∀ K : Set NormalizedLiquidWeight, IsCompact K → Packet6MovingCardsAtWitnessOnSlopesDiag F m K) →
    Packet6FixedZeroTuningPremiseC3 F →
      Packet6InteractingCentralSectorPremiseC3 F →
        HoneycombTorusParitySignInput → FreeLiquidLawExistenceInput → WitnessTail F m

/-- W-4b. The conditioned supplied-mark tail follows from the corrected one-insertion
and canonical normalization statements (the one-insertion bound on the matched moving first step with the witness at one shared exponent,
the canonical normalization bound restricted to slopes in `F.K` and diagonal tori), the exact
family fixed-zero tuning and central-sector statements, and the honeycomb-parity and free-liquid inputs. -/
theorem packet6_witnessTail_of_correctedCardsOnSlopesDiag
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (hF : Admissible F) (_hm : F.marks = some m)
    (hCards : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      Packet6MovingCardsAtWitnessOnSlopesDiag F m K)
    (hTuning : Packet6FixedZeroTuningPremise F)
    (hCentral : Packet6InteractingCentralSectorPremise F)
    (hparity : HoneycombTorusParitySignInput)
    (_hexistence : FreeLiquidLawExistenceInput) : WitnessTail F m := by
  let hSlope := hF.1
  obtain ⟨W, r, hr, hWnear⟩ := coefficientRgCompactLiquidWeightSet_near_slopes F.K hSlope
  let Wnorm : Set NormalizedLiquidWeight := packet6NormalizedWeightOnSlopesDiag '' W.weights
  have hWnorm : IsCompact Wnorm := packet6NormalizedWeightSet_compactOnSlopesDiag W
  have hcan :=
    packet6_canonicalWitnessCount_of_movingCardsAtWitnessOnSlopesDiag
      F m Wnorm hparity (hCards Wnorm hWnorm)
  obtain ⟨Ctail, ctail, hCtail, hctail, hevCan⟩ := hcan

  let ρmap := fun θ : F.K => coefficientRgOpenDensityOfSlopes θ.1.1 θ.1.2
    (hSlope.2 θ.1 θ.2)
  have hρmap : Continuous ρmap := packet6SlopeDensityMap_continuousOnSlopesDiag F hSlope
  let Kρ : Set OpenDensitySimplex := Set.range ρmap
  have hKρ : IsCompact Kρ := by
    letI packet6FamilyCompact : CompactSpace F.K := isCompact_iff_compactSpace.mp hSlope.1
    exact isCompact_range hρmap
  obtain ⟨m₀, hm₀, V, hV, hKV, hmargin⟩ :=
    coefficientRgFreeWeightRatios_uniform_of_isCompact Kρ hKρ

  obtain ⟨MP, C₀, c₀, C₁, βTune, hC₀, hc₀, hC₁, hβTune, htune⟩ := hTuning Kρ hKρ
  obtain ⟨cStar, βCentral, hcStar, hβCentral, hcentralAll⟩ :=
    hCentral Kρ hKρ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  obtain ⟨rE, CE, hrE, hCE, hcentral⟩ := hcentralAll ∅

  let δ := min m₀ (m₀ * (r / 2))
  have hδ : 0 < δ := lt_min hm₀ (mul_pos hm₀ (half_pos hr))
  have hrate := packet6TuningRate_tendsto_zeroOnSlopesDiag C₀ c₀ C₁ hc₀
  have hevLt : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β < δ :=
    (tendsto_order.mp hrate).2 δ hδ
  have hevSmall : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β ≤ δ :=
    hevLt.mono fun _ h => h.le

  refine ⟨Ctail / cStar, ctail, div_pos hCtail hcStar, hctail, ?_⟩
  filter_upwards [hevCan, eventually_ge_atTop βTune, eventually_ge_atTop βCentral,
    hevSmall] with β hCanβ hβTuneNow hβCentralNow hsmall
  intro hb
  obtain ⟨N, hN⟩ := hCanβ hb
  refine ⟨N, ?_⟩
  intro n a b hn hx hd
  let D := F.D.slice β
  let T := coefficientRgSelectedDiagonalTorus D n a b hd
  let hT := coefficientRgSelectedDiagonalTorus_mem D n a b hd
  let hL := coefficientRgSelectedDiagonalTorus_lattice D n a b hd
  let ξ : ℝ × ℝ := (((a : ℕ) : ℝ) / (n : ℕ), ((b : ℕ) : ℝ) / (n : ℕ))
  let hξ : ξ ∈ D.parameterRange := coefficientRgSlopeMemSlice F.range hx β
  let hξF : ξ ∈ F.D.parameterRange := F.range hx
  let θ : F.K := ⟨ξ, hx⟩
  let ρ : OpenDensitySimplex := ρmap θ
  have hρK : ρ ∈ Kρ := ⟨θ, rfl⟩
  let counts := coefficientRgDiagonalCounts n a b
  have hk := coefficientRgDiagonalSector_nonempty n a b hL
  have hcoords : ∀ i : Fin 3,
      ρ.1 i = (counts i : ℝ) / coefficientRgCanonicalVolume T := by
    intro i
    rw [coefficientRgCanonicalVolume_eq_torusArea T n a b hL]
    change coefficientRgDensity ξ.1 ξ.2 i = _
    exact (coefficientRgDiagonalCount_div_volume n a b i).symm
  obtain ⟨w, P, hTuned⟩ := htune β hβTuneNow hb ξ hξF ρ hρK
  have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
    change ((-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi))
    simp [Real.pi_nonneg]
  have hratioBound : coefficientRgLiquidWeightRatioDistance w ρ ≤ δ := by
    have hpoint := hTuned.2.2 0 (by norm_num) 0 hzero
    have hpoint' : coefficientRgLiquidWeightRatioDistance w ρ ≤
        C₁ * coefficientRgMovingScale C₀ c₀ β :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hpoint
    exact hpoint'.trans hsmall
  have hmargin := hmargin ρ (hKV hρK)
  have hlogBound : ‖coefficientRgLogLiquidCoordinates w -
      coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤ r := by
    have hratioSmall : coefficientRgLiquidWeightRatioDistance w ρ ≤ m₀ :=
      hratioBound.trans (min_le_left _ _)
    have hlog := coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance w ρ hm₀
      hmargin.1 hmargin.2 hratioSmall
    have hdiv : δ / m₀ ≤ r / 2 := by
      apply (div_le_iff₀ hm₀).2
      dsimp [δ]
      simp [mul_assoc, mul_left_comm, mul_comm]
    calc
      ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤
          2 * (coefficientRgLiquidWeightRatioDistance w ρ / m₀) := hlog
      _ ≤ 2 * (δ / m₀) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hratioBound hm₀.le) (by norm_num)
      _ ≤ r := by linarith
  have hwW : w ∈ W.weights := (hWnear θ) w hlogBound
  let wn := packet6NormalizedWeightOnSlopesDiag w
  have hwn : wn ∈ Wnorm := ⟨w, hwW, rfl⟩
  have hwnLiquid : wn.toLiquidHoneycombWeights = w := packet6NormalizedWeight_toLiquidOnSlopesDiag w
  refine ⟨hk, ?_⟩
  intro z s hs
  have hcanonical := hN ξ hx n a b hn T hT
    (coefficientRgSelectedDiagonalTorus_scale D n a b hd) hL wn hwn z s hs
  rw [hwnLiquid] at hcanonical
  obtain ⟨hne, ν, response, _hLaw, hMass, _hRadius, _hSource⟩ :=
    hcentral β hβCentralNow hb ξ hξF T hT counts hk ρ hρK hcoords w P hTuned
  have hCounts : counts = physicalTorusOrientationCounts n a b := by
    funext i
    fin_cases i <;> rfl
  have hMassPhysical : cStar ≤ coefficientRgPMFEventMass
      (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) := by
    simpa only [counts, hCounts] using hMass
  have hMassEq := hmsosWitnessCanonicalEventMass_eq_sectorMass D hb hξ T hT w hne
    (physicalTorusOrientationCounts n a b)
  have hsectorMass : cStar ≤ interactingWitnessCanonicalSectorMass
      (D.torusCoefficient β ξ T hT) w (physicalTorusOrientationCounts n a b) := by
    rw [← hMassEq]
    exact hMassPhysical
  have hFpos : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 :=
    fun M => D.torusWeight_positive β hb ξ hξ T hT M
  let marked := m.slice β
  have hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator
          (interactingWitnessEvent (marked.marked β ξ T hT) z s M.1) ≤
        interactingWitnessCount (marked.marked β ξ T hT) z s M.1 := by
    intro M
    exact interactingWitness_event_le_count_of_envelopeBounds D marked
      w β hb ξ hξ T hT (D.fatSize β)
      (marked.marked_size β hb ξ hξ T hT) z s hs M.1
  have hsector := interactingWitnessSectorProbability_le_of_sectorMass
    (D.torusCoefficient β ξ T hT) hFpos w (physicalTorusOrientationCounts n a b)
    (marked.marked β ξ T hT) z s hle cStar hcStar hsectorMass
  have hsectorCanonical : interactingWitnessSectorProbability
      (D.torusCoefficient β ξ T hT) counts (marked.marked β ξ T hT) z s ≤
        interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
          (marked.marked β ξ T hT) z s / cStar := by
    simpa only [hCounts] using hsector
  have hpmf := coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
    D hb hξ T hT counts hk marked z s
  calc
    coefficientRgPMFEventMass (coefficientRgSectorLaw D hb hξ T hT
      counts hk)
        (fun M => coefficientRgEnvelopeMarkedTailEvent marked hb hξ T hT z s M) =
      interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
        counts (marked.marked β ξ T hT) z s := by
          exact hpmf
    _ ≤ interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
        (marked.marked β ξ T hT) z s / cStar := hsectorCanonical
    _ ≤ (Ctail * Real.exp (-ctail * max (s : ℝ) (D.fatSize β))) / cStar :=
          div_le_div_of_nonneg_right hcanonical hcStar.le
    _ = Ctail / cStar * Real.exp (-ctail * max (s : ℝ) (D.fatSize β)) := by ring

/-- W-4b. The conditioned supplied-mark tail follows from the corrected one-insertion
and canonical normalization statements (the one-insertion bound on the matched moving first step with the witness at one shared exponent,
the canonical normalization bound restricted to slopes in `F.K` and diagonal tori), the exact
family fixed-zero tuning and central-sector statements, and the honeycomb-parity and free-liquid inputs. -/
theorem packet6_witnessTail_of_correctedCardsC3OnSlopesDiag
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (hF : Admissible F) (_hm : F.marks = some m)
    (hCards : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      Packet6MovingCardsAtWitnessOnSlopesDiag F m K)
    (hTuning : Packet6FixedZeroTuningPremiseC3 F)
    (hCentral : Packet6InteractingCentralSectorPremiseC3 F)
    (hparity : HoneycombTorusParitySignInput)
    (_hexistence : FreeLiquidLawExistenceInput) : WitnessTail F m := by
  let hSlope := hF.1
  obtain ⟨W, r, hr, hWnear⟩ := coefficientRgCompactLiquidWeightSet_near_slopes F.K hSlope
  let Wnorm : Set NormalizedLiquidWeight := packet6NormalizedWeightOnSlopesDiag '' W.weights
  have hWnorm : IsCompact Wnorm := packet6NormalizedWeightSet_compactOnSlopesDiag W
  have hcan :=
    packet6_canonicalWitnessCount_of_movingCardsAtWitnessOnSlopesDiag
      F m Wnorm hparity (hCards Wnorm hWnorm)
  obtain ⟨Ctail, ctail, hCtail, hctail, hevCan⟩ := hcan

  let ρmap := fun θ : F.K => coefficientRgOpenDensityOfSlopes θ.1.1 θ.1.2
    (hSlope.2 θ.1 θ.2)
  have hρmap : Continuous ρmap := packet6SlopeDensityMap_continuousOnSlopesDiag F hSlope
  let Kρ : Set OpenDensitySimplex := Set.range ρmap
  have hKρ : IsCompact Kρ := by
    letI packet6FamilyCompact : CompactSpace F.K := isCompact_iff_compactSpace.mp hSlope.1
    exact isCompact_range hρmap
  obtain ⟨m₀, hm₀, V, hV, hKV, hmargin⟩ :=
    coefficientRgFreeWeightRatios_uniform_of_isCompact Kρ hKρ

  obtain ⟨MP, C₀, c₀, C₁, βTune, hC₀, hc₀, hC₁, hβTune, htune⟩ := hTuning Kρ hKρ
  obtain ⟨cStar, βCentral, hcStar, hβCentral, hcentralAll⟩ :=
    hCentral Kρ hKρ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  obtain ⟨rE, CE, hrE, hCE, hcentral⟩ := hcentralAll ∅

  let δ := min m₀ (m₀ * (r / 2))
  have hδ : 0 < δ := lt_min hm₀ (mul_pos hm₀ (half_pos hr))
  have hrate := packet6TuningRate_tendsto_zeroOnSlopesDiag C₀ c₀ C₁ hc₀
  have hevLt : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β < δ :=
    (tendsto_order.mp hrate).2 δ hδ
  have hevSmall : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β ≤ δ :=
    hevLt.mono fun _ h => h.le

  refine ⟨Ctail / cStar, ctail, div_pos hCtail hcStar, hctail, ?_⟩
  filter_upwards [hevCan, eventually_ge_atTop βTune, eventually_ge_atTop βCentral,
    hevSmall] with β hCanβ hβTuneNow hβCentralNow hsmall
  intro hb
  obtain ⟨Ncan, hCanAt⟩ := hCanβ hb
  obtain ⟨N₀, hcentralβ⟩ := hcentral β hβCentralNow hb
  refine ⟨max Ncan N₀, ?_⟩
  intro n a b hn hx hd
  let D := F.D.slice β
  let T := coefficientRgSelectedDiagonalTorus D n a b hd
  let hT := coefficientRgSelectedDiagonalTorus_mem D n a b hd
  let hL := coefficientRgSelectedDiagonalTorus_lattice D n a b hd
  let ξ : ℝ × ℝ := (((a : ℕ) : ℝ) / (n : ℕ), ((b : ℕ) : ℝ) / (n : ℕ))
  let hξF : ξ ∈ F.D.parameterRange := F.range hx
  let hξ : ξ ∈ D.parameterRange := coefficientRgMemSliceParameterRange F.D hξF β
  let θ : F.K := ⟨ξ, hx⟩
  let ρ : OpenDensitySimplex := ρmap θ
  have hρK : ρ ∈ Kρ := ⟨θ, rfl⟩
  let counts := coefficientRgDiagonalCounts n a b
  have hk := coefficientRgDiagonalSector_nonempty n a b hL
  have hNcan : Ncan ≤ n :=
    (Nat.le_max_left Ncan N₀).trans hn
  have hN₀ : N₀ ≤ n :=
    (Nat.le_max_right Ncan N₀).trans hn
  have hN₀T : N₀ ≤ (T.scale : ℕ) := by
    rw [coefficientRgSelectedDiagonalTorus_scale D n a b hd]
    exact hN₀
  have hcoords : ∀ i : Fin 3,
      ρ.1 i = (counts i : ℝ) / coefficientRgCanonicalVolume T := by
    intro i
    rw [coefficientRgCanonicalVolume_eq_torusArea T n a b hL]
    change coefficientRgDensity ξ.1 ξ.2 i = _
    exact (coefficientRgDiagonalCount_div_volume n a b i).symm
  obtain ⟨w, P, hTuned⟩ := htune β hβTuneNow hb ξ hξF ρ hρK
  have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
    change ((-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi))
    simp [Real.pi_nonneg]
  have hratioBound : coefficientRgLiquidWeightRatioDistance w ρ ≤ δ := by
    have hpoint := hTuned.2.2 0 (by norm_num) 0 hzero
    have hpoint' : coefficientRgLiquidWeightRatioDistance w ρ ≤
        C₁ * coefficientRgMovingScale C₀ c₀ β :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hpoint
    exact hpoint'.trans hsmall
  have hmargin := hmargin ρ (hKV hρK)
  have hlogBound : ‖coefficientRgLogLiquidCoordinates w -
      coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤ r := by
    have hratioSmall : coefficientRgLiquidWeightRatioDistance w ρ ≤ m₀ :=
      hratioBound.trans (min_le_left _ _)
    have hlog := coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance w ρ hm₀
      hmargin.1 hmargin.2 hratioSmall
    have hdiv : δ / m₀ ≤ r / 2 := by
      apply (div_le_iff₀ hm₀).2
      dsimp [δ]
      simp [mul_assoc, mul_left_comm, mul_comm]
    calc
      ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤
          2 * (coefficientRgLiquidWeightRatioDistance w ρ / m₀) := hlog
      _ ≤ 2 * (δ / m₀) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hratioBound hm₀.le) (by norm_num)
      _ ≤ r := by linarith
  have hwW : w ∈ W.weights := (hWnear θ) w hlogBound
  let wn := packet6NormalizedWeightOnSlopesDiag w
  have hwn : wn ∈ Wnorm := ⟨w, hwW, rfl⟩
  have hwnLiquid : wn.toLiquidHoneycombWeights = w := packet6NormalizedWeight_toLiquidOnSlopesDiag w
  refine ⟨hk, ?_⟩
  intro z s hs
  have hcanonical := hCanAt ξ hx n a b hNcan T hT
    (coefficientRgSelectedDiagonalTorus_scale D n a b hd) hL wn hwn z s hs
  rw [hwnLiquid] at hcanonical
  obtain ⟨hne, ν, response, _hLaw, hMass, _hRadius, _hSource⟩ :=
    hcentralβ ξ hξF T hT hN₀T counts hk ρ hρK hcoords w P hTuned
  have hCounts : counts = physicalTorusOrientationCounts n a b := by
    funext i
    fin_cases i <;> rfl
  have hSliceProofEq :
      coefficientRgMemSliceParameterRange F.D hξF β = hξ := by
    exact Subsingleton.elim _ _
  have hCanonicalLawEq :
      coefficientRgCanonicalLaw D hb
        (coefficientRgMemSliceParameterRange F.D hξF β) T hT w hne =
      coefficientRgCanonicalLaw D hb hξ T hT w hne := by
    rw [← hSliceProofEq]
  have hMassGeSubtype :
      @coefficientRgPMFEventMass _ (Subtype.fintype IsRGTorusPerfectEdgeMatching)
        (coefficientRgCanonicalLaw D hb
          (coefficientRgMemSliceParameterRange F.D hξF β) T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) _ ≥ cStar := by
    simpa only [D] using hMass
  have hMassPhysicalSubtype : cStar ≤
      @coefficientRgPMFEventMass _ (Subtype.fintype IsRGTorusPerfectEdgeMatching)
        (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) _ := by
    rw [← hCanonicalLawEq]
    exact ge_iff_le.mp (by simpa only [counts, hCounts] using hMassGeSubtype)
  have hMassPhysical : cStar ≤ coefficientRgPMFEventMass
      (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) := by
    exact le_of_eventMass_le_of_event_eq hMassPhysicalSubtype rfl le_rfl
  have hMassEq := hmsosWitnessCanonicalEventMass_eq_sectorMass D hb hξ T hT w hne
    (physicalTorusOrientationCounts n a b)
  have hsectorMass : cStar ≤ interactingWitnessCanonicalSectorMass
      (D.torusCoefficient β ξ T hT) w (physicalTorusOrientationCounts n a b) := by
    exact le_of_eventMass_le_of_event_eq hMassPhysical rfl (by rw [hMassEq])
  have hFpos : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 :=
    fun M => D.torusWeight_positive β hb ξ hξ T hT M
  let marked := m.slice β
  have hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator
          (interactingWitnessEvent (marked.marked β ξ T hT) z s M.1) ≤
        interactingWitnessCount (marked.marked β ξ T hT) z s M.1 := by
    intro M
    exact interactingWitness_event_le_count_of_envelopeBounds D marked
      w β hb ξ hξ T hT (D.fatSize β)
      (marked.marked_size β hb ξ hξ T hT) z s hs M.1
  have hsector := interactingWitnessSectorProbability_le_of_sectorMass
    (D.torusCoefficient β ξ T hT) hFpos w (physicalTorusOrientationCounts n a b)
    (marked.marked β ξ T hT) z s hle cStar hcStar hsectorMass
  have hsectorCanonical : interactingWitnessSectorProbability
      (D.torusCoefficient β ξ T hT) counts (marked.marked β ξ T hT) z s ≤
        interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
          (marked.marked β ξ T hT) z s / cStar := by
    simpa only [hCounts] using hsector
  have hpmf := coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
    D hb hξ T hT counts hk marked z s
  calc
    coefficientRgPMFEventMass (coefficientRgSectorLaw D hb hξ T hT
      counts hk)
        (fun M => coefficientRgEnvelopeMarkedTailEvent marked hb hξ T hT z s M) =
      interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
        counts (marked.marked β ξ T hT) z s := by
          exact hpmf
    _ ≤ interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
        (marked.marked β ξ T hT) z s / cStar := hsectorCanonical
    _ ≤ (Ctail * Real.exp (-ctail * max (s : ℝ) (D.fatSize β))) / cStar :=
          div_le_div_of_nonneg_right hcanonical hcStar.le
    _ = Ctail / cStar * Real.exp (-ctail * max (s : ℝ) (D.fatSize β)) := by ring

/-- Assemble the sector limit, height limit, and supplied-mark tail from the same-law
8, and 9 and the corrected statements with the honeycomb-parity and free-liquid inputs. -/
theorem packet10_conclusions_of_jointLawCards_and_witnessCardsOnSlopesDiag
    (F : Family) (hF : Admissible F)
    (hJoint : Packet10JointLawCards F hF)
    (hCards : ∀ m : CoefficientRgMarkedEnvelopeFamily F.D, F.marks = some m →
      ∀ K : Set NormalizedLiquidWeight, IsCompact K → Packet6MovingCardsAtWitnessOnSlopesDiag F m K)
    (hTuning : Packet6FixedZeroTuningPremise F)
    (hCentral : Packet6InteractingCentralSectorPremise F)
    (hparity : HoneycombTorusParitySignInput)
    (_hexistence : FreeLiquidLawExistenceInput) : Conclusions F := by
  refine ⟨?_, fun m hm =>
    packet6_witnessTail_of_correctedCardsOnSlopesDiag F m hF hm (hCards m hm) hTuning hCentral hparity
      _hexistence⟩
  intro x y hx
  obtain ⟨β₀, _, hCold⟩ := hJoint
  filter_upwards [hF.2.2.1, eventually_ge_atTop β₀] with β hb hβ
  obtain ⟨ν, hSector, hMixing, AD, hP8, hP9⟩ := hCold β hβ hb x y hx
  have hSecond : HmsosDiagonalHeightSecondMoment ν := by
    obtain ⟨_, _, _, _, _, hSecond⟩ := hP8
    exact hSecond
  obtain ⟨aStar, Ld, hParams, hGFF⟩ :=
    packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants ν AD hP8 hP9
  have hDet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hSigma : 0 < Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) :=
    Real.sqrt_pos.2 (div_pos hParams.1 (abs_pos.2 hDet))
  exact ⟨hb, ν, hSector, hMixing, hSecond, _, hSigma, Ld, hGFF⟩

/-- Assemble the sector limit, height limit, and supplied-mark tail from the same-law
8, and 9 and the C.3 statements with the honeycomb-parity and free-liquid inputs. -/
theorem packet10_conclusions_of_jointLawCards_and_witnessCardsC3OnSlopesDiag
    (F : Family) (hF : Admissible F)
    (hJoint : Packet10JointLawCards F hF)
    (hCards : ∀ m : CoefficientRgMarkedEnvelopeFamily F.D, F.marks = some m →
      ∀ K : Set NormalizedLiquidWeight, IsCompact K → Packet6MovingCardsAtWitnessOnSlopesDiag F m K)
    (hTuning : Packet6FixedZeroTuningPremiseC3 F)
    (hCentral : Packet6InteractingCentralSectorPremiseC3 F)
    (hparity : HoneycombTorusParitySignInput)
    (_hexistence : FreeLiquidLawExistenceInput) : Conclusions F := by
  refine ⟨?_, fun m hm =>
    packet6_witnessTail_of_correctedCardsC3OnSlopesDiag F m hF hm (hCards m hm) hTuning hCentral hparity
      _hexistence⟩
  intro x y hx
  obtain ⟨β₀, _, hCold⟩ := hJoint
  filter_upwards [hF.2.2.1, eventually_ge_atTop β₀] with β hb hβ
  obtain ⟨ν, hSector, hMixing, AD, hP8, hP9⟩ := hCold β hβ hb x y hx
  have hSecond : HmsosDiagonalHeightSecondMoment ν := by
    obtain ⟨_, _, _, _, _, hSecond⟩ := hP8
    exact hSecond
  obtain ⟨aStar, Ld, hParams, hGFF⟩ :=
    packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants ν AD hP8 hP9
  have hDet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hSigma : 0 < Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) :=
    Real.sqrt_pos.2 (div_pos hParams.1 (abs_pos.2 hDet))
  exact ⟨hb, ν, hSector, hMixing, hSecond, _, hSigma, Ld, hGFF⟩

end
end TiltedIsing.Impl.RG.Weak51

