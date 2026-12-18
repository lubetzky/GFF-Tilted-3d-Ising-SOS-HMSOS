-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafEnvelopeFidi
public import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorTunedChart
import TiltedIsing.Impl.Transfer.FreeWeightRootClassification
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Thickening

/-! # Prescribed-sector reduction on the actual cofinal HMSOS families -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open Filter Set Topology
open scoped Classical

/-- Law projection of `thm:canonical-local-limit` and
`thm:canonical-local-limit#uniform-in-weights` (Theorem 5.39 [`thm:canonical-local-limit`]). The estimate at rate one half uses the size cutoff of
§5.5.2 [`sec:finite-volume-sources`]. The physical source-series identification is a separate node. -/
def HmsosCanonicalLocalLimitLawLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K), K.Nonempty →
    CoefficientRgCanonicalLawAtRate (FH K hK) (1 / 2)

/-- `prop:fixed-zero-tuning` (Proposition 5.40 [`prop:fixed-zero-tuning`]). The actual HMSOS
coefficients are held fixed. The compact density set precedes the common
parameters and rate, which precede temperature and the moving density. -/
def HmsosFixedZeroTuningLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    CoefficientRgFixedZeroTuningStatement (FH K hK)

/-- Fixed-zero tuning at the parameters selected for the compact density set
(Proposition 5.40 [`prop:fixed-zero-tuning`]). The temperature threshold precedes all tuned outputs. -/
def TuneAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ) : Prop :=
  let F := FH K hK
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
    ∀ ρ : OpenDensitySimplex, ρ ∈ Q →
      CoefficientRgTunedDensityData (F.slice β) β hβ ξ
        (coefficientRgMemSliceParameterRange F hξ β) MP ρ C₀ c₀ C₁

/-- The interacting atom and source estimate at the same tuning parameters
(Proposition 5.42 [`prop:interacting-central-sector`]), uniform over every eligible tuned output. -/
def CentralAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ) : Prop :=
        ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
          ∀ E : Finset CoefficientRgEdge,
            ∃ r CE : ℝ, 0 < r ∧ 0 < CE ∧
              ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
                ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange),
                  ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
                    N ≤ (T.scale : ℕ) →
                    ∀ counts : Fin 3 → ℕ,
                      (hk : ∃ M : RGTorusPerfectEdgeMatching T,
                        rgTorusPerfectMatchingOrientationCounts M = counts) →
                      ∀ ρ : OpenDensitySimplex, ρ ∈ Q →
                        (∀ i : Fin 3, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
                        ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
                          CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ
                            (coefficientRgMemSliceParameterRange (FH K hK) hξ β) MP ρ C₀ c₀ C₁ w P →
                          ∃ hne : Nonempty (RGTorusPerfectEdgeMatching T),
                          ∃ ν : StationaryErgodicLozengeLaw,
                          ∃ response : CoefficientRgBulkSourceResponseData ν,
                            CoefficientRgCanonicalInfiniteVolumeLaw ((FH K hK).slice β) hb
                              (coefficientRgMemSliceParameterRange (FH K hK) hξ β) w ν ∧
                            coefficientRgPMFEventMass
                              (coefficientRgCanonicalLaw ((FH K hK).slice β) hb
                                (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT w hne)
                              (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) ≥ c ∧
                            r ≤ (response.sourceFunctional E).radius ∧
                            ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r →
                              ‖coefficientRgPMFSourceMgf
                                  (coefficientRgSectorLaw ((FH K hK).slice β) hb
                                    (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT counts hk)
                                  E A -
                                Complex.exp ((response.sourceFunctional E).limit A)‖ ≤
                                CE * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)

/-- `prop:interacting-central-sector` (Proposition 5.42 [`prop:interacting-central-sector`]). The central
atom and source comparison are for the active HMSOS slice and every
attainable count vector at a matching tuned weight and dispersion.
The comparison uses sufficiently large tori (the proof of Proposition 5.42 [`prop:interacting-central-sector`]), with the
cutoff after temperature and the finite-source set. -/
def HmsosInteractingCentralSectorLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    ∀ (Q : Set OpenDensitySimplex), IsCompact Q →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ),
        0 < C₀ → 0 < c₀ → 0 < C₁ →
        CentralAt K hK Q MP C₀ c₀ C₁

/-- Pairs fixed-zero tuning and the interacting central-sector estimates
at a single tuple chosen for the compact slope and density domains.
Tuning supplies an output at each density and the central estimates cover
every eligible output at that tuple (Proposition 5.40 [`prop:fixed-zero-tuning`]; Proposition 5.42 [`prop:interacting-central-sector`]). -/
def HmsosTunedSectorPairLeaf : Prop :=
  ∀ K hK Q, IsCompact Q →
    ∃ MP C₀ c₀ C₁, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧
      TuneAt K hK Q MP C₀ c₀ C₁ ∧ CentralAt K hK Q MP C₀ c₀ C₁

/-- The original tuning and central-sector leaves supply the joint tuple. -/
theorem qPair_of_old (ht : HmsosFixedZeroTuningLeaf) (hc : HmsosInteractingCentralSectorLeaf) :
    HmsosTunedSectorPairLeaf := by
  intro K hK Q hQ
  obtain ⟨MP, C₀, c₀, C₁, β₀, hC₀, hc₀, hC₁, hβ₀, htune⟩ := ht K hK Q hQ
  exact ⟨MP, C₀, c₀, C₁, hC₀, hc₀, hC₁, ⟨β₀, hβ₀, htune⟩,
    hc K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁⟩

/-- The shared-tuple leaf supplies the full original tuning leaf. -/
theorem qTuning_of_pair (h : HmsosTunedSectorPairLeaf) : HmsosFixedZeroTuningLeaf := by
  intro K hK Q hQ
  obtain ⟨MP, C₀, c₀, C₁, hC₀, hc₀, hC₁, htune, _⟩ := h K hK Q hQ
  obtain ⟨β₀, hβ₀, htune⟩ := htune
  exact ⟨MP, C₀, c₀, C₁, β₀, hC₀, hc₀, hC₁, hβ₀, htune⟩

/-- At each eligible count vector the pair supplies a tuned output and a
uniform positive bound for its canonical atom (Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem qLiveAtom (h : HmsosTunedSectorPairLeaf)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    let F := FH K hK
    ∃ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ c β₀ : ℝ),
      0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ (F.slice β).betaRange) →
        ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
          (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ (T.scale : ℕ) →
          ∀ counts : Fin 3 → ℕ,
            (∃ M : RGTorusPerfectEdgeMatching T,
              rgTorusPerfectMatchingOrientationCounts M = counts) →
            ∀ ρ : OpenDensitySimplex, ρ ∈ Q →
              (∀ i : Fin 3, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
              ∃ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup)
                (hne : Nonempty (RGTorusPerfectEdgeMatching T)),
                CoefficientRgTunedOutput (F.slice β) β hb ξ
                  (coefficientRgMemSliceParameterRange F hξ β) MP ρ C₀ c₀ C₁ w P ∧
                c ≤ coefficientRgPMFEventMass
                  (coefficientRgCanonicalLaw (F.slice β) hb
                    (coefficientRgMemSliceParameterRange F hξ β) T hT w hne)
                  (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) := by
  intro F
  obtain ⟨MP, C₀, c₀, C₁, hC₀, hc₀, hC₁, htune, hcentral⟩ := h K hK Q hQ
  obtain ⟨βZ, hβZ, htune⟩ := htune
  obtain ⟨c, βS, hc, _, hsource⟩ := hcentral
  obtain ⟨_, _, _, _, hsource⟩ := hsource ∅
  refine ⟨MP, C₀, c₀, C₁, c, max βZ βS, hC₀, hc₀, hC₁, hc,
    hβZ.trans_le (le_max_left _ _), fun β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := hsource β ((le_max_right _ _).trans hβ) hb
  refine ⟨N, fun ξ hξ T hT hsize counts hk ρ hρ hd => ?_⟩
  obtain ⟨w, P, htuned⟩ := htune β ((le_max_left _ _).trans hβ) hb ξ hξ ρ hρ
  obtain ⟨hne, _, _, _, hmass, _, _⟩ := hN ξ hξ T hT hsize counts hk ρ hρ hd w P htuned
  exact ⟨w, P, hne, htuned, hmass⟩

/-- Pressure part of `lem:pressure-equal-density` (Lemma 5.43 [`lem:pressure-equal-density`]).
The chart has the actual canonical log partition and gradient. Its compact
convex liquid domain is supplied at active temperature, inside the fixed
compact set of weights. The pressure error bound is uniform on that set beyond the empty-source
cutoff (§5.5.2 [`sec:finite-volume-sources`]; the proof of Lemma 5.43 [`lem:pressure-equal-density`]).
The equal-density conclusion follows separately from this chart and the
uniform canonical limit. -/
def HmsosCanonicalPressureLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet),
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ NP : ℕ, ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
          ∀ (U : Set (ℝ × ℝ)), IsCompact U → Convex ℝ U →
            U ⊆ interior (coefficientRgLogLiquidCoordinates '' W.weights) →
            ∃ data : CoefficientRgCanonicalPressureTailData ((FH K hK).slice β) hβ
              (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) U NP,
              data.pressure_error_constant ≤ C

/-- Insert the exact central-sector estimate into the prescribed-sector
source bundle. The matched output is allowed to vary with the exact
finite density, and the response is identified with the chart law at
that output's weights (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
private theorem hmsosPrescribedSectorSource_of_centralAt
    (J : Set (ℝ × ℝ)) (hJ : CompactPositiveSlopes J)
    {K : Set OpenDensitySimplex} {MP : CoefficientRgMatchedFlowParameters}
    {C₀ c₀ C₁ : ℝ} (hcentral : CentralAt J hJ K MP C₀ c₀ C₁) :
    let F := FH J hJ
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ {θ₁ θ₂ : ℝ} (hξ : (θ₁, θ₂) ∈ F.parameterRange)
        {U : Set (ℝ × ℝ)} {NP : ℕ}
        (data : CoefficientRgCanonicalPressureTailData (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F hξ β) U NP)
        {rE CE : Finset CoefficientRgEdge → ℝ} {Ncan : Finset CoefficientRgEdge → ℕ} {κ : ℝ},
        (∀ u : U, CoefficientRgCanonicalCylinderComparisonAt hβ
          (coefficientRgMemSliceParameterRange F hξ β)
          (data.weights u.val u.property) (data.law u.val u.property) rE CE Ncan κ) →
        (∀ s : CoefficientRgSelectedSectorSequence (F.slice β) θ₁ θ₂,
          ∃ u : ℕ+ → U, ∀ᶠ k in atTop,
            s.density k ∈ K ∧ ∃ P : PhysicalDispersionSetup,
              CoefficientRgTunedOutput (F.slice β) β hβ (θ₁, θ₂)
                (coefficientRgMemSliceParameterRange F hξ β) MP (s.density k) C₀ c₀ C₁
                (data.weights (u k).val (u k).property) P) →
        CoefficientRgPrescribedSectorSourceInputsAt data := by
  intro F
  obtain ⟨c, β₀, hc, hβ₀, hE⟩ := hcentral
  refine ⟨β₀, hβ₀, fun β hβle hβ θ₁ θ₂ hξ U NP data rE CE Ncan κ hcomp htuned => ?_⟩
  constructor
  intro s
  obtain ⟨u, hu⟩ := htuned s
  refine ⟨u, fun E => ?_⟩
  obtain ⟨r, C, hr, hC, hsource⟩ := hE E
  obtain ⟨N, hN⟩ := hsource β hβle hβ
  refine ⟨r, C, hr, hC, ?_⟩
  filter_upwards [hu, s.cofinal.eventually_ge_atTop N] with k hk hsize
  obtain ⟨hρ, P, hP⟩ := hk
  dsimp only
  let T := coefficientRgSelectedDiagonalTorus (F.slice β) (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hT := coefficientRgSelectedDiagonalTorus_mem (F.slice β) (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hL := coefficientRgSelectedDiagonalTorus_lattice (F.slice β) (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hk := coefficientRgDiagonalSector_nonempty (s.period k) (s.firstWinding k)
    (s.secondWinding k) hL
  obtain ⟨_, ν, R, hν, _, hrR, hbound⟩ :=
    hN (θ₁, θ₂) hξ T hT
      (by simpa only [T, coefficientRgSelectedDiagonalTorus_scale] using hsize)
      _ hk (s.density k) hρ
      (s.density_eq_counts k) (data.weights (u k).val (u k).property) P hP
  have he := (hcomp (u k)).unique ν hν
  cases he
  exact ⟨R, hrR, hbound⟩

private theorem densitySlope_inverse (θ : ℝ × ℝ) (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    let ρ := coefficientRgOpenDensityOfSlopes θ.1 θ.2 hθ
    (ρ.val 0 / ρ.val 2, ρ.val 1 / ρ.val 2) = θ := by
  have h : 1 + θ.1 + θ.2 ≠ 0 := ne_of_gt (by linarith [hθ.1, hθ.2])
  ext <;> simp [coefficientRgOpenDensityOfSlopes, coefficientRgDensity, h]

private theorem slopeDensity_inverse (ρ : OpenDensitySimplex) :
    coefficientRgOpenDensityOfSlopes (ρ.val 0 / ρ.val 2) (ρ.val 1 / ρ.val 2)
      ⟨div_pos (ρ.2.1 _) (ρ.2.1 _), div_pos (ρ.2.1 _) (ρ.2.1 _)⟩ = ρ := by
  have h₂ := (ρ.2.1 2).ne'
  have hsum : ρ.val 0 + ρ.val 1 + ρ.val 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using ρ.2.2
  have hden : (1 : ℝ) + ρ.val 0 / ρ.val 2 + ρ.val 1 / ρ.val 2 = 1 / ρ.val 2 := by
    apply (eq_div_iff h₂).mpr
    rw [add_mul, add_mul, div_mul_cancel₀ _ h₂, div_mul_cancel₀ _ h₂, one_mul]
    linarith
  apply Subtype.ext
  funext i
  change coefficientRgDensity _ _ i = ρ.val i
  fin_cases i <;> simp [coefficientRgDensity, hden, h₂]

private theorem exists_compactDensityNeighborhood
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ Q : Set OpenDensitySimplex, IsCompact Q ∧
      ∀ θ : K, Q ∈ 𝓝 (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property)) := by
  let J := expandedSlopes K hK
  let hJ := expandedSlopes_positive K hK
  let f (θ : J) := coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hJ.2 _ θ.property)
  let g (ρ : OpenDensitySimplex) := (ρ.val 0 / ρ.val 2, ρ.val 1 / ρ.val 2)
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have h₁ : Continuous (fun θ : J => θ.val.1) := continuous_fst.comp continuous_subtype_val
    have h₂ : Continuous (fun θ : J => θ.val.2) := continuous_snd.comp continuous_subtype_val
    have hd : Continuous (fun θ : J => 1 + θ.val.1 + θ.val.2) :=
      (continuous_const.add h₁).add h₂
    have hn (θ : J) : 1 + θ.val.1 + θ.val.2 ≠ 0 :=
      ne_of_gt (by linarith [(hJ.2 _ θ.property).1, (hJ.2 _ θ.property).2])
    fin_cases i
    · exact h₁.div hd hn
    · exact h₂.div hd hn
    · exact continuous_const.div hd hn
  have hg : Continuous g := by
    have hi (i : Fin 3) : Continuous (fun ρ : OpenDensitySimplex => ρ.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact ((hi 0).div (hi 2) fun ρ => (ρ.2.1 2).ne').prodMk
      ((hi 1).div (hi 2) fun ρ => (ρ.2.1 2).ne')
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ.1
  refine ⟨range f, isCompact_range hf, fun θ => ?_⟩
  have hmem : θ.val ∈ interior J :=
    (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 θ.property
  have hp := hg.continuousAt (x := coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property))
  have ht : J ∈ 𝓝 (g (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property))) := by
    rw [show g _ = θ.val from densitySlope_inverse _ _]
    exact mem_interior_iff_mem_nhds.mp hmem
  refine mem_of_superset (hp.preimage_mem_nhds ht) ?_
  intro ρ hρ
  exact ⟨⟨g ρ, hρ⟩, slopeDensity_inverse ρ⟩

private theorem smallRate_eventually (C₀ c₀ C₁ r : ℝ) (hc₀ : 0 < c₀) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, C₁ * coefficientRgMovingScale C₀ c₀ β < r := by
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
  have hexp := Real.tendsto_exp_atBot.comp
    (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₀)).mpr tendsto_id).comp hpow)
  have hzero : Tendsto (fun β => C₁ * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using (hexp.const_mul C₀).const_mul C₁
  exact hzero.eventually (gt_mem_nhds hr)

private theorem logRatio_bound_of_chart
    (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex) (b : ℝ)
    (hw : ‖coefficientRgLogLiquidCoordinates w -
      coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤ b) :
    ∀ i j : Fin 3, |Real.log (coefficientRgLiquidEdgeWeight w i /
        coefficientRgLiquidEdgeWeight w j) - Real.log (freeWeights ρ i / freeWeights ρ j)| ≤ 2 * b := by
  let w₀ := coefficientRgOrientedFreeWeights ρ
  have he (i : Fin 3) (v : LiquidHoneycombWeights) : 0 < coefficientRgLiquidEdgeWeight v i := by
    fin_cases i
    · exact v.c_pos
    · exact v.b_pos
    · exact v.a_pos
  have hr (i : Fin 3) :
      coefficientRgLiquidEdgeWeight w₀ i / coefficientRgLiquidEdgeWeight w₀ 0 =
        freeWeights ρ i / freeWeights ρ 0 := by
    have hh := (PiLp.norm_apply_le (WithLp.toLp 2 (fun i : Fin 3 =>
      coefficientRgLiquidEdgeWeight w₀ i / coefficientRgLiquidEdgeWeight w₀ 0 -
        freeWeights ρ i / freeWeights ρ 0)) i)
    change |coefficientRgLiquidEdgeWeight w₀ i / coefficientRgLiquidEdgeWeight w₀ 0 -
      freeWeights ρ i / freeWeights ρ 0| ≤ coefficientRgLiquidWeightRatioDistance w₀ ρ at hh
    rw [(coefficientRgOrientedFreeWeights_consistent ρ).1, abs_nonpos_iff] at hh
    exact sub_eq_zero.mp hh
  have hr' (i j : Fin 3) :
      coefficientRgLiquidEdgeWeight w₀ i / coefficientRgLiquidEdgeWeight w₀ j =
      freeWeights ρ i / freeWeights ρ j := by
    rw [← div_div_div_cancel_right₀ (he 0 w₀).ne', hr i, hr j,
      div_div_div_cancel_right₀ (freeWeights_positive ρ 0).ne']
  let Δ (i : Fin 3) := Real.log (coefficientRgLiquidEdgeWeight w i /
      coefficientRgLiquidEdgeWeight w 2) -
    Real.log (coefficientRgLiquidEdgeWeight w₀ i / coefficientRgLiquidEdgeWeight w₀ 2)
  have hb : 0 ≤ b := (norm_nonneg _).trans hw
  have hΔ (i : Fin 3) : |Δ i| ≤ b := by
    rw [Prod.norm_def, max_le_iff] at hw
    fin_cases i
    · exact hw.2
    · exact hw.1
    · simp [Δ, div_self (he 2 w).ne', div_self (he 2 w₀).ne', hb]
  intro i j
  rw [← hr' i j]
  have hdiff : Real.log (coefficientRgLiquidEdgeWeight w i /
        coefficientRgLiquidEdgeWeight w j) -
      Real.log (coefficientRgLiquidEdgeWeight w₀ i /
        coefficientRgLiquidEdgeWeight w₀ j) = Δ i - Δ j := by
    dsimp [Δ]
    simp only [Real.log_div (he _ _).ne' (he _ _).ne']
    ring
  rw [hdiff]
  exact (abs_sub _ _).trans (by linarith [hΔ i, hΔ j])

/-- The paper prerequisites of the fixed-sector limit. Each row is stated
on the enlarged HMSOS family. -/
structure HmsosFixedSectorLeaves : Prop where
  canonicalLocalLimit : HmsosCanonicalLocalLimitLawLeaf
  sectorPair : HmsosTunedSectorPairLeaf
  pressure : HmsosCanonicalPressureLeaf

/-- See the proof of Theorem 5.44 [`thm:fixed-sector-limit`]. The tuned finite weights lie eventually in a
pressure ball of radius proportional to the temperature error. The
source comparison identifies their subsequential laws there. Equal-density
uniqueness identifies all limits, including limits along different
windings, and the radius gives the required log-ratio bound. -/
theorem hmsosFixedSectorLeaf_of_sectorLeaves (h : HmsosFixedSectorLeaves) :
    HmsosFixedSectorLeaf := by
  intro K hK
  by_cases hempty : K = ∅
  · subst K
    exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, 1, 1, by norm_num,
      by norm_num, 1, by norm_num, fun _ _ _ _ _ hθ => (Set.notMem_empty _ hθ).elim⟩
  have hne := Set.nonempty_iff_ne_empty.mpr hempty
  let F := FH K hK
  obtain ⟨Q, hQ, hQnear⟩ := exists_compactDensityNeighborhood K hK
  obtain ⟨m, hm, hbudget⟩ := coefficientRgTunedLogWeightBudget_of_isCompact Q hQ
  obtain ⟨W, r, hr, hW⟩ := coefficientRgCompactLiquidWeightSet_and_chart_near_slopes K hK
  obtain ⟨MP, C₀, c₀, C₁, hC₀, hc₀, hC₁, htune, hcentral⟩ := h.sectorPair K hK Q hQ
  obtain ⟨βZ, hβZ, hZ⟩ := htune
  obtain ⟨βR, hR⟩ := eventually_atTop.mp (smallRate_eventually C₀ c₀ C₁
    (min m (r * m / 4)) hc₀ (lt_min hm (by positivity)))
  obtain ⟨βS, hβS, hS⟩ := hmsosPrescribedSectorSource_of_centralAt K hK hcentral
  have hcanon := h.canonicalLocalLimit K hK hne
  obtain ⟨Cr, s₀, hCr, hs₀, _, _, _, _, βresp, _, hresponse⟩ := hcanon W
  obtain ⟨κ, hκ, rE, CE, hrE, _, βcan, _, hcan⟩ :=
    coefficientRgCanonicalCylinderComparison_of_uniformLocalLimit hcanon W
  obtain ⟨βeq, _, heq⟩ := coefficientRgCanonicalEqualDensity_of_localLimit hcanon W
  obtain ⟨_, βP, _, _, hP⟩ := h.pressure K hK W
  obtain ⟨βD, hD⟩ := eventually_atTop.mp
    (coefficientRgSelectedSectorSequence_nonempty_of_containsDiagonalTori
      (hmsosCoefficientRgFamily_diagonalGuard K hK).1)
  let β₀ := max βZ (max βR (max βS (max βresp (max βcan (max βeq (max βP βD))))))
  have hcut {β : ℝ} (hβ : β₀ ≤ β) :
      βZ ≤ β ∧ βR ≤ β ∧ βS ≤ β ∧ βresp ≤ β ∧ βcan ≤ β ∧ βeq ≤ β ∧ βP ≤ β ∧ βD ≤ β := by
    simpa only [β₀, max_le_iff] using hβ
  refine ⟨C₀, c₀, 8 * C₁ / m, hC₀, hc₀, by positivity, Cr, s₀, hCr, hs₀, β₀,
    hβZ.trans_le (le_max_left _ _), fun β hge hb θ₁ θ₂ hθ => ?_⟩
  obtain ⟨hβZ', hβR', hβS', hβresp, hβcan, hβeq, hβP, hβD⟩ := hcut hge
  let ξ : ℝ × ℝ := (θ₁, θ₂)
  have hξ : ξ ∈ F.parameterRange := rangeH K hK hθ
  let hξβ := coefficientRgMemSliceParameterRange F hξ β
  have hpos := hK.2 _ hθ
  obtain ⟨s⟩ := hD β hβD hθ hpos.1 hpos.2
  let ρ₀ := coefficientRgOpenDensityOfSlopes θ₁ θ₂ hpos
  let z := coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ₀)
  let d := C₁ * coefficientRgMovingScale C₀ c₀ β
  have hd : 0 < d := by
    unfold d coefficientRgMovingScale
    positivity
  have hdm : d ≤ m := (hR β hβR').le.trans (min_le_left _ _)
  have hrad : 4 * d / m < r := by
    apply (div_lt_iff₀ hm).mpr
    have hh := (hR β hβR').trans_le (min_le_right _ _)
    linarith
  let U := Metric.closedBall z (4 * d / m)
  have hU : IsCompact U := isCompact_closedBall _ _
  have hUw (w : LiquidHoneycombWeights) (hw : coefficientRgLogLiquidCoordinates w ∈ U) :
      w ∈ W.weights := (hW ⟨ξ, hθ⟩).1 w
    ((show ‖coefficientRgLogLiquidCoordinates w - z‖ ≤ 4 * d / m from hw).trans hrad.le)
  have hUint : U ⊆ interior (coefficientRgLogLiquidCoordinates '' W.weights) := by
    have hball : Metric.ball z r ⊆ coefficientRgLogLiquidCoordinates '' W.weights := by
      exact Metric.ball_subset_closedBall.trans (hW ⟨ξ, hθ⟩).2
    apply (Metric.closedBall_subset_ball hrad).trans
    exact interior_maximal hball Metric.isOpen_ball
  obtain ⟨NP, hPβ⟩ := hP β hβP hb
  obtain ⟨data, _⟩ := hPβ θ₁ θ₂ hθ U hU (convex_closedBall _ _) hUint
  obtain ⟨Ncan, hCanβ⟩ := hcan β hβcan hb
  obtain ⟨_, hResponseβ⟩ := hresponse β hβresp hb
  have hweights (u : ℝ × ℝ) (hu : u ∈ U) : data.weights u hu ∈ W.weights :=
    hUw _ (by rw [data.weights_coordinates]; exact hu)
  have hcomp (u : U) : CoefficientRgCanonicalCylinderComparisonAt hb hξβ
      (data.weights u.val u.property) (data.law u.val u.property) rE CE Ncan κ := by
    have hw := hweights u.val u.property
    obtain ⟨ν, _, _, hc⟩ := hCanβ ξ hξ _ hw
    exact hc.unique _ (data.canonical_limit _ _) ▸ hc
  have hmix (u : U) : HmsosMixingLozengeLaw (data.law u.val u.property) := by
    have hw := hweights u.val u.property
    obtain ⟨ν, hm, hp, _⟩ := hCanβ ξ hξ _ hw
    exact ((hcomp u).unique ν hp) ▸ hm
  have hTune (q : CoefficientRgSelectedSectorSequence (F.slice β) θ₁ θ₂) :
      ∃ u : ℕ+ → U, ∀ᶠ k in atTop,
        q.density k ∈ Q ∧ ∃ P : PhysicalDispersionSetup,
          CoefficientRgTunedOutput (F.slice β) β hb ξ hξβ MP
            (q.density k) C₀ c₀ C₁ (data.weights (u k).val (u k).property) P := by
    have hQt : Q ∈ 𝓝 ρ₀ := hQnear ⟨ξ, hθ⟩
    have hρ := q.density_tendsto hpos.1 hpos.2
    choose w P ht using hZ β hβZ' hb ξ hξ
    let Wq (k : ℕ+) := if hk : q.density k ∈ Q then w (q.density k) hk
      else coefficientRgOrientedFreeWeights ρ₀
    have hT : ∀ᶠ k in atTop, q.density k ∈ Q ∧ ∃ P : PhysicalDispersionSetup,
        CoefficientRgTunedOutput (F.slice β) β hb ξ hξβ MP (q.density k) C₀ c₀ C₁ (Wq k) P := by
      filter_upwards [hρ.eventually hQt] with k hk
      refine ⟨hk, P (q.density k) hk, ?_⟩
      rw [show Wq k = w (q.density k) hk from dite_eq_left hk]
      exact ht (q.density k) hk
    have hδ : ∀ᶠ k in atTop, coefficientRgLiquidWeightRatioDistance (Wq k) (q.density k) ≤ d := by
      filter_upwards [hT] with k hk
      obtain ⟨_, P, hP⟩ := hk
      have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
        change ((-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi))
        simp [Real.pi_nonneg]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hP.2.2 0 (by decide) 0 hzero)
    have hsmall : 2 * (d / m) < 4 * d / m := by linarith [div_pos hd hm, mul_div_assoc 4 d m]
    have hclose : ∀ᶠ k in atTop, coefficientRgLogLiquidCoordinates (Wq k) ∈ U :=
      coefficientRgTunedLogWeights_eventually_mem_of_budget hsmall
      Metric.ball_subset_closedBall
      (continuous_coefficientRgFreeLogWeights.continuousAt.tendsto.comp hρ)
      (hbudget (mem_of_mem_nhds hQt) hρ Wq d hdm hδ)
    let u (k : ℕ+) : U := if hk : coefficientRgLogLiquidCoordinates (Wq k) ∈ U then
      ⟨_, hk⟩ else ⟨z, Metric.mem_closedBall_self (by positivity)⟩
    refine ⟨u, ?_⟩
    filter_upwards [hT, hclose] with k hk hku
    obtain ⟨hq, P, hP⟩ := hk
    have hlog : (u k).val = coefficientRgLogLiquidCoordinates (Wq k) := by
      change (if hk : coefficientRgLogLiquidCoordinates (Wq k) ∈ U then
        (⟨_, hk⟩ : U) else ⟨z, _⟩).val = _
      rw [dite_eq_left hku]
    have hw := coefficientRgLogLiquidCoordinates_injective ((data.weights_coordinates (u k).val (u k).property).trans hlog)
    exact ⟨hq, P, hw ▸ hP⟩
  have hsources := hS β hβS' hb hξ data hcomp hTune
  have hCompare := coefficientRgPrescribedSectorComparisonInputs_of_sourceComparisons
    hκ hrE hcomp hU hsources (fun u v hu hv => heq β hβeq hb ξ hξ U data u v hu hv
      (hweights u hu) (hweights v hv)) (fun u hu => hmix ⟨u, hu⟩)
  obtain ⟨v, hv, hρ, hmixed, hsector⟩ :=
    coefficientRgPrescribedSectorLocalLimit_of_comparisonInputs hpos.1 hpos.2 s hCompare
  let w := data.weights v hv
  have hwlog : ‖coefficientRgLogLiquidCoordinates w - z‖ ≤ 4 * d / m := by
    rw [data.weights_coordinates]
    exact hv
  have hnear := logRatio_bound_of_chart w ρ₀ _ hwlog
  obtain ⟨ν, _, hν, response, hRC, hRs, _⟩ := hResponseβ ξ hξ w (hweights v hv)
  have hsame : ν = data.law v hv := (hcomp ⟨v, hv⟩).unique ν hν
  subst ν
  refine ⟨data.law v hv, ⟨hmixed, hρ, hsector, w, data.canonical_limit v hv, ?_, ?_⟩, ?_⟩
  · dsimp only
    intro i j
    exact (hnear i j).trans_eq (by unfold d; ring)
  · exact ⟨response, hRC, hRs⟩
  · intro ν' hν'
    exact hmsosPrescribedSectorLimit_unique K hK hb hθ hν'.2.2.1 hsector

end TiltedIsing.Impl.Transfer

end
