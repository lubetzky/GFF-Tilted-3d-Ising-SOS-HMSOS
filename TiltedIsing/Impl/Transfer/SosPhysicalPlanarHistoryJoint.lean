-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosTheoremConditional
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartCenter
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryDisplacementTail
import TiltedIsing.Impl.Transfer.SosPhysicalComponentTailProof
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPhysicalLimit
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitJoint
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof
import Mathlib.Topology.MetricSpace.Thickening

/-! # Reconstruction of the SOS physical joint statement -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Dimers
noncomputable section

/-- Theorem 6.2 [`thm:sos-gff-complete`], §6.4 [`sec:sos-physical-limit`].
The displacement constants and moment constants are uniform on the fixed
compact positive slope range. -/
def SosPhysicalJointCompactSlopesStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c cstar c' : ℝ, 0 < C ∧ 0 < c ∧ 0 < cstar ∧ 0 < c' ∧
    ∃ Cp : ℝ → ℝ, (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
    ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ n Θ₁ Θ₂ : ℕ → ℕ+,
          HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
          (∀ᶠ k : ℕ in atTop,
            ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ cstar * (n k : ℕ) →
              sosPhysicalTripleMeasure β (n k) (Θ₁ k) (Θ₂ k)
                (sosK3DisplacementTailEvent 0 r) ≤
                ENNReal.ofReal (sosK3DisplacementTailBound β C c r)) ∧
          ∃ μ : ProbabilityMeasure SosPhysicalTriple,
            SosPhysicalTripleLocalLimit β θ₁ θ₂ μ ∧
            (∀ ν : ProbabilityMeasure SosPhysicalTriple,
              SosPhysicalTripleLocalLimit β θ₁ θ₂ ν → ν = μ) ∧
            (∀ r : ℕ, 1 ≤ r →
              (μ : Measure SosPhysicalTriple) (sosK3DisplacementTailEvent 0 r) ≤
                ENNReal.ofReal (sosK3DisplacementTailBound β C c r)) ∧
            ∀ p : ℝ, 0 < p →
              Integrable (fun a => (sosK3DisplacementMagnitude a 0 : ℝ) ^ p)
                (μ : Measure SosPhysicalTriple) ∧
              (∫ a, (sosK3DisplacementMagnitude a 0 : ℝ) ^ p
                ∂(μ : Measure SosPhysicalTriple)) ≤
                Cp p * Real.exp (-c' * β ^ ((2 : ℝ) / 5))

/-- The finite-volume clause of the compact-slope SOS displacement estimate,
eq. (6.17) [`eq:sos-displacement-tail`]; §6.4 [`sec:sos-physical-limit`]. -/
def SosFinitePhysicalDisplacementTailStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c cstar : ℝ, 0 < C ∧ 0 < c ∧ 0 < cstar ∧
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
          ∀ n Θ₁ Θ₂ : ℕ → ℕ+,
            HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
            ∀ᶠ k : ℕ in atTop,
              ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ cstar * (n k : ℕ) →
                sosPhysicalTripleMeasure β (n k) (Θ₁ k) (Θ₂ k)
                  (sosK3DisplacementTailEvent 0 r) ≤
                  ENNReal.ofReal (sosK3DisplacementTailBound β C c r)

/-- The all-chart joint law supplies the winding-independent physical limit
and both sorting identities after conditioning and decoding. -/
theorem sosPhysicalTripleLimitAndSorting_of_interactingWitnessTail
    (htail : SosInteractingWitnessTailStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
        HmsosMixingLozengeLaw L →
        ∃ μ : ProbabilityMeasure SosPhysicalTriple,
          SosPhysicalTripleLocalLimit β θ₁ θ₂ μ ∧
          (∀ᵐ p ∂(μ : Measure SosPhysicalTriple),
            physicalSosT1Height (p 1) = p 2 ∧ physicalSosT2Height (p 0) = p 1) := by
  obtain ⟨β₁, hβ₁, hdiag⟩ :=
    sosHistoryJointDiagonal_allChartCenters_of_interactingWitnessTail htail hθ₁ hθ₂
  obtain ⟨β₂, hscale⟩ := eventually_atTop.mp
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail).scalesAvailable
  refine ⟨max β₁ β₂, hβ₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ₀ L hL hmix
  have hb₁ := (le_max_left β₁ β₂).trans hβ₀
  have hβ := hβ₁.trans_le hb₁
  obtain ⟨Q, ⟨hQ, _, _⟩, _⟩ := hdiag β hb₁ hβ L hL hmix
  obtain ⟨N, hN⟩ := hscale β ((le_max_right _ _).trans hβ₀)
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨j, hj⟩ := (hw.1.eventually_ge_atTop N).exists
  have hR := (hN (n j) (a j) (b j) hj).some.radiusLower
  exact ⟨sosHistoryPalmTripleLaw Q,
    sosHistoryPalmTripleLaw_localLimit hR hθ₁ hθ₂ hL (hQ 0) ⟨N, hN⟩,
    sosHistoryPalmTripleLaw_sorting_ae hR hL (hQ 0) n a b hw⟩

/-- Assemble the exact SOS physical-joint proposition from the SOS RG
application and the finite-volume displacement estimate of eq. (6.17) [`eq:sos-displacement-tail`].
The countable tail transfer supplies the limiting bound and all moments. -/
theorem sosPhysicalJoint_of_rg_and_finiteDisplacementTail
    (hRg : SosCoefficientRgApplicationStatement)
    (hParity : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput)
    (hFinite : SosFinitePhysicalDisplacementTailStatement) :
    SosPhysicalJointCompactSlopesStatement := by
  intro K hK
  obtain ⟨hRgSlope, htail⟩ := hRg hParity (sosRgInput_of_externalInputs hParity hBulk)
  obtain ⟨C, c, cstar, hC, hc, hcstar, hfinite⟩ := hFinite K hK
  classical
  have hm (p : {p : ℝ // 0 < p}) :=
    sosPhysicalDisplacement_moments_of_limit_tail C c p.1 hC hc p.2
  choose Cp hCp hmoment using hm
  let Ctotal (p : ℝ) := if hp : 0 < p then Cp ⟨p, hp⟩ else 1
  refine ⟨C, c, cstar, c / 2, hC, hc, hcstar, by positivity,
    Ctotal, fun p hp => ?_, ?_⟩
  · simpa only [Ctotal, dite_eq_left hp] using hCp ⟨p, hp⟩
  intro θ₁ θ₂ hθ
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 (θ₁, θ₂) hθ
  obtain ⟨βRg, _, hRgβ⟩ := hRgSlope K hK
  obtain ⟨βJoint, hβJoint, hJoint⟩ :=
    sosPhysicalTripleLimitAndSorting_of_interactingWitnessTail htail hθ₁ hθ₂
  obtain ⟨βTail, _, hTail⟩ := hfinite θ₁ θ₂ hθ
  refine ⟨max βJoint (max βRg (max βTail 1)),
    hβJoint.trans_le (le_max_left _ _), ?_⟩
  intro β hβ₀ n a b hw
  have hb := (le_max_right βJoint _).trans hβ₀
  have hb' := (le_max_right βRg _).trans hb
  have hβone := (le_max_right βTail 1).trans hb'
  have hβ : 0 < β := zero_lt_one.trans_le hβone
  obtain ⟨L, hmix, hL, _⟩ := (hRgβ β ((le_max_left _ _).trans hb)).2 θ₁ θ₂ hθ
  obtain ⟨μ, hμ, _⟩ := hJoint β ((le_max_left _ _).trans hβ₀) L hL hmix
  have hf := hTail β ((le_max_left _ _).trans hb') n a b hw
  have hlim := sosPhysicalDisplacementTail_limit_of_finiteVolume
    β θ₁ θ₂ C c cstar hβ hcstar n a b hw μ hμ hf
  refine ⟨hf, μ, hμ, fun ν hν => ?_, hlim, fun p hp => ?_⟩
  · exact sosPhysicalTripleLocalLimit_unique β θ₁ θ₂ hβ hθ₁ hθ₂ ν μ hν hμ
  · simpa only [Ctotal, dite_eq_left hp, sosK3DisplacementMagnitude,
      sosPhysicalDisplacementMagnitude] using hmoment ⟨p, hp⟩ β hβone μ hlim

/-- The diagonal component estimate gives the physical displacement bound
with constants uniform on the compact range of limiting slopes. A compact
neighborhood of that range controls the finite-volume winding slopes. -/
theorem sosFinitePhysicalDisplacementTail_of_interactingWitnessTail
    (htail : SosInteractingWitnessTailStatement) :
    SosFinitePhysicalDisplacementTailStatement := by
  intro K hK
  let U : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
  obtain ⟨δ, hδ, hKU⟩ := hK.1.exists_cthickening_subset_open
    (isOpen_Ioi.prod isOpen_Ioi : IsOpen U) (fun p hp => hK.2 p hp)
  have hK' : CompactPositiveSlopes (Metric.cthickening δ K) :=
    ⟨hK.1.cthickening, fun _ hp => hKU hp⟩
  obtain ⟨C, c, hC, hc, hTail⟩ :=
    sosPhysicalDisplacementTail_of_componentTail (sosComponentTail_of_interactingWitnessTail htail) _ hK'
  obtain ⟨βTail, hTail⟩ := eventually_atTop.mp hTail
  obtain ⟨βScale, hScale⟩ := eventually_atTop.mp
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail).scalesAvailable
  refine ⟨C, c, 1, hC, hc, zero_lt_one, fun θ₁ θ₂ hθ => ?_⟩
  refine ⟨max 1 (max βTail βScale), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro β hβ n a b hw
  have hb := (le_max_right (1 : ℝ) _).trans hβ
  obtain ⟨N, hN⟩ := hTail β ((le_max_left _ _).trans hb)
  obtain ⟨N', hN'⟩ := hScale β ((le_max_right _ _).trans hb)
  have hSlope := (hw.2.1.prodMk_nhds hw.2.2).eventually
    (Metric.closedBall_mem_nhds (θ₁, θ₂) hδ)
  filter_upwards [hw.1.eventually_ge_atTop N, hw.1.eventually_ge_atTop N', hSlope]
    with k hk hk' hsl r hr hrn
  have hrn' : r ≤ (n k : ℕ) := by
    exact_mod_cast (show (r : ℝ) ≤ (n k : ℕ) by simpa using hrn)
  exact hN (n k) (a k) (b k) hk (Metric.closedBall_subset_cthickening hθ δ hsl)
    (hN' _ _ _ hk').some r hr hrn'

/-- Assemble the compact-slope physical SOS joint law from the exact SOS
coefficient-RG application, including its interacting witness tail. -/
theorem sosPhysicalJoint_of_rg
    (hRg : SosCoefficientRgApplicationStatement)
    (hParity : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) :
    SosPhysicalJointCompactSlopesStatement :=
  sosPhysicalJoint_of_rg_and_finiteDisplacementTail hRg hParity hBulk
    (sosFinitePhysicalDisplacementTail_of_interactingWitnessTail
      (hRg hParity (sosRgInput_of_externalInputs hParity hBulk)).2)

/-- At fixed slopes, the diagonal component bound and the actual Palm local
limit supply the second moment for every representative of the local
limit. This uses the compact-slope constant scope of the component bound. -/
theorem sosPhysicalTripleLimitAndSecondMoment_of_interactingWitnessTail
    (htail : SosInteractingWitnessTailStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
        HmsosMixingLozengeLaw L →
        ∃ μ : ProbabilityMeasure SosPhysicalTriple,
          SosPhysicalTripleLocalLimit β θ₁ θ₂ μ ∧
          ∀ ν : ProbabilityMeasure SosPhysicalTriple, SosPhysicalTripleLocalLimit β θ₁ θ₂ ν →
            Integrable (fun a => (sosK3DisplacementMagnitude a 0 : ℝ) ^ (2 : ℝ))
              (ν : Measure SosPhysicalTriple) := by
  obtain ⟨K, hK, _, hSlope⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨C, c, hC, hc, hTail⟩ :=
    sosPhysicalDisplacementTail_of_componentTail (sosComponentTail_of_interactingWitnessTail htail) K hK
  obtain ⟨βTail, hTail⟩ := eventually_atTop.mp hTail
  obtain ⟨βScale, hScale⟩ := eventually_atTop.mp
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail).scalesAvailable
  obtain ⟨βJoint, hβJoint, hJoint⟩ :=
    sosPhysicalTripleLimitAndSorting_of_interactingWitnessTail htail hθ₁ hθ₂
  refine ⟨max βJoint (max βTail (max βScale 1)),
    hβJoint.trans_le (le_max_left _ _), ?_⟩
  intro β hβ L hL hmix
  have hb := (le_max_right βJoint _).trans hβ
  have hb' := (le_max_right βTail _).trans hb
  obtain ⟨μ, hμ, _⟩ := hJoint β ((le_max_left _ _).trans hβ) L hL hmix
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨N, hN⟩ := hTail β ((le_max_left _ _).trans hb)
  obtain ⟨N', hN'⟩ := hScale β ((le_max_left _ _).trans hb')
  have hfinite : ∀ᶠ k in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 1 * (n k : ℕ) →
        sosPhysicalTripleMeasure β (n k) (a k) (b k) (sosPhysicalDisplacementTailEvent 0 r) ≤
          ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r) := by
    filter_upwards [hw.1.eventually_ge_atTop N, hw.1.eventually_ge_atTop N', hSlope n a b hw]
      with k hk hk' hsl r hr hrn
    have hrn' : r ≤ (n k : ℕ) := by
      exact_mod_cast (show (r : ℝ) ≤ (n k : ℕ) by simpa using hrn)
    exact hN (n k) (a k) (b k) hk hsl (hN' _ _ _ hk').some r hr hrn'
  obtain ⟨_, _, hbound⟩ :=
    sosPhysicalJoint_of_localLimit_and_finiteTail θ₁ θ₂ C c 1 hθ₁ hθ₂ hC hc zero_lt_one
  have hm := (hbound β ((le_max_right _ _).trans hb') n a b hw hfinite ν hν).2.2 2 (by norm_num)
  simpa only [sosK3DisplacementMagnitude, sosPhysicalDisplacementMagnitude] using hm.1

end
end TiltedIsing.Impl.Transfer
end
