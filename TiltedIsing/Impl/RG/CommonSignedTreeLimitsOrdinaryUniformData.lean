-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalUniformPaths
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalUniformPreparation
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.JetKernelTrimBound
import Mathlib.Tactic

/-! # Chart-uniform trim data for the ordinary item-6 chain

The ordinary item-6 chain (`KernelChart.actionLimitAtReference_ordinary`) takes its
chart-dependent constants from two places only: the fixed-trim estimates of the
chart's sampler (`KernelChart.ordinaryRem_normAt_le_pretrim`,
`KernelChart.fixedRem_exists_clm_of_valid`), and the unit slope `‖D.unitJet‖`
(through the unary local envelope and the kinetic address of the first input).
This file packages the first as a property of a class of charts with constants
chosen before the chart, and proves it for the physical Taylor charts, using the
single indexed sampler `coefficientRgReferenceSampler`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The one-step ordinary pretrim estimate of a chart at a fixed spatial rate,
with a given constant (the body of `KernelChart.ordinaryRem_normAt_le_pretrim`). -/
@[expose] def KernelChart.OrdinaryPretrimAt (D : KernelChart) (κ C : ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
    @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
    ∀ K : JetKernel D.p, K.pretrimNorm κ b (infraredScale D.shell j) < ⊤ →
      (D.rem (j + 1) K).normAt κ b (infraredScale D.shell (j + 1)) ≤
        ENNReal.ofReal C * K.pretrimNorm κ b (infraredScale D.shell j)

/-- The fixed remainder of a chart is a continuous linear map at a fixed spatial
rate (the body of `KernelChart.fixedRem_exists_clm_of_valid`). -/
@[expose] def KernelChart.OrdinaryRemCLMAt (D : KernelChart) (κ : ℝ) : Prop :=
  ∀ (j : ℕ) {b : ℝ} (hb : 1 ≤ b),
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, zero_lt_one.trans_le hb, hs⟩
    let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
    ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
      ∀ V, (L V).val = D.rem (j + 1) V.val

/-- A class of charts has uniform ordinary trim data: one spatial cap and, for
each rate below it, one pretrim constant, serving every chart of the class; each
chart of the class has a valid sampler at every positive shell. -/
@[expose] def OrdinaryUniformTrim (𝒟 : Set KernelChart) : Prop :=
  (∀ D ∈ 𝒟, ∀ j, D.sampler.Valid D.shell (j + 1)) ∧
  ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧ ∀ D ∈ 𝒟, D.OrdinaryPretrimAt κ C ∧ D.OrdinaryRemCLMAt κ

/-- The physical Taylor charts have uniform ordinary trim data. The sampler of
each chart is the sampler of its native shell chart, whose trim coincides
with that of the single indexed sampler. -/
theorem physical_ordinaryUniformTrim :
    OrdinaryUniformTrim {D | ∃ A : AdaptedInfraredCutoffData, D = physicalKernelChart A false} := by
  refine ⟨?_, ?_⟩
  · rintro D ⟨A, rfl⟩ j
    exact jetF54SamplingKernel_valid (physicalNativeShellChart A) (j + 1)
  let sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨cS, cap₀, hcS, hcap₀, hTrim⟩ := JetKernel.trim_normAt_le
  obtain ⟨cap₁, hcap₁, hCLM⟩ := physicalItem4_fixedTaylorRem_exists_clm
  refine ⟨min cap₀ cap₁, lt_min hcap₀ hcap₁, ?_⟩
  intro κ hκ hκcap
  obtain ⟨C₁, C₂, hC₁, _, hT⟩ := hTrim κ hκ (hκcap.trans (min_le_left _ _))
  let C := 6 * cS * max C₁ C₂
  have hC : 0 < C := by
    have : 0 < max C₁ C₂ := zero_lt_one.trans_le (hC₁.trans (le_max_left _ _))
    dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  rintro D ⟨A, rfl⟩
  refine ⟨?_, ?_⟩
  · intro b _ j _ K _
    let A' := physicalNativeShellChart A
    have hEq : (physicalKernelChart A false).rem (j + 1) K =
        @JetKernel.trim coefficientRgReferenceSampler _ K
          (physicalKernelChart A false).shell (j + 1) :=
      (coefficientRgReferenceSampler_trim A' K (j + 1)).symm
    rw [hEq]
    exact hT (physicalKernelChart A false).shell j (coefficientRgReferenceSampler_valid A' (j + 1))
      b _ K
  · intro j b hb
    exact hCLM hκ (hκcap.trans (min_le_right _ _)) A j (zero_lt_one.trans_le hb)

/-- The physical charts at the moving native charts of packet members of scale at
most a common cap form a class with uniform trim data and a uniform unit-slope
bound. -/
theorem physical_member_ordinaryUniform (support : ℝ) (hsupport : 0 < support) :
    ∃ cap U : ℝ, 0 < cap ∧ 0 < U ∧
      let 𝒟 : Set KernelChart := {D | ∃ (Wt : CoefficientRgCompactLiquidWeightSet)
        (s : {x : ℝ // 0 < x}) (b₀ : ℝ) (P : Weak51.VacuumPacketOneMember Wt support s b₀)
        (i : Wt.weights) (y : DressedSourceParameter s.val b₀),
        s.val ≤ cap ∧ D = physicalKernelChart (Weak51.movingNativeChart (P.O i y)) false}
      OrdinaryUniformTrim 𝒟 ∧ ∀ D ∈ 𝒟, ‖D.unitJet‖ ≤ U := by
  obtain ⟨cap, U, hcap, hU, hUnit⟩ := physicalItem4_unitJet_bound_on_member support hsupport
  refine ⟨cap, U, hcap, hU, ?_⟩
  intro 𝒟
  obtain ⟨hv, cap', hcap', hT⟩ := physical_ordinaryUniformTrim
  refine ⟨⟨fun D hD => ?_, cap', hcap', fun κ hκ hκc => ?_⟩, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hD
    exact hv _ ⟨_, rfl⟩
  · obtain ⟨C, hC, h⟩ := hT κ hκ hκc
    refine ⟨C, hC, fun D hD => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hD
    exact h _ ⟨_, rfl⟩
  · rintro D ⟨Wt, s, b₀, P, i, y, hs, rfl⟩
    exact hUnit Wt s b₀ P hs i y

end TiltedIsing.Impl.RG.Packet3
