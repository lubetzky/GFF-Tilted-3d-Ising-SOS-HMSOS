-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SchwartzRetainedGermCompact
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import TiltedIsing.Impl.RG.TracedFourSourceDisc
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # The unrestricted shell clause on a common chart disc -/

public section

open Filter Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- All charts with the compact width and discriminant bounds share the
same UV radius. Intersect it with the common receiving vacuum disc. -/
theorem packet9TerminalShellAnalyticEventual_on_compact_of_receivingVacua
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (hWidth : ∀ i, packet7InitialRadius (D i) / 2 ∈ Icc lo hi)
    (hDisc : ∀ i, d₀ ≤ (packet7C3Parameters (D i)).discriminant)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    {Rv : ℝ} (hRv : 0 < Rv)
    (hVac : ∀ i k, ∀ᶠ L : ℝ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) Rv,
      nativeReceivingVacuum (D i) z L k ≠ 0) :
    ∃ R > (0 : ℝ), ∀ i, Packet9TerminalShellAnalyticEventual (D i) R := by
  have hPos : Icc lo hi ⊆ Ioi (0 : ℝ) := fun _ h => hlo.trans_le h.1
  obtain ⟨Ru, hRu, hUV⟩ := packet9UV_schwartz_retainedGerm_on_compact_of_smoothedPairing
    hlo hd₀ ε hε hsmall (packet9UV_compactSmoothedPairBound _ isCompact_Icc hPos ε hε hsmall)
  refine ⟨min (Ru : ℝ) Rv, lt_min (NNReal.coe_pos.mpr hRu) hRv, ?_⟩
  intro i g hg m J _ j
  obtain ⟨hgu, hgv⟩ := packet8_coupling_mem_uv_and_receiving_discs_of_cold le_rfl hg
  apply packet9ShellScalarFun_eventually_analyticAt_of_uvCoords_and_vacua (D i) g J j
  · exact (eventual_admissible_period (D i)).mono fun _ hL =>
      hUV (D i) (hWidth i) (hDisc i) hL.1 hL.2 J (packet9InitialDensity (D i) g) g hgu
  · exact fun k => (hVac i k).mono fun _ h => h _ hgv

/-- The GMT17 Proposition 10 input gives a receiving scale cap before the selected member and
one coupling disc on that member for unrestricted Schwartz profiles. -/
theorem packet9TerminalShellAnalyticEventual_on_member_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ S > (0 : ℝ), ∀ {W : CoefficientRgCompactLiquidWeightSet}
      {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R > (0 : ℝ), ∀ i, Packet9TerminalShellAnalyticEventual (packet7C3SelectedChart P i) R := by
  obtain ⟨S, hS, H⟩ := selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨Rv, hRv, hVac⟩ := H P hs
  have hlo : 0 < s.val / (4 * (1 + b * s.val)) :=
    div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  exact packet9TerminalShellAnalyticEventual_on_compact_of_receivingVacua
    (packet7C3SelectedChart P) hlo (pow_pos s.property 2)
    (fun i => (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2)
    (packet7W4_selectedChart_discriminant_ge P) ε hε hsmall hRv (fun i => (hVac i).2)

end TiltedIsing.Impl.RG.Weak51
