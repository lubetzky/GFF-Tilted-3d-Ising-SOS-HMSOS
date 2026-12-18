-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedNativeRows
public import TiltedIsing.Impl.RG.RouteBProjectedEndpointGuards
import TiltedIsing.Impl.RG.RouteBProjectedOrdinaryEndpoint
import TiltedIsing.Impl.RG.RouteBPhysicalHistoryPricesOn
public import TiltedIsing.Impl.RG.RouteBStoppedShellLaws
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation
import TiltedIsing.Impl.RG.BulkFirstStepRates
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # Projected native admissibility from the selected corrected germ -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

/-- The corrected density envelope pays both endpoint masses on the same
stopped trace with the first-shell degree guard. The absolute ordinary
endpoint uses a cold cutoff, and the positive sources use the common source scale. -/
theorem packet8RouteBProjected_nativeRowsOn_of_densityEnvelope_and_scaleGuard
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (C : JetFlowConstants) {B M K G Cp : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hK : 0 < K) (hG : 0 < G) (hCp : 0 < Cp)
    (hGram : 50 * Real.sqrt G ≤ C.ρ)
    (hCaps : P188.Along P.hRun.selection fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K G Cp)
    (hEnvelope : P.hRun.selection.CorrectedDensityEnvelope C)
    (hShell : Packet9SelectedNativeSourceShellByEdgeSetOn P)
    {κ b ρ Cend Cz Cs c₁ cΓ δ : ℝ}
    (hκ : 0 ≤ κ) (hκC : κ ≤ C.κ / 96) (hb₀ : 0 < b) (hbScale : b * Real.sqrt (P.hRun.selection.s.val / 2) ≤ 1)
    (hρ : 0 < ρ) (hEnd : 0 < Cend) (hCz : 0 < Cz) (hCs : 0 < Cs) (hδ : 0 < δ)
    (h₁ : 2 * C.c₁ ≤ c₁) (hΓ : 2 * C.cΓ ≤ cΓ) (L : ℝ) :
    Packet8AtomicEventuallyOn P fun A J =>
      Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) L →
        ∃ cap > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ cap →
          Packet8RouteBProjectedNativeRowsAt A.trajectory ell c₁ cΓ ρ Cend Cz Cs κ b δ := by
  let S := P.hRun.selection
  obtain ⟨a, K₀, r, hr, hEndAt⟩ :=
    packet8RouteBProjected_endpointGuards_of_densityEnvelope_and_scaleGuard hEnvelope hκC hbScale
  let A := 4 * ((S.s.val / 2) ^ 2)⁻¹ * K₀.val
  have hA : 0 < A := by dsimp only [A]; positivity [S.s.property, K₀.property]
  have hCold := (firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property).eventually_le_const
    (div_pos hδ hA)
  have hRows : P188.Along S fun d T =>
      let s := infraredScale T.native.shell 0
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K G Cp ∧
      (12 * κ * Real.sqrt s ≤ a.val ∧ b * Real.sqrt s ≤ 1 ∧
        P188.Corrected T a ⟨1, one_pos⟩ K₀ r) ∧
      wickJoinedNormAt (packet8NativeRunYPhysical T).ordinary κ b s ≤ ENNReal.ofReal δ := by
    filter_upwards [hEndAt, hCaps, hCold] with β hE hF hPrice
    intro hβ ξ i sites
    let T := P188.run S β hβ ξ i sites
    obtain ⟨hT, hCapsAt⟩ := hF hβ ξ i sites
    obtain ⟨ha, hb, hCorr⟩ := hE hβ ξ i sites
    refine ⟨hT, hCapsAt, ⟨ha, hb, hCorr⟩, ?_⟩
    have hOrd := packet8RouteBPhysical_ordinaryEndpoint_le_of_corrected T hCorr
      hκ hb₀.le (hCapsAt.2.1 0) ha hb
    refine hOrd.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [T.nativeScale_zero_eq]
    change A * coefficientRgMovingScale S.B.val S.q.val β ≤ δ
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hPrice
  obtain ⟨βrows, hRowsAt⟩ := along_stopped P.hRun hRows
  have hHistory := packet8RouteBPhysical_historyPricesOn_of_causalCaps P
    ⟨C, B, M, K, G, Cp, hB, hM, hK, hG, hCp, hGram, hCaps⟩ hδ hCz
  have hκC' : κ ≤ C.κ := hκC.trans (by linarith only [C.κ_pos])
  filter_upwards [eventually_ge_atTop βrows, hHistory,
    packet8_routeB_shellLaws_on_stoppedTrace hShell] with β₀ hβ₀ hH hPoint
  intro hbase β hβ hb x y hx Dens
  obtain ⟨hT, hCapsAt, ⟨ha, hd, hCorr⟩, hOrd⟩ := hRowsAt β₀ hβ₀ β hβ hb x y hx
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
    F hF P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).trajectory
  exact packet8RouteBProjected_nativeRows_of_causalCaps_and_ordinaryPrice
    T hT (hPoint hbase β hβ hb x y hx).1 Dens (le_max_left ..) (le_max_right ..)
    hCorr hr (fun t e n α z => packet8NativeCorrectedSource_translate_intrinsic T e n α z t)
    C hCapsAt hκ hκC' hb₀ hρ hEnd hCs h₁ hΓ ha hd hOrd (hH hbase β hβ hb x y hx)

/-- The corrected density envelope pays both endpoint masses on the same
stopped trace. At compatible prices the absolute ordinary endpoint needs
only a cold cutoff, and the positive sources use the common source scale. -/
theorem packet8RouteBProjected_nativeRowsOn_of_densityEnvelope_and_causalCaps
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (C : JetFlowConstants) {B M K G Cp : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hK : 0 < K) (hG : 0 < G) (hCp : 0 < Cp)
    (hGram : 50 * Real.sqrt G ≤ C.ρ)
    (hCaps : P188.Along P.hRun.selection fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K G Cp)
    (hEnvelope : P.hRun.selection.CorrectedDensityEnvelope C)
    (hShell : Packet9SelectedNativeSourceShellByEdgeSetOn P)
    {κ b ρ Cend Cz Cs c₁ cΓ δ : ℝ}
    (hκ : 0 ≤ κ) (hκC : κ ≤ C.κ / 96) (hb₀ : 0 < b) (hbC : b ≤ C.ρ)
    (hρ : 0 < ρ) (hEnd : 0 < Cend) (hCz : 0 < Cz) (hCs : 0 < Cs) (hδ : 0 < δ)
    (h₁ : 2 * C.c₁ ≤ c₁) (hΓ : 2 * C.cΓ ≤ cΓ) (L : ℝ) :
    Packet8AtomicEventuallyOn P fun A J =>
      Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) L →
        ∃ cap > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ cap →
          Packet8RouteBProjectedNativeRowsAt A.trajectory ell c₁ cΓ ρ Cend Cz Cs κ b δ := by
  have hbScale := (mul_le_mul_of_nonneg_right hbC
    (Real.sqrt_nonneg (P.hRun.selection.s.val / 2))).trans hEnvelope.1
  exact packet8RouteBProjected_nativeRowsOn_of_densityEnvelope_and_scaleGuard P C hB hM hK hG hCp
    hGram hCaps hEnvelope hShell hκ hκC hb₀ hbScale hρ hEnd hCz hCs hδ h₁ hΓ L

end TiltedIsing.Impl.RG.Weak51
