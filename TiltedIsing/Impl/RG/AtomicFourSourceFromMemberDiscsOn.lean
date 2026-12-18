-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicStoppedCouplingDiscOn
public import TiltedIsing.Impl.RG.SchwartzRetainedGermCompact
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV

/-! # Atomic four-source regularity on the fixed stopped reference -/

public section

open Filter Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The quartic bound places the atomic coupling in the two discs chosen on
the selected member. The Schwartz germ then supplies the tested shell
derivatives in the exact atomic binder. -/
theorem packet8_atomicShell_of_quartic_and_memberDiscsOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P)
    (hVac :
      ∃ Rv > (0 : ℝ), ∀ i j, ∀ᶠ L : ℝ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) Rv,
        nativeReceivingVacuum (packet7C3SelectedChart P.hRun.selection.P i) z L j ≠ 0)
    (hSmooth : Packet9UVCompactSmoothedPairBound
      (Icc (P.hRun.selection.s.val / (4 * (1 + P.hRun.selection.b * P.hRun.selection.s.val))) (1/2))
      (fun _ h => (div_pos P.hRun.selection.s.property
        (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg P.hRun.selection.P.hb.le P.hRun.selection.s.property.le)))).trans_le h.1)) :
    Packet8AtomicRadius (Packet8AtomicShellOn P) := by
  let S := P.hRun.selection
  let lo := S.s.val / (4 * (1 + S.b * S.s.val))
  have hlo : 0 < lo :=
    div_pos S.s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg S.P.hb.le S.s.property.le)))
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨Ru, hRu, hUV⟩ := packet9UV_schwartz_retainedGerm_on_compact_of_smoothedPairing
    (hi := 1/2) hlo (pow_pos S.s.property 2) ε hε hsmall hSmooth
  obtain ⟨Rv, hRv, hV⟩ := hVac
  have hDisc := packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn P hQuartic hRu hRv
  refine ⟨1, zero_lt_one, fun r _ _ => ?_⟩
  have hCut : ∀ᶠ β₀ : ℝ in atTop, P.hRun.cutoff ≤ β₀ := eventually_ge_atTop _
  filter_upwards [hDisc, hCut] with β₀ hDiscAt hCutAt
  intro hbase β hβ hb x y hx j J₁ J₂ _
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx).inverse A.trajectory.quarticLimit
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCutAt).trans hβ
  let Aref := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q
    P.hRun.cutoff hβG hb hx
  have hSame : A.trajectory = Aref.trajectory :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).symm
  let chart := Q.pressureChart β Aref.stopped hb x y hx
  let w : Q.weights.weights :=
    ⟨chart.data.weights Aref.point.val Aref.point.property, chart.weights_mem Aref.point.val Aref.point.property⟩
  obtain ⟨hStart, sites, hd, hRun⟩ := P.hRun.run_eq β hβG hb x y hx
  let T := P188.run S β hStart ⟨(x, y), hx⟩ w sites
  have hRun' : Aref.trajectory = (hd ▸ T) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).trans hRun
  have hNative (d : ℝ) (e : coefficientRgMovingScale S.B.val S.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx w.val d).native = T.native := by
    cases e
    rfl
  let D := A.trajectory.native
  let i := (w, T.parameter)
  have hD : D = packet7C3SelectedChart S.P i :=
    (congrArg Packet8NativeTrajectoryAt.native (hSame.trans hRun')).trans (hNative _ hd)
  have hWidth : packet7InitialRadius D / 2 ∈ Icc lo (1/2) := by
    rw [hD]
    exact (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2
  have hΔ : S.s.val ^ 2 ≤ (packet7C3Parameters D).discriminant := by
    rw [hD]
    exact packet7W4_selectedChart_discriminant_ge S.P i
  obtain ⟨hgu, hgv⟩ := hDiscAt hbase β hβ hb x y hx
  have hV' k : ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0 := by
    rw [hD]
    exact (hV i k).mono fun _ h => h (g : ℂ) hgv
  have hShell := packet9ShellScalarFun_eventually_analyticAt_of_uvCoords_and_vacua
    D g (packet8FourProfiles J₁ J₂) j
    ((eventual_admissible_period D).mono fun _ hL =>
      hUV D hWidth hΔ hL.1 hL.2 _ (packet9InitialDensity D g) (g : ℂ) hgu) hV'
  exact hShell.mono fun _ h => h.contDiffAt

end TiltedIsing.Impl.RG.Weak51
