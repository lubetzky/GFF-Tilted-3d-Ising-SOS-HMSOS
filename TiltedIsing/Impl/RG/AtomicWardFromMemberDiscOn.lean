-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicSupplyOn
import TiltedIsing.Impl.RG.AtomicStoppedCouplingDiscOn
import TiltedIsing.Impl.Reference.SelectedReceivingVacua

/-! # Ward supply on the receiving-capped stopped member -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- Transfer the tested Ward result on a uniform coupling disc to the stopped inverse.
The receiving ratios and vacua come from the GMT17 input cap on that same member. -/
theorem packet8_atomicWard_of_quartic_and_memberDiscOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hCap : P.hRun.selection.s.val ≤ (selectedNativeReceivingVacua_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose)
    (hWard : ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart P.hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          Packet8WardMultiplierInputPair D g r) :
    Packet8AtomicRadius (Packet8AtomicWardOn P) := by
  let S := P.hRun.selection
  obtain ⟨R, cap, hR, hc, hAt⟩ := hWard
  obtain ⟨Rv, hRv, hVac⟩ := (selectedNativeReceivingVacua_of_proposition10
    P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2 S.P hCap
  let Ru : ℝ≥0 := ⟨R, hR.le⟩
  have hRu : 0 < Ru := hR
  have hDisc := packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn P hQuartic hRu hRv
  refine ⟨cap, hc, fun r hr hrc => ?_⟩
  filter_upwards [hDisc, eventually_ge_atTop P.hRun.cutoff] with β₀ hDiscAt hCutAt
  intro hbase β hβ hb x y hx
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
    ⟨chart.data.weights Aref.point.val Aref.point.property,
      chart.weights_mem Aref.point.val Aref.point.property⟩
  obtain ⟨hStart, sites, hd, hRun⟩ := P.hRun.run_eq β hβG hb x y hx
  let T := P188.run S β hStart ⟨(x, y), hx⟩ w sites
  have hRun' : Aref.trajectory = (hd ▸ T) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).trans hRun
  have hNative (d : ℝ) (e : coefficientRgMovingScale S.B.val S.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx w.val d).native = T.native := by
    cases e
    rfl
  let i := (w, T.parameter)
  have hD : A.trajectory.native = packet7C3SelectedChart S.P i :=
    (congrArg Packet8NativeTrajectoryAt.native (hSame.trans hRun')).trans (hNative _ hd)
  obtain ⟨hgu, hgv⟩ := hDiscAt hbase β hβ hb x y hx
  have hgR : (g : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact NNReal.coe_lt_coe.mpr hgu
  change Packet8WardMultiplierInputPair A.trajectory.native g r
  rw [hD]
  exact hAt i g r hgR hr hrc
    (fun k => ((hVac i).1 (g : ℂ) hgv k).trans_lt (by norm_num))
    (fun k => ((hVac i).2 k).mono fun _ h => h (g : ℂ) hgv)

/-- Assemble the Ward argument of the receiving-cap corollary with the same
family selector, quartic bound and scale caps. -/
theorem packet8_atomicWardSupply_of_quartic_and_memberDiscOn
    {hPrinted : GMT17Proposition10Input}
    {I : ∀ F : Family, ∀ hF : Admissible F, Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val}
    (hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P))
    (hCap : ∀ F hF, let A := (I F hF).hRun
      A.selection.s.val ≤ (selectedNativeReceivingVacua_of_proposition10
        A.support.val A.support.property hPrinted).choose)
    (hWard : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          Packet8WardMultiplierInputPair D g r) :
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P)) := by
  intro F hF
  dsimp only
  intro hR1 hW4
  exact packet8_atomicWard_of_quartic_and_memberDiscOn (I F hF) hPrinted
    (hQuartic F hF hR1 hW4) (hCap F hF) (hWard F hF)

end TiltedIsing.Impl.RG.Weak51
