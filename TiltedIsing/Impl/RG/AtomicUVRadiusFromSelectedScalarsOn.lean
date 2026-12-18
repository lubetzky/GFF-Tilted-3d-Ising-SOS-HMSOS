-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOn
public import TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOn
public import TiltedIsing.Impl.Brouwer.FixedPointInput
public import TiltedIsing.Impl.HoneycombParity.SignFormula
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall

/-! # Tested UV scalar estimates on the selected stopped reference -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open scoped NNReal SchwartzMap

/-- Restrict the four-source UV germ and the labelled two-source plane
limits to tests. Only the ultraviolet scalar is used. -/
theorem packet8AtomicUVTerminal_of_uvScalarAnalytic_and_planeLimit
    {D : AdaptedInfraredCutoffData} {g r cap : ℝ} (hr : r ≤ cap)
    (hAnalytic : ∀ J₁ J₂, (J₁, J₂) ∈ packet9FourierSupportedPairs cap →
      ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9UVScalarFun D g (packet9FourProfiles J₁ J₂) L) 0)
    (hPlane : ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      Packet9FourierSupportedIn cap J → Packet9PlaneUVLimit D g J) :
    Packet8AtomicUVTerminal D g r := by
  intro J₁ J₂ hTest
  have hs := packet8TestPairs_subset_fourierSupportedPairs r hTest
  have hcap : (J₁, J₂) ∈ packet9FourierSupportedPairs cap :=
    fun i a k hk => hs i a k (hr.trans hk)
  refine ⟨(hAnalytic J₁ J₂ hcap).mono (fun _ h => h.contDiffAt), ?_⟩
  intro a b
  exact hPlane _ (packet9FourierSupportedIn_labelled hcap a b)

/-- A UV scalar disc and a test radius fixed before the selected chart suffice
once the exact stopped inverse coupling is eventually inside the disc. -/
theorem packet8_atomicUVRadiusOn_of_selectedScalarLimits_and_coupling
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {R : ℝ≥0} {cap : ℝ} (hcap : 0 < cap)
    (hCoupling : Packet8AtomicEventuallyOn P fun A J =>
      ‖(J.inverse A.trajectory.quarticLimit : ℂ)‖₊ < R)
    (hScalars : ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      (∀ J₁ J₂, (J₁, J₂) ∈ packet9FourierSupportedPairs cap →
        ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9UVScalarFun D g
          (packet9FourProfiles J₁ J₂) L) 0) ∧
      ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
        Packet9FourierSupportedIn cap J → Packet9PlaneUVLimit D g J) :
    Packet8AtomicRadius (Packet8AtomicUVRadiusOn P) := by
  refine ⟨cap, hcap, fun r _ hr => ?_⟩
  have hCut : ∀ᶠ β₀ : ℝ in atTop, P.hRun.cutoff ≤ β₀ := eventually_ge_atTop _
  filter_upwards [hCoupling, hCut] with β₀ hCouplingAt hCutAt
  intro hbase β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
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
  let T := P188.run P.hRun.selection β hStart ⟨(x, y), hx⟩ w sites
  have hRun' : Aref.trajectory = (hd ▸ T) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).trans hRun
  have hNative (d : ℝ) (e : coefficientRgMovingScale P.hRun.selection.B.val P.hRun.selection.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx w.val d).native = T.native := by
    cases e
    rfl
  have hD : A.trajectory.native = packet7C3SelectedChart P.hRun.selection.P (w, T.parameter) :=
    (congrArg Packet8NativeTrajectoryAt.native (hSame.trans hRun')).trans (hNative _ hd)
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx).inverse A.trajectory.quarticLimit
  obtain ⟨hA, hL⟩ := hScalars (w, T.parameter) g (hCouplingAt hbase β hβ hb x y hx)
  change Packet8AtomicUVTerminal A.trajectory.native g r
  rw [hD]
  exact packet8AtomicUVTerminal_of_uvScalarAnalytic_and_planeLimit hr hA hL

/-- Supply the UV-radius binder of the assembly on its chosen run, given
scalar convergence on a common disc and cold containment of the same inverse. -/
theorem packet8_atomicUVRadiusSupply_of_p217SelectedScalars_and_coupling
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOn
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hCoupling : ∀ F hF (R : ℝ≥0), 0 < R →
      Packet8AtomicEventuallyOn (I F hF) fun A J => ‖(J.inverse A.trajectory.quarticLimit : ℂ)‖₊ < R) →
    (hScalars : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        (∀ J₁ J₂, (J₁, J₂) ∈ packet9FourierSupportedPairs cap →
          ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9UVScalarFun D g
            (packet9FourProfiles J₁ J₂) L) 0) ∧
        ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
          Packet9FourierSupportedIn cap J → Packet9PlaneUVLimit D g J) →
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) := by
  intro hSelected I hCaps hCoupling hScalars F hF
  dsimp only
  intro _ _
  obtain ⟨R, hR, cap, hcap, hAt⟩ := hScalars F hF
  exact packet8_atomicUVRadiusOn_of_selectedScalarLimits_and_coupling
    (I F hF) hcap (hCoupling F hF R hR) hAt

end TiltedIsing.Impl.RG.Weak51
