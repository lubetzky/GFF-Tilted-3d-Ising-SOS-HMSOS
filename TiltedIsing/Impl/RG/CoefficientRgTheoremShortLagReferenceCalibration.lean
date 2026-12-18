-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagEndToEndWiring
import TiltedIsing.Impl.RG.RouteBCalibrationCanonicalBoth
import TiltedIsing.Impl.RG.RouteBCalibrationShortLagOrderTransfer
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueAssembly
import TiltedIsing.Impl.RG.RouteBReferenceSelectedContactsWiring
import all TiltedIsing.Impl.RG.ReferenceLatticeWardDimerReadout
import all TiltedIsing.Impl.RG.AtomicCovarianceOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter MeasureTheory Set Packet3 FiniteWindow.TwoRun PlaneContract
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer
open scoped ENNReal

private theorem comparison_of_annularRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {d dGlue : ℝ}
    {Z ZGlue : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ}
    {hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P d Z}
    {hPhysicalGlue : RouteBPhysicalLogOrdersOn P dGlue ZGlue}
    (hCompare : RouteBCalibrationOrderComparisonOnMember P dGlue ZGlue hPhysicalGlue)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
    (hg : |g| < d) (hgGlue : |g| < dGlue)
    (hRead : Packet9RouteBCalibrationAnnularReferenceAt P hPhysical i g hg)
    (V : RouteBReferenceOrders) (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant)^r •
        V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (c : Fin 3 → Fin 2 → ℂ) (hPinned : V.PinnedViaUV (packet7C3SelectedChart P i)) :
    ∀ (m : ℕ) (hm : 3 ≤ m+1) (j : ℕ) (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
      RouteBCalibrationOrderComparisonAt (packet7C3SelectedChart P i) g j
        (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
        (hRead V hfin c hPinned m hm).choose c a k 1 := by
  intro m hm j a k
  let read := hRead V hfin c hPinned m hm
  obtain ⟨κ, _, ρ, _, C, _, Uord, hTrace⟩ := read.choose_spec.1.2
  exact routeB_calibrationOrderComparison_of_predecessorWitness P hCompare i g hg hgGlue
    V hfin c hPinned m κ ρ C read.choose Uord read.choose_spec.1.1
    (fun j => (hTrace j).2) j a k

/-- The calibrated low-shell bound and recurrence on the traced member
with the compact annular read and its kept physical-order comparison. -/
theorem shortLagProbe_referenceCalibration_of_approvedInputs
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (Cd : ℝ) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let P := (packet8_shortLagSelected_of_approvedInputs hF hL
      honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall).choose
    ShortLagProbeReferenceCalibrationOn P Cd := by
  classical
  intro ε hε hsmall P
  let S := P.hRun.selection
  let Index := P.weights.weights × DressedSourceParameter S.s.val S.b
  by_cases hIndex : Nonempty Index
  · let D₀ := packet7C3SelectedChart S.P (Classical.choice hIndex)
    have hIncoming := packet9RouteB_selectedLocalizedIncoming_of_approvedInputs
      P.hRun.support.val P.hRun.support.property hPrinted
    obtain ⟨_, _, _, _, hQuartic, _, _, _, _, _, _, _, _, _, hResponse, _⟩ :=
      (packet8_shortLagSelected_of_approvedInputs hF hL honeycombTorusParitySignInput_holds
        hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall).choose_spec
    obtain ⟨d, hd, Z, hPhysical, hCal⟩ :=
      packet9RouteB_periodAndRecurrence_of_shortLag hBulk hL hksw hPrinted F hF D₀ Cd hIncoming
    obtain ⟨dGlue, hdGlue, ZGlue, _, hPhysicalGlue, hCompare⟩ :=
      routeB_calibrationOrderComparison_onShortLag_of_approvedInputs hBulk hL hksw hPrinted F hF D₀
    have hCold := routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic (lt_min hd hdGlue)
    as_aux_lemma =>
      unfold ShortLagProbeReferenceCalibrationOn Packet8AtomicEventuallyOn
      filter_upwards [hCal, hCold, hResponse] with β₀ hCalAt hColdAt hResponseAt
      intro hbase β hβ hb x y hx
      dsimp only
      intro hdens
      obtain ⟨B₀, hUV, hShell⟩ := hResponseAt hbase β hβ hb x y hx
      obtain ⟨i, _, hg, hRead, V, hfin, hPinned, hRows⟩ := hCalAt hbase β hβ hb x y hx hdens
      have hgGlue := (hColdAt hbase β hβ hb x y hx).trans_le (min_le_right d dGlue)
      have hOrders := comparison_of_annularRead S.P hCompare i _ hg
        (by simpa only [Real.norm_eq_abs] using hgGlue) hRead V hfin (Classical.choice hdens).c hPinned
      have hCalibrated := hRows hOrders B₀ hUV hShell
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
        P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
      let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
      let D := A.trajectory.native
      let R := packet7C3ReferenceDensityHistory D J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
      let G := R.wardParameters A.trajectory.quarticLimit
      let w := referenceLatticeDimerFixedWardWidth D
      let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {1}
      have hG : ReferenceLatticeWardHasGaussianWidth G w :=
        referenceLatticeDimerFixedWardParameters_hasWidth D
      have hvol : ∀ M ∈ K, referenceLatticeVolume M = 1 := by
        intro M hM
        rw [Set.mem_singleton_iff.mp hM]
        simp [referenceLatticeVolume]
      exact ⟨B₀, hUV, hShell, G, w, w, D.shell.referenceLatticeProfile, K, 1, 1, hG,
        referenceLatticeDimerFixedWardWidth_pos D, le_rfl, isCompact_singleton, hvol,
        Set.mem_singleton _, le_rfl, by simp, fun _ _ => hCalibrated⟩
  · have hChart := routeBSelected_outer_mem_compact_on_stoppedTrace P
    unfold ShortLagProbeReferenceCalibrationOn Packet8AtomicEventuallyOn
    filter_upwards [hChart] with β₀ hAt
    intro hbase β hβ hb x y hx
    obtain ⟨i, _⟩ := hAt hbase β hβ hb x y hx
    exact (hIndex ⟨i⟩).elim

/-- The canonical ShortLag probe with the selected contacts and reference
calibration supplied by the inputs. -/
theorem coefficientRgTheorem_of_shortLag_endToEnd_of_calibratedReference
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    (fun {H3 Calibration : Prop} (_ : H3 → Calibration → CoefficientRgTheorem) =>
      H3 → CoefficientRgTheorem)
      (coefficientRgTheorem_of_shortLag_endToEnd_of_selectedContacts hksw hPrinted) := by
  intro hRouteBH3
  refine coefficientRgTheorem_of_shortLag_endToEnd_of_selectedContacts hksw hPrinted hRouteBH3 ?_
  intro F hF _
  exact shortLagProbe_referenceCalibration_of_approvedInputs
    weightedBulkLocalStatisticsInput_holds freeLiquidLawExistenceInput_holds hksw hPrinted F hF _

end TiltedIsing.Impl.RG.Weak51
