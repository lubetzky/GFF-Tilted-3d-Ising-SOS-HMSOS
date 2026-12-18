-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCappedPlanarSuccessor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarAnchorProfile
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # Gauged planar inputs for the stopped sourced comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Transfer Packet3
open scoped ENNReal

/-- Encode the actual source-field difference at both comparison weights.
The wide bound pays for the two encodings of the same ordered row on the
physical source sites. -/
theorem runningSource_stoppedPlanarCharts_of_wideMass
    {F : Weak51.Family} {β x y : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hβ hx w d) (S : RGTorusShape)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {κ κWide ρ M : ℝ} (hκ : 0 ≤ κ) (hw : κ ≤ κWide) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ a z, ‖χ a z‖ = 1) :
    let Γ := torusFirstStepModePeriodLattice S
    let sites := fun i : Fin (Fintype.card E) => selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
    let e := (fun e : E => torusFirstStepModeQuotientEquiv S
      (rgPlanarEdgeOrbit S (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let s := infraredScale T.native.shell
    let K j n := sourceRGSourceFieldDifference T.native T.shells T.prescription
      T.compensated T.sourceField j X (n + 2)
    let row (j : ℕ) : SourcedJetRows Γ := fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) (K j) n a z
    (∀ j, planarSourcedJetRowNorm sites (K j) 2 κWide ρ (s j) ≤
      ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M)) →
    ∃ P Pwide : ℕ → SourcedJetChart Γ, ∀ j,
      sourcedJetChartDecode Γ e 2 κ ρ (s j) (P j) = row j ∧
      sourcedJetChartDecode Γ e 2 κWide ρ (s j) (Pwide j) = row j ∧
      ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M := by
  classical
  intro Γ sites e s K row hMass
  have he : (fun i => (sites i : (ℤ × ℤ) ⧸ Γ)) = e := by
    funext i
    let edge := ((Fintype.equivFin E).symm i).val
    change (selectedPatchFourierCoord edge.1 : (ℤ × ℤ) ⧸ Γ) =
      torusFirstStepModeQuotientEquiv S
        (rgPlanarEdgeOrbit S (torusFirstStepSourceEdge edge)).1.val.1
    change _ = torusFirstStepModeQuotientEquiv S (edge.1 : HexCoord ⧸ rgPeriodLattice S.basis)
    rw [torusFirstStepModeQuotientEquiv_mk]
    congr 1
  have hs (j : ℕ) : 0 < s j := div_pos T.native.shell.dStar.property (by positivity)
  have hP j : ∃ p : SourcedJetChart Γ,
      sourcedJetChartDecode Γ e 2 κ ρ (s j) p = row j ∧ ‖p‖ ≤ (7 / 3 : ℝ) ^ j * M := by
    have hSmall := (planarSourcedJetRowNorm_mono_rate sites (K j) 2 ρ (s j) hρ.le (hs j).le hw).trans (hMass j)
    obtain ⟨p, hp, hn⟩ := sourcedJetChart_of_gauged_periodization Γ sites (K j) χ hχ 2 κ ρ (s j)
      hκ hρ (hs j) (hSmall.trans_lt ENNReal.ofReal_lt_top)
    change sourcedJetChartDecode Γ (fun i => (sites i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s j) p = row j at hp
    rw [he] at hp
    exact ⟨p, hp, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hn.trans hSmall)⟩
  have hPW j : ∃ p : SourcedJetChart Γ, sourcedJetChartDecode Γ e 2 κWide ρ (s j) p = row j := by
    obtain ⟨p, hp, _⟩ := sourcedJetChart_of_gauged_periodization Γ sites (K j) χ hχ 2 κWide ρ (s j)
      (hκ.trans hw) hρ (hs j) ((hMass j).trans_lt ENNReal.ofReal_lt_top)
    change sourcedJetChartDecode Γ (fun i => (sites i : (ℤ × ℤ) ⧸ Γ)) 2 κWide ρ (s j) p = row j at hp
    rw [he] at hp
    exact ⟨p, hp⟩
  choose P hP using hP
  choose Pwide hPW using hPW
  exact ⟨P, Pwide, fun j => ⟨(hP j).1, hPW j, (hP j).2⟩⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
