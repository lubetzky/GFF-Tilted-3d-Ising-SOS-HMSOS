-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedAnalyticDataProof
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import Mathlib.Tactic

/-! # The trim defect of the one-source first shell, unconditionally

Composition of `packet7W4_markedTrimDefect` with `packet7W4MarkedAnalyticData_small`: for every
member there is a coupling radius, before the chart, below which the plane label terms of the
actual one-source shell rows sum, at every conserved momentum tuple in the adapted disc of radius
`2 * infraredScale D.shell 0`, to the plane label sum `S` of the untrimmed rows minus the marked
trim constants. The neutrality, moment and summability hypotheses of
`Packet7W4MarkedTrimDefect` are discharged by the analytic data. -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **(c) unconditionally.**  There is a coupling radius, before the chart, such that for every
chart and every coupling of smaller modulus, at conserved momenta in the adapted disc of radius
`2 * infraredScale D.shell 0`, the plane label terms of the fermion restrictions of the actual
one-source shell rows (`nativePositionShellRowsP`, prescribed one-source contacts zero) sum to the
plane label sum `S` of the untrimmed one-source rows, whenever it exists, minus the momentum
independent constants `markedTrimLoc` removed by the marked trim. -/
theorem packet7W4_markedTrimDefect_small (P : VacuumPacketOneMember W support s b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
      let D := packet7C3SelectedChart P i
      let B := Packet7W1SelectedCombinedBase D 1
      let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
      let rows := nativePositionMarkedUntrimmedRows B.2 D g 0 U
      let pc := Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
        (nativePositionPrescribedContacts D g 1 1 0) (fun _ _ => 0)
      let Y := nativePositionShellRowsP B.2 nativePositionLocalWordLabels D g 0 U pc
      ∀ (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ),
        (∑ k, infraredPhysicalMomenta D.shell.p α p k = 0) →
        (∀ k, momentumNorm (D.A (p k)) ≤ 2 * infraredScale D.shell 0) →
        ∀ S : ℂ,
          HasSum (fun ℓ => planeLabelTerm D (nativePositionMarkedUntrimmedDegree B.2)
            (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
            (markedPush (nativePositionMarkedUntrimmedDegree B.2) rows) N ℓ α p) S →
          HasSum (fun l : NativePositionShellLabel B.2 (C := NativePositionLocalLabel) 1 =>
            planeLabelTerm D
              ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).degree 1)
              ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).colors 1)
              ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).directions 1)
              (fun l => (Y 1 l).map (fermionRestrict
                ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).degree 1 l) 1))
              N l α p)
            (S - ∑' ℓ, markedTrimLoc D (nativePositionMarkedUntrimmedDegree B.2)
              (nativePositionMarkedUntrimmedColors B.2)
              (nativePositionMarkedUntrimmedDirections B.2)
              rows (nativePositionMarkedUntrimmedTrim B.2) N ℓ α) := by
  obtain ⟨r, hr, H⟩ := packet7W4MarkedAnalyticData_small P
  refine ⟨r, hr, fun i g hg => ?_⟩
  obtain ⟨hneut, hmom, hsize⟩ := H i g hg
  intro D B U rows pc Y N α p hcons hdisc S hS
  refine packet7W4_markedTrimDefect P i g N α p hcons hneut hmom ?_ S hS
  have hR : 0 ≤ 2 * infraredScale D.shell 0 := by
    have : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
    positivity
  refine Summable.of_norm_bounded ((hsize.2 N).mul_left (N.factorial : ℝ)) fun x => ?_
  have := hsize.1 x
  exact norm_planeLabelTerm_le D _ _ _ _ N x α p hR hdisc

end TiltedIsing.Impl.Reference.Packet7R1
