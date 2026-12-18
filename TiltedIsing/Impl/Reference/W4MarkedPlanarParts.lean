-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
public import TiltedIsing.Impl.Reference.W4MarkedB1Statements
import Mathlib.Tactic

/-! # The three parts of the marked planar step

This file states, as `Prop`-valued definitions, the three parts of
`Packet7W4MarkedConservedSumsOfB1Small` that do not depend on the zero-mode bilinear and
proves the trim part.

* `Packet7W4MarkedUntrimmedStep` (a): the label-sum invariant of the untrimmed one-source rows of
  the first shell (carry and Wick rows, sector one) against `markedFlow … 1`, on the strict disc.
  Statement only. It takes marked B1 and the analytic data (b) as inputs and takes NOTHING from
  the zero-mode bilinear, which enters only when the label sum at zero momentum is identified with
  the contact term.
* `Packet7W4MarkedAnalyticData` (b): flavour neutrality, first moments and size data of the
  untrimmed one-source rows. Statement only; the first conjunct (flavour neutrality) is proved as
  `selectedMarkedUntrimmedRows_neutral_uniform` in `W4MarkedUntrimmedNeutral`.
* `Packet7W4MarkedTrimDefect` (c): the plane label sum of the actual one-source shell rows
  (`nativePositionShellRowsP`, prescribed one-source contacts zero) is the plane label sum of the
  untrimmed rows minus the momentum independent constants removed by the marked trim. Proved as
  `packet7W4_markedTrimDefect`; its hypotheses are the data (b) (neutrality, first moments,
  summability of the trimmed label terms). -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **(a) The untrimmed one-source integration step** (statement only).  On the strict adapted disc
of radius `2 * infraredScale D.shell 0`, at conserved momenta, the symbol of `markedFlow … 1` is the
plane label sum of the fermion restrictions of the untrimmed one-source carry and Wick rows of the
combined plane seed, rescaled by the outgoing density `b₀` of depth zero: the marked analogue of
`planeLeafSymbolInv_untrimmedIntegration_of_sizeData`.  Its inputs are marked B1
(`Packet7W4MarkedB1`) and the analytic data of the first shell (`Packet7W4MarkedAnalyticData` and
the shell-control and history data of the ordinary integration step); it uses nothing from the
zero-mode bilinear `Packet7W4MarkedZeroModeBilinear`. -/
def Packet7W4MarkedUntrimmedStep (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let D := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase D 1
  let b₀ := packet7C3ComplexOutgoingDensity D g 0 1
  let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
  PlaneLeafSymbolInv D (nativePositionMarkedUntrimmedDegree B.2)
    (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
    (markedPush (nativePositionMarkedUntrimmedDegree B.2)
      (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ)) 0
    (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
    (markedFlow D (selectedOrdinaryUVEndpoint P i) (markedUVRaw D) g 1 1)

/-- **(b) The sector-one analytic data** (statement only): the untrimmed one-source rows of the
combined plane seed are flavour neutral or zero, have finite first moments of the displacement of
each fermion slot from the marked slot, and the fermion restrictions of their Taylor trims have
the plane size data at the momentum radius `2 * infraredScale D.shell 0`. -/
def Packet7W4MarkedAnalyticData (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let D := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase D 1
  let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
  let rows := nativePositionMarkedUntrimmedRows B.2 D g 0 U
  (∀ ℓ, PlaneFlavourNeutral D (nativePositionMarkedUntrimmedColors B.2 ℓ) ∨ rows ℓ = 0) ∧
  (∀ ℓ (l : Fin (nativePositionMarkedUntrimmedDegree B.2 ℓ)),
    Integrable (fun x : (Fin (nativePositionMarkedUntrimmedDegree B.2 ℓ) ⊕ Fin 1) → ℝ × ℝ =>
      ‖x (.inl l) - x (Sum.inr 0)‖) (rows ℓ).variation) ∧
  PlaneLabelSizeData D
    (fun x : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree B.2)
      (nativePositionMarkedUntrimmedDirections B.2) (nativePositionMarkedUntrimmedTrim B.2) =>
        nativePositionMarkedUntrimmedDegree B.2 x.1)
    (markedTrimDirs (nativePositionMarkedUntrimmedDegree B.2)
      (nativePositionMarkedUntrimmedDirections B.2) (nativePositionMarkedUntrimmedTrim B.2))
    (markedTrimRows (nativePositionMarkedUntrimmedDegree B.2)
      (nativePositionMarkedUntrimmedDirections B.2) rows (nativePositionMarkedUntrimmedTrim B.2))
    (2 * infraredScale D.shell 0)

/-- **(c) The degree-two trim defect of the one-source first shell.**  At conserved momenta, if the
untrimmed one-source rows are flavour neutral or zero, have finite first moments, and the label
terms of their Taylor trims are summable, then the plane label terms of the fermion restrictions of
the actual one-source shell rows (`nativePositionShellRowsP`, prescribed one-source contacts zero)
sum to the plane label sum `S` of the untrimmed rows minus the momentum independent constants
`markedTrimLoc` removed by the marked trim (the zero-jet constants of the degree-two marked
bilinears). -/
def Packet7W4MarkedTrimDefect (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let D := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase D 1
  let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
  let rows := nativePositionMarkedUntrimmedRows B.2 D g 0 U
  let pc := Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
    (nativePositionPrescribedContacts D g 1 1 0) (fun _ _ => 0)
  let Y := nativePositionShellRowsP B.2 nativePositionLocalWordLabels D g 0 U pc
  ∀ (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ),
    (∑ k, infraredPhysicalMomenta D.shell.p α p k = 0) →
    (∀ ℓ, PlaneFlavourNeutral D (nativePositionMarkedUntrimmedColors B.2 ℓ) ∨ rows ℓ = 0) →
    (∀ ℓ (l : Fin (nativePositionMarkedUntrimmedDegree B.2 ℓ)),
      Integrable (fun x : (Fin (nativePositionMarkedUntrimmedDegree B.2 ℓ) ⊕ Fin 1) → ℝ × ℝ =>
        ‖x (.inl l) - x (Sum.inr 0)‖) (rows ℓ).variation) →
    Summable (fun x : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree B.2)
      (nativePositionMarkedUntrimmedDirections B.2) (nativePositionMarkedUntrimmedTrim B.2) =>
      planeLabelTerm D
        (fun x : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree B.2)
          (nativePositionMarkedUntrimmedDirections B.2)
          (nativePositionMarkedUntrimmedTrim B.2) => nativePositionMarkedUntrimmedDegree B.2 x.1)
        (fun x => nativePositionMarkedUntrimmedColors B.2 x.1)
        (markedTrimDirs (nativePositionMarkedUntrimmedDegree B.2)
          (nativePositionMarkedUntrimmedDirections B.2) (nativePositionMarkedUntrimmedTrim B.2))
        (markedTrimRows (nativePositionMarkedUntrimmedDegree B.2)
          (nativePositionMarkedUntrimmedDirections B.2) rows
          (nativePositionMarkedUntrimmedTrim B.2)) N x α p) →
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
          (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
          rows (nativePositionMarkedUntrimmedTrim B.2) N ℓ α)

/-- **(c) is proved** (the hypotheses of `Packet7W4MarkedTrimDefect` are the data (b)). -/
theorem packet7W4_markedTrimDefect (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) :
    Packet7W4MarkedTrimDefect P i g := by
  intro N α p hcons hneut hmom hsum S hS
  exact packet7W4_markedShellRows_hasSum_of_untrimmed _ nativePositionLocalWordLabels _ g 0 _ _
    (fun _ => rfl) N α p hcons hneut hmom hS hsum

end TiltedIsing.Impl.Reference.Packet7R1
