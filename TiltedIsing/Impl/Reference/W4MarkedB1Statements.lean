-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedZeroMomentumRows
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import Mathlib.Tactic

/-! # Exact statements of the marked first-shell conserved sums (statements only)

This file states, as `Prop`-valued definitions and without proofs, the marked analogues of the
depth-zero label-sum invariant `packet7W4_B1_small` and of `packet7W4_firstShellConservedSums_small`
for `markedFlow … 1` with the marked slot pinned, the zero-mode bilinear of `markedFlow … 1`, and the implication that gives the conserved sums from them. The fact (i), the
vanishing of the sector-one plane rows of degree two at zero quasi-momentum, is proved in
`W4MarkedZeroMomentumRows`. Nothing here is asserted as a theorem. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Marked B1** (the marked analogue of the conclusion of `packet7W4_B1_small`): the plane label
sum of the sector-one seed words of the combined plane seed, scaled by the initial outgoing
density `b₀` (the unnormalized marked UV words) and pushed to the fermion slots, represents the
symbol of the marked seed kernel `markedFlow … 0 = markedUVRaw G g 1` on the strict adapted disc
of radius `2 * infraredScale G.shell 0` at conserved momenta. -/
def Packet7W4MarkedB1 (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let G := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase G 1
  let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
  let U := packet7W1SelectedCombinedPlaneSeed G g 1 (packet7W4OrdinaryZeroWords P i g)
  PlaneLeafSymbolInv G (B.2.degree 1) (B.2.colors 1) (B.2.directions 1)
    (fun l => (b₀ • U 1 l).map (fermionRestrict (B.2.degree 1 l) 1)) 0
    (fun n => (packet7C3SeedPhysicalFactor G n : ℂ))
    (markedFlow G (selectedOrdinaryUVEndpoint P i) (markedUVRaw G) g 1 0)

/-- **Marked B1 for small members** (the marked analogue of `packet7W4_B1_small`), at couplings of
modulus at most a radius `R` chosen before the chart. -/
def Packet7W4MarkedB1Small (support : ℝ) : Prop :=
  ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
    (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ R : ℝ, 0 < R ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ R →
      Packet7W4MarkedB1 P i g

/-- **The marked first-shell conserved sums at the selected data**: `FirstShellMarkedConservedSums`
for the rows `b₀ • Y` of the first plane successor of the combined seed (prescribed marked
contact zero, as in `Packet7W4SectorOneSignedSums`), the kernel `markedFlow … 1` (marked slot
pinned), the outgoing density `b₁` of depth one and the unit contact. -/
def Packet7W4MarkedConservedSums (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let G := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase G 1
  let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
  let Y := nativePositionShellRowsP B.2 nativePositionLocalWordLabels G g 0
    (packet7W1SelectedCombinedPlaneSeed G g 1 (packet7W4OrdinaryZeroWords P i g))
    (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
      (nativePositionPrescribedContacts G g 1 1 0) (fun _ _ => 0))
  FirstShellMarkedConservedSums B G (fun m k => b₀ • Y m k)
    (markedFlow G (selectedOrdinaryUVEndpoint P i) (markedUVRaw G) g 1 1)
    (packet7C3ComplexOutgoingDensity G g 1 1) (fun L => nativeSourceUnit G g 1 L 1)

/-- **The marked first-shell conserved sums on small members** (the marked analogue of
`packet7W4_firstShellConservedSums_small`), with the same guards: a quartic guard `ε` and a
coupling radius `r`, both chosen before the chart. -/
def Packet7W4MarkedConservedSumsSmall (support : ℝ) : Prop :=
  ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
    (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
        ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
        Packet7W4MarkedConservedSums P i g

/-- **The zero-mode bilinear of `markedFlow … 1`.** The symbol of the marked
kernel at the diagonal pair `{φ⁻, φ⁺}` of chirality `w`, at zero quasi-momentum, is `b₁` times the
divisor of depth one for the marked chirality `w = 1`, and zero for the other chirality. This is
NOT a literal instance of `Packet7W4MarkedConservedSums`: at the retained diagonal pair of the mode
`(0,0)` each leg carries the nonzero antiperiodic quasi-momentum `q_L = chart (π / L, π / L)` (the
signed total momentum is zero), so the conserved sums are an identity at `q_L` for every large `L`.
Fact (ii) is its limit as `q_L → 0`: every degree-two derivative-bearing label term is bounded by a
multiple of `|q_L|` (`norm_planeLabelTerm_le`, whose case `R = 0` is
`planeLabelTerm_eq_zero_of_zero_momentum`), so (ii) is necessary for the conserved sums once the
label masses are summable, and, given marked B1 and the untrimmed integration step, it is the only
scalar identity left after the degree-two trim defect (a momentum independent constant) is
removed. The coordinate of `nativeSourceUnit G g 1` at the diagonal pair of chirality `w` is
`-(L²)⁻¹ nativeDivisor G g 1` for `w = 1` and zero otherwise. -/
def Packet7W4MarkedZeroModeBilinear (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let G := packet7C3SelectedChart P i
  ∀ w : ℤˣ,
    (markedFlow G (selectedOrdinaryUVEndpoint P i) (markedUVRaw G) g 1 1).symbol 1
      (fun k : Fin 2 => packet7C3SeedJetLabel G w (decide (k = 1))) (fun _ => 0) =
      if w = 1 then packet7C3ComplexOutgoingDensity G g 1 1 * nativeDivisor G g 1 else 0

/-- The zero-mode bilinear on small members, with the guards of `Packet7W4MarkedConservedSumsSmall`.
For the chirality `-1` entry (the opposite chirality diagonal pair, whose contact term is zero)
the vanishing is expected from the quarter-turn selection rule of the manuscript (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]:
`the flavor charges and quarter rotation separate the two diagonal densities`); it is not proved
here. -/
def Packet7W4MarkedZeroModeBilinearSmall (support : ℝ) : Prop :=
  ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
    (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
        ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
        Packet7W4MarkedZeroModeBilinear P i g

/-- **The marked planar step** (statement only, the marked analogue of
`packet7W4_firstShellConservedSums_of_depthZeroInvariant` combined with the small-member analytic
data): marked B1 on small members and the zero-mode bilinear give the marked first-shell conserved
sums on small members.  The ordinary B1 (`packet7W4_B1_small`) and the ordinary analytic data are
available; the content of this implication is (a) the sector-one analogue of the untrimmed
integration step (label-sum invariant of the untrimmed sector-one first-successor rows against
`markedFlow … 1`, with one marked vertex in the routed Wick integral), (b) the sector-one analytic
data (size data, history densities, finite masses), and (c) the degree-two trim defect (the
untrimmed and trimmed rows differ by a constant independent of the momentum). -/
def Packet7W4MarkedConservedSumsOfB1Small (support : ℝ) : Prop :=
  Packet7W4MarkedB1Small support → Packet7W4MarkedZeroModeBilinearSmall support →
    Packet7W4MarkedConservedSumsSmall support

end TiltedIsing.Impl.Reference.Packet7R1
