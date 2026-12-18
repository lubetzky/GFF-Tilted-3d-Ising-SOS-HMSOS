-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
public import TiltedIsing.Impl.Reference.W4SectorZeroRows
public import TiltedIsing.Impl.Reference.PositionMaskedReads
public import TiltedIsing.Impl.Reference.W4SectorOneRowsProducer
import Mathlib.Tactic

/-! # Sector-one rows from the marked coordinate identity

`Packet7W4SectorOneCoordinateRead` is the coordinate form of the sector-one depth-one read at the plane seed of the ordinary
zero words: at every basis coordinate invariant under the receiving projection, the sector-one rows
of the centered plane track, scaled by the initial outgoing density, sum to the corresponding
coordinate of `targetS`. `packet7W4_sectorOneRows_of_coordinateRead` lifts it to all receiving
reads with `hasSum_maskedRead_of_maskedCoordinates` and the word identities
`Packet7W4DepthZeroWords`, so `Packet7W4SectorOneRows` reduces to this statement. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Marked coordinate read** at the plane seed of the ordinary zero words (first-shell identity
of the marked sector): every receiving-invariant basis coordinate of the sector-one rows of the
centered plane track, scaled by the initial outgoing density, sums to the coordinate of the
sector-one target `targetS` at depth one. -/
def Packet7W4SectorOneCoordinateRead (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let G := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase G 1
  let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
  let Y := nativePositionShellRowsP B.2 nativePositionLocalWordLabels G g 0
    (packet7W1SelectedCombinedPlaneSeed G g 1 (packet7W4OrdinaryZeroWords P i g))
    (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
      (nativePositionPrescribedContacts G g 1 1 0) (fun _ _ => 0))
  let c := packet7InitialRadius G
  ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < c / 2 * L) (u : Finset (Fin (4 * irDim c L))),
    (∀ X, (basis (irDim c L)).coord u (nativeReceivingLowModeProjection c L 1 X) =
      (basis (irDim c L)).coord u X) →
    HasSum (fun l => (basis (irDim c L)).coord u
      (nativePositionTorusTrackRow B G 1 L hT 1 (fun m k => b₀ • Y m k) l))
      ((basis (irDim c L)).coord u
        (targetS G (selectedOrdinaryUVEndpoint P i) (markedUVRaw G) g 1 0 L 1))

private theorem torusTrackRow_congr {B : Σ I : Fin 2 → Type, NativePositionWordLabels I}
    {G : AdaptedInfraredCutoffData} {j : ℕ} {L : ℝ} {hT : 0 < packet7InitialRadius G / 2 * L}
    {m : Fin 2} {U U' : NativePositionWords (nativePositionTrackLabels B j).2}
    {l : (nativePositionTrackLabels B j).1 m} (h : U m l = U' m l) :
    nativePositionTorusTrackRow B G j L hT m U l = nativePositionTorusTrackRow B G j L hT m U' l := by
  unfold nativePositionTorusTrackRow
  rw [h]

/-- **`Packet7W4SectorOneRows` from the marked coordinate read.** -/
theorem packet7W4_sectorOneRows_of_coordinateRead (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ)
    (hCoord : ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
      Prefix (packet7C3SelectedChart P i) R ε g.1 0 → Packet7W4SectorOneCoordinateRead P i g.1) :
    Packet7W4SectorOneRows P i R ε κ ρ hκ seedT seedP U V := by
  intro hId hWords g hpre
  obtain ⟨-, -, -, hV⟩ := hWords g hpre
  have hseed0 : seedP g 0 = packet7W4OrdinaryZeroWords P i g.1 0 := funext (hId g)
  have hseed : packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g.1 1 (seedP g) =
      packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g.1 1
        (packet7W4OrdinaryZeroWords P i g.1) := by
    unfold packet7W1SelectedCombinedPlaneSeed
    rw [hseed0]
  have hC := hCoord g hpre
  unfold Packet7W4SectorOneCoordinateRead at hC
  dsimp only at hC ⊢
  filter_upwards [hC] with L hL
  intro hT read hread
  have hRows : ∀ l, nativePositionTorusTrackRow
      (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1) (packet7C3SelectedChart P i)
      1 L hT 1 (fun n => Subtype.val (nativePositionPlaneWordsAtPeriod
        (nativePositionTrackLabels (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
          (Nat.succ 0)).2 (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L) κ ρ
        (((2 : ℝ)^Nat.succ 0)⁻¹) hκ (V g 0) n)) l =
      nativePositionTorusTrackRow
        (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        (packet7C3SelectedChart P i) 1 L hT 1
        (fun m k => packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g.1 0 1 •
          nativePositionShellRowsP (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2
            nativePositionLocalWordLabels (packet7C3SelectedChart P i) g.1 0
            (packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g.1 1
              (packet7W4OrdinaryZeroWords P i g.1))
            (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
              (nativePositionPrescribedContacts (packet7C3SelectedChart P i) g.1 1 1 0)
              (fun _ _ => 0)) m k) l := by
    intro l
    refine torusTrackRow_congr ?_
    refine (hV l).trans ?_
    rw [hseed]
    rfl
  refine hasSum_maskedRead_of_maskedCoordinates (packet7InitialRadius (packet7C3SelectedChart P i))
    L (Nat.succ 0) _ _ (fun u hu => ?_) read hread
  simpa only [hRows] using hL hT u hu

/-- **Producer form of `Packet7W4SectorOneCoordinateRead`**: small members, the guards of the
ordinary read (`R ≤ r₀`, `ε ≤ ε₀`), every chart and every `g` with the depth-zero `Prefix`. -/
def Packet7W4SectorOneCoordinateProducer (support : ℝ) : Prop :=
  ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
    (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ ε₀ r₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ ∀ (R ε : ℝ), R ≤ r₀ → ε ≤ ε₀ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        Prefix (packet7C3SelectedChart P i) R ε g 0 → Packet7W4SectorOneCoordinateRead P i g

/-- The coordinate producer gives the rows producer. -/
theorem packet7W4_sectorOneRowsProducer_of_coordinateProducer (support : ℝ)
    (h : Packet7W4SectorOneCoordinateProducer support) :
    Packet7W4SectorOneRowsProducer support := by
  obtain ⟨S, hS, H⟩ := h
  refine ⟨S, hS, fun W s b P hs => ?_⟩
  obtain ⟨ε₀, r₀, hε, hr, H'⟩ := H W s b P hs
  refine ⟨ε₀, r₀, hε, hr, fun R ε κ ρ hκ hRr hεε i seedT U V => ?_⟩
  exact packet7W4_sectorOneRows_of_coordinateRead P i R ε κ ρ hκ seedT
    (fun z => packet7W4OrdinaryZeroWords P i z.1) U V
    (fun g hpre => H' R ε hRr hεε i g.1 hpre)

/-- **W4: the depth-zero instance from the marked coordinate producer.**  Same conclusion as
`packet7W4_selectedPhysicalAtDepthZero_of_remaining_v5`, with `Packet7W4SectorOneRowsProducer`
replaced by `Packet7W4SectorOneCoordinateProducer`. -/
theorem packet7W4_selectedPhysicalAtDepthZero_of_remaining_v6
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hProd : Packet7W4SectorOneCoordinateProducer support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ ε₀ r₀ Q₀ κ₀ B₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ 0 ≤ Q₀ ∧ 0 < κ₀ ∧ 0 ≤ B₀ ∧
      ∀ (R ε κ e Q B C : ℝ) (hκ : 0 < κ), 0 ≤ C → 0 < R → 0 < ε →
        R ≤ r₀ → ε ≤ ε₀ → κ ≤ κ₀ → Q₀ ≤ Q → B₀ ≤ B →
        R ≤ (packet7R1NativeFirstInput_coefficientLiftAt P).choose → C * R ≤ e →
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
        (∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
          Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
          Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g)
            (packet7W4OrdinaryZeroWords P i g.1)) →
        Packet7W4DepthZeroWords P i R ε κ ρ seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4FullTransferRead P i R ε seedT →
        Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V :=
  packet7W4_selectedPhysicalAtDepthZero_of_remaining_v5 support hsupport hPrinted
    (packet7W4_sectorOneRowsProducer_of_coordinateProducer support hProd)

end TiltedIsing.Impl.Reference.Packet7R1
