-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagPrimitiveSplit
public import TiltedIsing.Impl.RG.RouteBShortLagBirthColumn
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical

/-! # Signed short-lag comparison on the canonical selection -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Brouwer
open scoped Topology ENNReal

/-- The signed birth limit and the two fixed-price unit estimates use
one reference prefix at each trace point, with uniform constants. -/
@[expose] def Packet8ShortLagBirthUnitBoundsOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (B C K : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
    let T := A.trajectory
    let D := movingNativeChart T.outer
    let g := J.inverse T.quarticLimit
    let d := P.nativeScale β ⟨(x, y), hx⟩
    let Z := (packet8NativeRunYLinearPairing T).toPrimitive
    let Y := (packet8NativeRunYPhysical T).toPrimitive
    0 ≤ d ∧ ∃ (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
      (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
        (packet7C3Parameters (physicalNativeShellChart D)).discriminant)^n •
        V f m hf χ α n).variation Set.univ) ≠ ⊤),
      let X := (routeBRestoreInitialOrdinaryQuartic D g
        (routeBOrientedTaylorRun D b g c V hfin)).toPrimitive
      Packet8RouteBShortLagBirthColumnAt A J b c V hfin ∧
      ∀ (r : Fin 3) j k, k ≤ j → 4 * (j - k) < j → ∀ (i : Fin 2) (slot : Fin 2 × Fin 2),
        let x := X.unitMatrix j k (0,r) (i,i) slot
        let z := Z.unitMatrix j k (0,r) (i,i) slot
        let y := Y.unitMatrix j k (0,r) (i,i) slot
        ‖z - x‖ ≤ C * memory (1 / 4) j k *
          activities j (1 / 4) (B*d) (fun t => B*d*decay (1/8)^t) ∧
        ‖y - z‖ ≤ K * d * memory (1 / 4) j k * decay (1/8)^j

/-- Use the signed moving-birth limit of the very reference prefix used
in the linear comparison, then add the ordinary and curvature errors. -/
theorem packet8_shortLagPrimitiveComparison_of_birthColumn_and_unitBounds
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val)
    {B C K : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hAt : Packet8ShortLagBirthUnitBoundsOn P B C K) :
    Packet8ShortLagPrimitiveComparisonOn P := by
  apply packet8_shortLagPrimitiveComparison_of_unitSplit P hPrinted hQuartic hScale hB hC hK
  unfold Packet8ShortLagBirthUnitBoundsOn at hAt
  filter_upwards [hAt, packet8_shortLagBirth_tendsto_referenceMemory_on_stoppedSelection
    P hPrinted hQuartic hScale] with β₀ hBounds hMemory
  intro hbase β hβ hb x y hx
  obtain ⟨hd, b, c, V, hfin, hBirth, hBound⟩ := hBounds hbase β hβ hb x y hx
  refine ⟨hd, b, c, V, hfin, fun r j k hk hLag i slot => ⟨?_, hBound r j k hk hLag i slot⟩⟩
  exact tendsto_nhds_unique (hBirth r j k hk hLag i slot)
    (hMemory hbase β hβ hb x y hx i j k hk hLag slot)

/-- Apply the signed comparison to the canonical family on the same
binder used for the Ward and counted-flow rows. -/
theorem packet8_shortLagLeaf_primitiveComparison_of_birthColumn_and_unitBounds
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    (∀ F hF, ∃ B C K : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ K ∧
      Packet8ShortLagBirthUnitBoundsOn (I F hF) B C K) →
    ∀ F hF, Packet8ShortLagPrimitiveComparisonOn (I F hF) := by
  intro hBulk hL ε hε hsmall hSelected I hRows F hF
  obtain ⟨B, C, K, hB, hC, hK, hAt⟩ := hRows F hF
  obtain ⟨_, _, _, _, hQuartic, _, _, _, _, _, _, _, _, _, _, _, hScale, _⟩ :=
    (hSelected F hF).choose_spec
  exact packet8_shortLagPrimitiveComparison_of_birthColumn_and_unitBounds (I F hF) hPrinted
    hQuartic (hScale.trans (min_le_left ..)) hB hC hK hAt

end TiltedIsing.Impl.RG.Weak51
