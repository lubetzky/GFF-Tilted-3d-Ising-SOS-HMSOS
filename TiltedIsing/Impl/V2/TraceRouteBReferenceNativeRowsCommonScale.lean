-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBReferenceNativeRowsCommonScale
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBReferenceNativeRowsSelected

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRowsSelected

public section

open Filter Set

open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed

/-- Trace selection variant of the declaration at `RouteBReferenceNativeRowsCommonScale.lean`. -/
theorem packet8RouteBReferenceNativeRowsCommonScaleOn_selectedShortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F)
    (L : ℝ) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected := traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let P := hSelected.choose
    ∃ C : JetFlowConstants,
    let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
    let iPrice : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
    let gPrice : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
    let S := P.hRun.selection
    let K := Icc (S.s.val / (4 * (1 + S.b*S.s.val))) (1/2)
    let prices := packet8RouteBItem5PricesAt P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) q iPrice gPrice
    let c₁ := prices.1.val
    let cΓ := prices.2.1.val
    let κ₀ := prices.2.2.val
    let d := packet8RouteBItem5FloorAt P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) q iPrice gPrice
    ∃ κ ε δ κVac bVac : ℝ,
      0 < κ ∧ κ ≤ κ₀ ∧ 0 < κVac ∧ 8 * Real.sqrt cΓ ≤ bVac ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧
      ∃ V : K → RouteBReferenceOrders,
      Packet8AtomicEventuallyOn P (fun A J =>
        ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
          (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
            (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) L),
        ∃ i : P.weights.weights × DressedSourceParameter S.s.val S.b,
          let Ac := movingNativeChart (S.P.O i.1 i.2)
          let D := packet7C3SelectedChart S.P i
          Ac = movingNativeChart A.trajectory.outer ∧
          Packet8RouteBItem5CostAt (physicalKernelChart Ac false) c₁ cΓ κ₀ 1 1 1 1 κ d ε ∧
          ∃ hw : packet7InitialRadius D / 2 ∈ K, (V ⟨_, hw⟩).PinnedViaUV D ∧
          ∃ hfin, ∃ E M : ℝ, 0 ≤ M ∧
            let g := J.inverse A.trajectory.quarticLimit
            let X := routeBRestoreInitialOrdinaryQuartic Ac g
              (routeBOrientedTaylorRun Ac 1 g (Classical.choice hd).c (V ⟨_, hw⟩) hfin)
            0 ≤ E ∧ ∃ ℓ : ℝ, 0 < ℓ ∧
              Packet8RouteBProjectedNativeRowsAt A.trajectory ℓ c₁ cΓ 1 1 1 1 κ d δ ∧
              let Z := X.routeBScale ℓ
              Packet8RouteBReferenceRowsAt Z c₁ cΓ 1 1 1 1 κ d δ ∧
              ∀ j, ∃ C : ℝ≥0∞, C < ⊤ ∧
                let s := infraredScale D.shell j
                Env (fun u (a : Item5RelativeSourceSlot 1) =>
                  let p := a.atAnchor u
                  a.weight κVac bVac s s u *
                    ‖Z.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C) := by
  intro ε hε hsmall hSelected P
  obtain ⟨C, h⟩ := packet8RouteBReferenceNativeRowsOn_selectedShortLag_forTrace
    hBulk hL hksw hPrinted F hF L
  refine ⟨C, ?_⟩
  intro q iPrice gPrice S K prices c₁ cΓ κ₀ d
  obtain ⟨κ, ε', δ, κVac, bVac, hκ, hκle, hκVac, hbVac, hε', hδ, hδε, V, h⟩ := h
  refine ⟨κ, ε', δ, κVac, bVac, hκ, hκle, hκVac, hbVac, hε', hδ, hδε, V, ?_⟩
  filter_upwards [h] with β₀ hAt hbase β hβ hb x y hx hd
  obtain ⟨⟨cap, hcap, hNative⟩, i, hi, hCost, hw, hPinned, hfin, E, M, hM, hE, hRows, hScaled⟩ :=
    hAt hbase β hβ hb x y hx hd
  let ℓ : ℝ := min cap (min 1 (min (1 / (1 + E)) (1 / (1 + M))))
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hcap' : ℓ ≤ cap := min_le_left _ _
  have h1 : ℓ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hE' : ℓ * E ≤ 1 := by
    have hle : ℓ ≤ 1 / (1 + E) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have := mul_le_mul_of_nonneg_right hle hE
    have hd : 0 < 1 + E := by linarith
    have : (1 / (1 + E)) * E ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hd]; linarith
    linarith
  have hM' : ℓ * M ≤ 1 := by
    have hle : ℓ ≤ 1 / (1 + M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have := mul_le_mul_of_nonneg_right hle hM
    have hd : 0 < 1 + M := by linarith
    have : (1 / (1 + M)) * M ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hd]; linarith
    linarith
  exact ⟨i, hi, hCost, hw, hPinned, hfin, E, M, hM, hE, ℓ, hℓ,
    hNative ℓ hℓ hcap', hScaled ℓ hℓ.le h1 hE' hM'⟩

end TiltedIsing.Impl.RG.Weak51
