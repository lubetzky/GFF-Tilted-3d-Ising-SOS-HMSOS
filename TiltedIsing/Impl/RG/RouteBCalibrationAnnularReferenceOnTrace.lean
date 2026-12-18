-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationAnnularReference
public import TiltedIsing.Impl.RG.RouteBCalibrationStoppedAnnularReference
import all TiltedIsing.Impl.RG.AtomicCovarianceOn

/-! # Annular reference calibration on the stopped chart -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow FiniteWindow.TwoRun FiniteWindow.TwoRun.PlaneContract
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators Topology

/-- The reference limits and signed reads at a compact chart point, using
the order-total comparison on the prepared reference state. -/
@[expose] def Packet9RouteBCalibrationAnnularReferenceAt
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {d : ℝ}
    {Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ}
    (hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d) : Prop :=
  let D := packet7C3SelectedChart P i
  let A₀ := movingNativeChart (P.O i.1 i.2)
  ∀ (V : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), V.PinnedViaUV D →
  let X := packet9RouteBReferenceAllOrderRun A₀ 1 g c V hfin
  let Zref := packet9RouteBReferenceAllOrderTaylorRun A₀ 1 g c V hfin
  let Q := (routeBRestoreInitialOrdinaryQuartic A₀ g { Zref with source := -Zref.source }).toPrimitive
  ∀ (m : ℕ), 3 ≤ m + 1 → ∃ T : State,
    (T 0 = packet9RouteBReferencePlaneSeed D g c V hfin ∧
      Packet9RouteBCalibrationIncomingTrace D g 1 (m+1) Q.sourcePrepared T) ∧
    ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ), ∃ k₀ : ℕ+,
      ∀ (a : Fin (m+1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ (k : ℕ+), k₀ ≤ k →
      let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
      let A := packet9LatticeProfiles a k
      ∀ (j : ℕ),
        let U := routeBReceiverAlternated (prepared D g j (T j))
        let Y := (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
        let tested := routeBTestedPlaneOccurrence D g j U a k
        (Summable (fun o => ‖tested o‖) ∧
          HasSum (fun e : Fin (m+1) → CoefficientRgEdge =>
            ((m+1).factorial : ℂ) * X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
              ∏ i, A i (e i)) (∑' o, tested o)) ∧
        ((hOrderComparison : RouteBCalibrationOrderComparisonAt D g j Y T c a k 1) →
          Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (packet9PlaneShell D g J j)) ∧
            ∀ (lam : ℝ), 0 < lam →
              HasSum (testedContribution X A lam j) (packet9PlaneShell D g J j))

/-- The compact annular read holds on the stopped trace after one cold
threshold, with the incoming identity and its signed-read ceiling at the
same selected support. -/
theorem packet9RouteB_calibrationAnnularReferenceOn_of_signedReadCeiling
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hIncomingOnBand : Packet9RouteBSelectedLocalizedIncoming P.hRun.support.val)
    (hScale : P.hRun.selection.s.val ≤ (packet9RouteB_selectedSignedRead_of_incomingOnBand
      P.hRun.support.val P.hRun.support.property hPrinted hIncomingOnBand).choose)
    (d : ℝ) (hd : 0 < d)
    (Z : (P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b) →
      ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P.hRun.selection.P d Z)
    (hPeriod : P267RatioPeriodPassage P.hRun.selection.P d Z) :
    Packet8AtomicEventuallyOn P (fun A J =>
      ∃ i : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b,
        movingNativeChart A.trajectory.outer = movingNativeChart (P.hRun.selection.P.O i.1 i.2) ∧
        ∃ hg : |J.inverse A.trajectory.quarticLimit| < d,
          Packet9RouteBCalibrationAnnularReferenceAt P.hRun.selection.P hPhysical i
            (J.inverse A.trajectory.quarticLimit) hg) := by
  obtain ⟨δ, hδ, hRead⟩ := packet9RouteB_calibrationAnnularReference_of_incomingOnBand
    P.hRun.selection.P P.hRun.support.property hPrinted hIncomingOnBand hScale d Z hPhysical hPeriod
  exact packet9RouteB_calibrationReferenceOn_of_compactRead P hQuartic d δ hd hδ
    (Packet9RouteBCalibrationAnnularReferenceAt P.hRun.selection.P hPhysical) hRead

end TiltedIsing.Impl.RG.Weak51
