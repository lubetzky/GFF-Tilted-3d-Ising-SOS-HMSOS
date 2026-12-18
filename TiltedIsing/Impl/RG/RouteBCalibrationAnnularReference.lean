-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationGroupedReference
public import TiltedIsing.Impl.RG.RouteBCalibrationSelectedSignedRead
import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDF

/-! # Annular reference calibration at the admission band -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The incoming identity selects the prepared state before the annulus.
One dilation floor gives the signed reference read and the plane limit on
all shells, using the tested order comparison on that state. -/
theorem packet9RouteB_calibrationAnnularReference_of_incomingOnBand
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hIncomingOnBand : Packet9RouteBSelectedLocalizedIncoming support)
    (hScale : s.val ≤ (packet9RouteB_selectedSignedRead_of_incomingOnBand
      support hsupport hPrinted hIncomingOnBand).choose)
    (d : ℝ) (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P d Z)
    (hPeriod : P267RatioPeriodPassage P d Z) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (hg : |g| < d), |g| < δ →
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
                  HasSum (testedContribution X A lam j) (packet9PlaneShell D g J j)) := by
  have hPi : 2 * (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨δ, hδ, hSigned⟩ := (packet9RouteB_selectedSignedRead_of_incomingOnBand
    support hsupport hPrinted hIncomingOnBand).choose_spec.2 P hScale 1 one_pos hPi
  refine ⟨δ, hδ, ?_⟩
  intro i g hg hgδ D A₀ V hfin c hPinned X Zref Q m hm
  have hgδ' : ‖g‖ < δ := by rwa [Real.norm_eq_abs]
  obtain ⟨T, hSeed, hAnnular⟩ := hSigned i g hgδ' V hfin c hPinned m hm
  refine ⟨T, hSeed, ?_⟩
  intro ε R S
  obtain ⟨kSigned, hAnnular⟩ := hAnnular ε R S
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let kFourier : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  refine ⟨max kSigned kFourier, ?_⟩
  intro a ha k hk J A j U Y tested
  obtain ⟨hkSigned, hkFourier⟩ := max_le_iff.mp hk
  have hNk : (n : ℝ) ≤ (k : ℕ) := by
    exact_mod_cast (Nat.le_succ n).trans (show n + 1 ≤ (k : ℕ) from hkFourier)
  have hFourier : Packet9FourierSupportedIn 1 J :=
    packet9TransportedSourceR_supported_of_lt ha _ k (by rw [mul_one]; exact hn.trans_le hNk)
  obtain ⟨hMass, hRead⟩ := hAnnular a ha k hkSigned j
  refine ⟨⟨hMass, hRead⟩, ?_⟩
  intro hOrderComparison
  have hExit (lam : ℝ) (hlam : 0 < lam) :=
    packet9RouteB_calibrationReferenceRead_of_orderComparison
      P d Z hPhysical hPeriod i g hg j m T c a k 1 V hfin hlam hFourier hMass hRead hOrderComparison
  refine ⟨?_, fun lam hlam => (hExit lam hlam).2⟩
  have hLimit := (hExit 1 one_pos).1
  have hValue : packet9PlaneShell D g J j = ∑' o, tested o :=
    hLimit.limUnder_eq
  rw [hValue]
  exact hLimit

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
