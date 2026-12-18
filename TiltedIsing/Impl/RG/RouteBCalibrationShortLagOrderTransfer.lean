-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalPredecessorsOnShortLag
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueTarget
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryTransfer
import TiltedIsing.Impl.RG.RouteBRestoredLogOrdersFromSelected

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1
open scoped ENNReal SchwartzMap Topology

/-- The inner limit uses the same physical window, even when the two
witnesses use different histories for the intermediate period orders. -/
theorem routeB_physicalWitness_order_eq_of_differentRatioHistories
    (D : AdaptedInfraredCutoffData) (g : ℝ) (Zg Zg' : ℕ → ℝ → ℂ)
    (j m : ℕ) (hm : 0 < m)
    (V V' : ℝ → SelectedPlaneWords) (Y Y' : SelectedPlaneWords)
    (h : RouteBPhysicalWitnessAt D g Zg j m hm V Y)
    (h' : RouteBPhysicalWitnessAt D g Zg' j m hm V' Y')
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ)
    (hJ : Packet9FourierSupportedIn band J) (n : ℕ) :
    routeBMarkedTestedPlaneOrder D g ⟨m-1, Nat.sub_lt hm Nat.zero_lt_one⟩ J j Y n =
      routeBMarkedTestedPlaneOrder D g ⟨m-1, Nat.sub_lt hm Nat.zero_lt_one⟩ J j Y' n := by
  obtain ⟨_, _, _, _, _, hL, hP⟩ := h J band hJ
  obtain ⟨_, _, _, _, _, hL', hP'⟩ := h' J band hJ
  exact routeB_markedTestedPlaneOrder_eq_of_commonCutoffLimit D g _ J j n
    (Zg j) (Zg' j) V V' Y Y'
    (hL.mono fun _ hL hPos => (hL hPos).2.1 n)
    (hL'.mono fun _ hL' hPos => (hL' hPos).2.1 n) (hP n) (hP' n)

/-- Transfer the kept physical order comparison to the predecessor words on the
certified receiver at a coupling in both discs. -/
theorem routeB_calibrationOrderComparison_of_predecessorWitness
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {d dGlue : ℝ}
    {Z ZGlue : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ}
    {hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P d Z}
    {hPhysicalGlue : RouteBPhysicalLogOrdersOn P dGlue ZGlue}
    (hCompare : RouteBCalibrationOrderComparisonOnMember P dGlue ZGlue hPhysicalGlue)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
    (hg : |g| < d) (hgGlue : |g| < dGlue)
    (V : RouteBReferenceOrders) (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant)^r •
        V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (c : Fin 3 → Fin 2 → ℂ) (hPinned : V.PinnedViaUV (packet7C3SelectedChart P i))
    (m : ℕ) (κ ρ C : ℝ) (T Uord : State)
    (hSeed : T 0 = packet9RouteBReferencePlaneSeed (packet7C3SelectedChart P i) g c V hfin)
    (hLocalized : ∀ j, RouteBReceiverLocalizedAt
      (packet7C3SelectedChart P i) g κ ρ C (m+1) T Uord j) :
    ∀ (j : ℕ) (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
      RouteBCalibrationOrderComparisonAt (packet7C3SelectedChart P i) g j
        (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
        T c a k 1 := by
  intro j a k
  let D := packet7C3SelectedChart P i
  let X := hPhysical i g hg j (m+1) (Nat.succ_pos m)
  let Y := hPhysicalGlue i g hgGlue j (m+1) (Nat.succ_pos m)
  have hOrder := hCompare i g hgGlue m κ ρ C T Uord c V hfin hPinned
    hSeed hLocalized a k 1 j
  intro hJ n hn
  exact (routeB_physicalWitness_order_eq_of_differentRatioHistories D g (Z i g) (ZGlue i g)
    j (m+1) (Nat.succ_pos m) X.choose Y.choose X.choose_spec.choose Y.choose_spec.choose
    X.choose_spec.choose_spec.2.2 Y.choose_spec.choose_spec _ 1 hJ n).trans (hOrder hJ n hn)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
