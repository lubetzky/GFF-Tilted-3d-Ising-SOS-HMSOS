-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPinnedUVPairWindow
import Mathlib.Tactic

/-! # The signed internal UV pair at fixed surviving sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvFourReceivingFactors_mul (f : Fin 4 → ℂ) (g : ℂ) :
    (∏ i, f i) * g = (f 0 * f 1) * (f 2 * g * f 3) := by
  rw [Fin.prod_univ_four]
  ac_rfl

/-- In the black-white, black-white ordering, collect the two contracted
receiving slots with their signed one-pair covariance. The chosen
window can depend on the surviving sites and on the whole image tuple. -/
theorem uvJointOutgoing_sum_internal_eq_pinnedPair_of_section
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p)
    (z : Fin 4 → X[T]) (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    (q : Q[T] × Q[T])
    (b w : Fin 2) (W : Fin 2 → Fin 2 → Finset (Q[T] × Q[T])) :
    let c : Fin 4 → Fin 2 := ![1,0,1,0]
    let f (i : Fin 4) := physicalT3UVReceivingCoefficient G S O 0 (c i) (z i)
    (∑ a : Fin 2, ∑ d : Fin 2, ∑ t ∈ W a d,
      (∏ i, f i (![jetBlackLabel b, jetWhiteLabel w, jetBlackLabel a, jetWhiteLabel d] i)
        (![q.1,q.2,t.1,t.2] i)) *
      quotientShellPairing G (movingNativeChart O) V 0
        ((jetBlackLabel a, JetMultiIndex.zero), t.1)
        ((jetWhiteLabel d, JetMultiIndex.zero), t.2)) =
      (f 0 (jetBlackLabel b) q.1 * f 1 (jetWhiteLabel w) q.2) *
        physicalT3PinnedUVInternalPair G S O V (torusFirstStepModeCoordinates (o (z 2)))
          (torusFirstStepModeCoordinates (o (z 3))) W := by
  intro c f
  let C (a d : Fin 2) (t : Q[T] × Q[T]) :=
    quotientShellPairing G (movingNativeChart O) V 0
      ((jetBlackLabel a, JetMultiIndex.zero), t.1)
      ((jetWhiteLabel d, JetMultiIndex.zero), t.2)
  let K (a d : Fin 2) (t : Q[T] × Q[T]) :=
    f 2 (jetBlackLabel a) t.1 * C a d t * f 3 (jetWhiteLabel d) t.2
  let ext := f 0 (jetBlackLabel b) q.1 * f 1 (jetWhiteLabel w) q.2
  calc
    _ = ∑ a, ∑ d, ∑ t ∈ W a d, ext * K a d t := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro t _
      exact uvFourReceivingFactors_mul
        (fun i => f i (![jetBlackLabel b, jetWhiteLabel w, jetBlackLabel a, jetWhiteLabel d] i)
          (![q.1,q.2,t.1,t.2] i)) (C a d t)
    _ = ext * (∑ a, ∑ d, ∑ t ∈ W a d, K a d t) := by simp only [Finset.mul_sum]
    _ = _ := by
      apply congrArg (ext * ·)
      have h2 : c 2 = 1 := rfl
      have h3 : c 3 = 0 := rfl
      simp only [physicalT3PinnedUVInternalPair, AddEquiv.symm_apply_apply, K, C, f, h2, h3, ho]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
