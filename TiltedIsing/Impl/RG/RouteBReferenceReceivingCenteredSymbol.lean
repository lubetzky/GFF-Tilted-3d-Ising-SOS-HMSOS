-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingCenteredColumns
import TiltedIsing.Impl.RG.RouteBReferenceMarkedContactAt
import TiltedIsing.Impl.Reference.W4MarkedConservedSumsAssembly

/-! # Compare the centered receiving rows with the canonical symbol -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The centered test of the complete untrimmed marked rows subtracts
precisely the zero-mode constant of the conserving quadratic symbol. -/
theorem routeB_centeredRows_hasSum_of_symbolInvariant
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (c : ℕ → ℂ) (K : JetKernel D.shell.p)
    (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hβ : n = 0 → ∑ i, referenceFlavorCharge (β i) = 0) :
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j c K →
    HasSum (fun l => c (n+2) * routeBTestMarkedRows L U D g j
      (routeBMarkedWickCenteredTest D n β p) l)
      (K.symbol (n+1) β p - if n = 0 then K.symbol (n+1) β 0 else 0) := by
  intro deg col dirs M hInv
  cases n with
  | zero =>
    let trim := nativePositionMarkedUntrimmedTrim L
    have hLoc := routeB_removedMarkedConstant_hasSum_of_invariant D deg col dirs M trim j c K hInv
      β (hβ rfl)
    have h := (hInv 0 β p hp hcons).sub hLoc
    refine h.congr_fun fun l => ?_
    rw [← mul_sub, ← markedTrimLoc_eq_planeLabelTerm_zero D deg col dirs M trim β l]
    rfl
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _), sub_zero]
    refine (hInv (n+1) β p hp hcons).congr_fun fun l => ?_
    simp only [routeBTestMarkedRows, routeBMarkedWickCenteredTest, Nat.succ_ne_zero,
      if_false, sub_zero]
    rfl

end TiltedIsing.Impl.Reference.Packet7R1
