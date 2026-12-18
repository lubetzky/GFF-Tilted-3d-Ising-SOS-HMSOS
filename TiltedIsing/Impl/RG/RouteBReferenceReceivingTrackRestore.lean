-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackContacts
import TiltedIsing.Impl.RG.RouteBReferenceReceivingCenteredTrack
import TiltedIsing.Impl.RG.RouteBReferenceReceivingCenteredSymbol
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts

/-! # Restore the local terms on the actual two native tracks -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem planeMarkedRows_hasSum_smul
    {I : Fin 2 → Type*} (A : NativePositionWordLabels I) (U : NativePositionWords A)
    (D : AdaptedInfraredCutoffData) (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (a c : ℂ) {x : ℂ}
    (h : HasSum (fun l => c * planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
      (markedPush (A.degree 1) (U 1)) N l β p) x) :
    HasSum (fun l => c * planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
      (markedPush (A.degree 1) ((a • U) 1)) N l β p) (a*x) := by
  refine (h.mul_left a).congr_fun fun l => ?_
  let T := markedPush (A.degree 1) (U 1)
  let _ : IsFiniteMeasure (T l).variation := complexMeasure_isFiniteMeasure_variation _
  have hT : markedPush (A.degree 1) ((a • U) 1) = fun l => a • T l := by
    funext l
    exact VectorMeasure.map_smul a
  rw [hT, planeLabelTerm_smul_label D _ _ _ T, mul_left_comm]

/-- Once the weighted centered read and the two canonical diagonals
match, the actual next native tracks have the full untrimmed symbol. -/
theorem routeB_nativeRestoredTrack_joined_successor_of_centered
    (D : AdaptedInfraredCutoffData) (g : ℂ) (a x : ℤˣ → ℂ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (K : JetKernel D.shell.p)
    (j n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (hβ : n = 0 → ∑ l, referenceFlavorCharge (β l) = 0) :
    let c := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
    let O := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
    let L (w : ℤˣ) := nativeColumnLabels O (routeB_nativeRestoredTrackLabels D w j).2
    let U (w : ℤˣ) := nativeColumnWords O (routeB_nativeRestoredTrackLabels D w j).2
      (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 V j 0)
      (routeB_nativeRestoredPlaneTrack D g w V j 1)
    let A (w : ℤˣ) := nativePositionShellWordLabels (L w) nativePositionLocalWordLabels
    let Y (w : ℤˣ) := nativePositionShellRowsP (L w) nativePositionLocalWordLabels D g j (U w)
      (fun _ _ => 0)
    let next := nativePositionSumWordLabels (routeB_nativeRestoredTrackLabels D (-1) (j+1)).2
      (routeB_nativeRestoredTrackLabels D 1 (j+1)).2
    let Z (w : ℤˣ) := a w • routeB_nativeRestoredPlaneTrack D g w V (j+1)
    (∀ w, HasSum (fun l => c * planeLabelTerm D ((A w).degree 1) ((A w).colors 1)
      ((A w).directions 1) (markedPush ((A w).degree 1) (Y w 1)) (n+2) l β p) (x w)) →
    a (-1)*x (-1) + a 1*x 1 =
      (K.symbol (n+1) β p - if n = 0 then K.symbol (n+1) β 0 else 0) →
    (∀ w, K.symbol 1 (fun l : Fin 2 => packet7C3SeedJetLabel D w (decide (l = 1))) 0 =
      a w * (nativeDivisor D g (j+1) * packet7C3ComplexDensity D g (j+1) w)) →
    HasSum (fun l => c * planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
      (markedPush (next.degree 1) (nativePositionSumWords (Z (-1)) (Z 1) 1)) (n+2) l β p)
      (K.symbol (n+1) β p) := by
  intro c O L U A Y next Z hCenter hValue hDiag
  let B := nativePositionLocalWordLabels
  let pc (w : ℤˣ) (m : Fin 2) (l : NativePositionLocalLabel m) :=
    (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * nativePositionPrescribedContacts D g w (j+1) m l
  let contact (w : ℤˣ) := ∑ l : NativePositionLocalLabel 1, c *
    planeLabelTerm D (B.degree 1) (B.colors 1) (B.directions 1)
      (markedPush (B.degree 1) (nativePositionContactAtoms B (pc w) 1)) (n+2) l β p
  have hNative (w : ℤˣ) :=
    routeB_nativeRestoredPlaneTrack_succ_hasSum D g w V j (n+2) β p c (x w) (hCenter w)
  have hWeighted (w : ℤˣ) :=
    planeMarkedRows_hasSum_smul _ _ D (n+2) β p (a w) c (hNative w)
  have hJoin := routeB_planeMarkedLabelTerm_hasSum_sumWords D (Z (-1)) (Z 1) (n+2) β p c
    (a (-1) * (x (-1) + contact (-1))) (a 1 * (x 1 + contact 1)) (hWeighted (-1)) (hWeighted 1)
  have hContact : a (-1)*contact (-1) + a 1*contact 1 =
      (if n = 0 then K.symbol (n+1) β 0 else 0) :=
    routeB_restoredTrackContacts_weighted_eq_of_diagonal D g (j+1) a K n β p hβ hDiag
  have hTarget : a (-1)*(x (-1)+contact (-1)) + a 1*(x 1+contact 1) = K.symbol (n+1) β p := calc
    _ = (a (-1)*x (-1)+a 1*x 1)+(a (-1)*contact (-1)+a 1*contact 1) := by ring
    _ = _ := by rw [hValue, hContact, sub_add_cancel]
  exact hTarget ▸ hJoin

end TiltedIsing.Impl.Reference.Packet7R1
