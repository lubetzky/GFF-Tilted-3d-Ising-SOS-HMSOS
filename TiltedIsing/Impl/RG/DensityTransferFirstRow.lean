-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferJoins

/-! # First marked row of the moving mixed evolution -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The first row of the mixed evolution propagates by the one-source
transfer and uses the probe from its own zero-transfer fibre. This is
the first row entering both the terminal and the earlier joins. -/
theorem nativeReceivingMixed_first_succ (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L : ℝ) (Y : (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    (k j : ℕ) (hk : k ≤ j) (n : ℤ × ℤ) :
    let E := Alg (irDim (packet7InitialRadius D) L)
    let pair (t : ℕ) := LinearMap.pi fun m =>
      (nativeReceivingPairStep D g L t (Y m t)).comp (LinearMap.proj m)
    let read (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
      (LinearMap.fst ℂ E E)).comp (LinearMap.proj (0 : ℤ × ℤ))
    let unit (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E))
    let R := trimSourceTransfer pair read unit
    let first (t : ℕ) (m : ℤ × ℤ) :=
      (sourceRemainderEvolution R k t (fun l => (X l, 0)) m).1
    first (j+1) n =
      nativeReceivingTransfer D g L j (first j n) -
        nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j (first j 0)) •
          nativeSourceUnitAtTransfer D g w L (j+1) n := by
  intro E pair read unit R first
  dsimp only [first]
  simp only [sourceRemainderEvolution, ite_eq_left hk, LinearMap.comp_apply]
  rfl

/-- The zero-transfer first row is the ordinary native remainder
evolution on that fibre. Its centered probe and local atom are
therefore the ones used by the native column mass estimate. -/
theorem nativeReceivingMixed_first_zero (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L : ℝ) (Y : (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) (k j : ℕ) :
    let E := Alg (irDim (packet7InitialRadius D) L)
    let pair (t : ℕ) := LinearMap.pi fun m =>
      (nativeReceivingPairStep D g L t (Y m t)).comp (LinearMap.proj m)
    let read (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
      (LinearMap.fst ℂ E E)).comp (LinearMap.proj (0 : ℤ × ℤ))
    let unit (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E))
    let R := trimSourceTransfer pair read unit
    let first (t : ℕ) (m : ℤ × ℤ) :=
      (sourceRemainderEvolution R k t (fun l => (X l, 0)) m).1
    first j 0 = sourceRemainderEvolution (nativeReceivingRemainder D g w L) k j (X 0) := by
  intro E pair read unit R first
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hk : k ≤ j
    · have hStep : first (j+1) 0 =
          nativeReceivingTransfer D g L j (first j 0) -
            nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j (first j 0)) •
              nativeSourceUnitAtTransfer D g w L (j+1) 0 :=
        nativeReceivingMixed_first_succ D g w L Y X k j hk 0
      rw [hStep, ih, nativeSourceUnitAtTransfer_zero]
      simp only [sourceRemainderEvolution, ite_eq_left hk, LinearMap.comp_apply]
      rfl
    · simp only [first, sourceRemainderEvolution, ite_eq_right hk, LinearMap.id_apply]

end TiltedIsing.Impl.Reference.Packet7R1
