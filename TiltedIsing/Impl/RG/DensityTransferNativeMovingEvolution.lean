-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferFirstRow
public import TiltedIsing.Impl.Reference.NativeLagRows

/-! # The zero-transfer fibre of the moving native evolution -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Apply the same finite native shell transfer at each periodic
source transfer. -/
@[expose] noncomputable def nativeReceivingTransferByTransfer (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    ((ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) →ₗ[ℂ]
      ((ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) :=
  LinearMap.pi fun n => (nativeReceivingTransfer D g L j).comp (LinearMap.proj n)

/-- The native moving remainder subtracts the single outgoing probe on
the zero-transfer fibre from the entire periodic family. -/
@[expose] noncomputable def nativeReceivingRemainderByTransfer (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    ((ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) →ₗ[ℂ]
      ((ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) :=
  trimSourceTransfer (nativeReceivingTransferByTransfer D g L)
    (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.proj 0))
    (nativeSourceUnitAtTransfer D g w L) j

/-- The exact pointwise signed subtraction uses the outgoing probe of
the zero-transfer input. -/
theorem nativeReceivingRemainderByTransfer_apply (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) (n : ℤ × ℤ) :
    nativeReceivingRemainderByTransfer D g w L j x n =
      nativeReceivingTransfer D g L j (x n) -
        nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j (x 0)) •
          nativeSourceUnitAtTransfer D g w L (j+1) n := rfl

/-- The centered moving evolution restricts at zero transfer to the
finite native column evolution. -/
theorem nativeReceivingRemainderByTransfer_evolution_zero (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (k j : ℕ)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) :
    sourceRemainderEvolution (nativeReceivingRemainderByTransfer D g w L) k j X 0 =
      sourceRemainderEvolution (nativeReceivingRemainder D g w L) k j (X 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : k ≤ j
    · simp only [sourceRemainderEvolution, if_pos h, LinearMap.comp_apply]
      rw [nativeReceivingRemainderByTransfer_apply, ih, nativeSourceUnitAtTransfer_zero]
      rfl
    · simp only [sourceRemainderEvolution, if_neg h, LinearMap.id_apply]

/-- The full moving evolution at zero transfer gives the finite-volume
calibrated insertion at the same depth. -/
theorem nativeReceivingTransferByTransfer_evolution_zero (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    (hX : X 0 = nativeCalibratedInsertion D g w L 0) :
    sourceRemainderEvolution (nativeReceivingTransferByTransfer D g L) 0 j X 0 =
      nativeCalibratedInsertion D g w L j := by
  induction j with
  | zero => exact hX
  | succ j ih =>
    simp only [sourceRemainderEvolution, Nat.zero_le, if_true, LinearMap.comp_apply,
      nativeReceivingTransferByTransfer, LinearMap.pi_apply, LinearMap.proj_apply]
    rw [ih]
    unfold nativeCalibratedInsertion
    rw [nativeSourcePotential_succ_eq_transfer, map_smul]
    rfl

/-- Once the first shell of a birth has been applied, the remaining
evolution starts at the next depth. -/
theorem sourceRemainderEvolution_after_first {E : Type*} [AddCommGroup E] [Module ℂ E]
    (R : ℕ → E →ₗ[ℂ] E) (k j : ℕ) (h : k+1 ≤ j) (X : E) :
    sourceRemainderEvolution R k j X = sourceRemainderEvolution R (k+1) j (R k X) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [sourceRemainderEvolution_self, LinearMap.id_apply]
    simp only [sourceRemainderEvolution, le_rfl, if_true, LinearMap.comp_apply]
    rw [sourceRemainderEvolution_self, LinearMap.id_apply]
  | succ j hj ih =>
    rw [sourceRemainderEvolution, if_pos ((Nat.le_succ k).trans hj), LinearMap.comp_apply,
      sourceRemainderEvolution, if_pos hj, LinearMap.comp_apply, ih]

/-- The first component of the mixed recurrence is the same moving
centered one-source path, independently of the second insertion. -/
theorem nativeReceivingMixed_first_eq_remainderByTransfer
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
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
    first j = sourceRemainderEvolution (nativeReceivingRemainderByTransfer D g w L) k j X := by
  intro E pair read unit R first
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : k ≤ j
    · funext n
      have hRead := nativeReceivingMixed_first_succ D g w L Y X k j h n
      change first (j+1) n = nativeReceivingRemainderByTransfer D g w L j (first j) n at hRead
      rw [hRead, ih, sourceRemainderEvolution, if_pos h, LinearMap.comp_apply]
    · funext n
      simp only [first, sourceRemainderEvolution, if_neg h, LinearMap.id_apply]

end TiltedIsing.Impl.Reference.Packet7R1
