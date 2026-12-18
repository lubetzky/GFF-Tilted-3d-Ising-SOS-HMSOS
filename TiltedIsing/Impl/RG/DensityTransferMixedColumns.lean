-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUnit
public import TiltedIsing.Impl.RG.DensityReferenceVolume

/-! # Calibrated mixed columns at labelled transfers -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The first input at each transfer keeps its momentum through the whole
mixed history. The local coefficient used to split that label is read once
at zero transfer and multiplies its local density at every transfer.
The other label and the joint seed remain on the same history. -/
theorem nativeReceivingMixed_scalar_eq_calibratedColumns_of_transferFamily
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X₀ H₀ : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    (hX₀ : X₀ 0 = nativeCalibratedInsertion D g w L 0) (j : ℕ) (n : ℤ × ℤ) :
    let E := Alg (irDim (packet7InitialRadius D) L)
    let row (t : ℕ) (k : ℤ × ℤ) := nativeReceivingPairHistory D g L (Y k) (X₀ k) (H₀ k) t
    let T (t : ℕ) : ((ℤ × ℤ) → E × E) →ₗ[ℂ] ((ℤ × ℤ) → E × E) :=
      LinearMap.pi fun k => (nativeReceivingPairStep D g L t (Y k t)).comp (LinearMap.proj k)
    let read (t : ℕ) : ((ℤ × ℤ) → E × E) →ₗ[ℂ] ℂ :=
      ((nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ E E)).comp (LinearMap.proj 0)
    let unit (t : ℕ) (k : ℤ × ℤ) : E × E := (nativeSourceUnitAtTransfer D g w L t k, 0)
    let R := trimSourceTransfer T read unit
    let emit := (scalarPart.comp (nativeReceivingMixed D g L j (Y n j))).comp (LinearMap.proj n)
    let q := nativeFiniteDensity D g w L
    emit (row j) =
      emit (sourceRemainderEvolution R 0 j (row 0 - q 0 • unit 0)) +
        ∑ t ∈ range (j + 1), q t * emit (if t = j then unit j else
          sourceRemainderEvolution R (t + 1) j (R t (unit t))) := by
  intro E row T read unit R emit q
  have hstep (t : ℕ) : row (t + 1) = T t (row t) := by
    funext k
    rfl
  have hq (t : ℕ) : read t (row t) = q t := by
    change nativeOutgoingProbe D g w L t
      (nativeReceivingPairHistory D g L (Y 0) (X₀ 0) (H₀ 0) t).1 = q t
    rw [hX₀]
    exact nativeReceivingPairHistory_probe_eq_nativeFiniteDensity D g w L (Y 0) (H₀ 0) t
  have h := congrArg emit (source_eq_signed_birth_rows T read unit row hstep j)
  dsimp only at h
  simp only [map_add, map_sum, map_smul, smul_eq_mul, hq] at h
  have hTail : (∑ t ∈ range j, q t * emit (if t = j then unit j else
        sourceRemainderEvolution R (t + 1) j (R t (unit t)))) =
      ∑ t ∈ range j, q t * emit (sourceRemainderEvolution R (t + 1) j (R t (unit t))) :=
    sum_congr rfl fun t ht => by rw [ite_eq_right (Nat.ne_of_lt (mem_range.mp ht))]
  rw [sum_range_succ, ite_eq_left rfl, ← add_assoc, hTail]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
