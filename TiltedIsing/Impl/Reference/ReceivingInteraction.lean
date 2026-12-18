-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.FreeInsertion
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # The ordinary interaction in each native source birth

Separate the tensor with one source and no ordinary endpoint before
taking the norm. The remaining transfer contains an explicit difference
of ordinary weights even in its vacuum-normalizing term.
-/

public section

open Finset

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private noncomputable def positivePart {m : ℕ} (A : Alg m) : Alg m :=
  A - algebraMap ℂ (Alg m) (scalarPart A)

private theorem positivePart_sub {m : ℕ} (A B : Alg m) :
    positivePart (A - B) = positivePart A - positivePart B := by
  simp only [positivePart, map_sub]
  abel

/-- The finite geometric inverse of the ordinary Wick weight under a
nonzero scalar vacuum guard. -/
@[expose] noncomputable def inverseWeight {m : ℕ} (W : Alg m) : Alg m :=
  (scalarPart W)⁻¹ • ∑ k ∈ range (4 * m + 1), (1 - (scalarPart W)⁻¹ • W) ^ k

private theorem inverseWeight_mul {m : ℕ} {W : Alg m}
    (hW : scalarPart W ≠ 0) : inverseWeight W * W = 1 := by
  let U := 1 - (scalarPart W)⁻¹ • W
  have hU : scalarPart U = 0 := by
    simp [U, scalarPart_one, hW]
  have hpow : U ^ (4 * m + 1) = 0 := pow_eq_zero_of_scalarPart_eq_zero hU
  have hs : 1 - U = (scalarPart W)⁻¹ • W := by simp [U]
  have hg := geom_sum_mul_neg U (4 * m + 1)
  rw [hpow, sub_zero, hs, mul_smul_comm] at hg
  simpa only [inverseWeight, U, smul_mul_assoc] using hg

/-- Normalize a marked moment by the same exterior weight as the ordinary
logarithm. Keep its scalar part so it can contribute to a two-source scalar. -/
@[expose] noncomputable def normalizedWeightInsertion {m : ℕ} (W : Alg m) :
    Alg m →ₗ[ℂ] Alg m :=
  LinearMap.mulLeft ℂ (inverseWeight W)

/-- The scalar projection of the normalized moment divides by the ordinary
vacuum on that same carrier. -/
theorem scalarPart_normalizedWeightInsertion {m : ℕ} {W : Alg m}
    (hW : scalarPart W ≠ 0) (A : Alg m) :
    scalarPart (normalizedWeightInsertion W A) = scalarPart A / scalarPart W := by
  have hs := congrArg scalarPart (inverseWeight_mul hW)
  rw [scalarPart_mul, scalarPart_one] at hs
  have hinv : scalarPart (inverseWeight W) = (scalarPart W)⁻¹ :=
    (eq_div_iff hW).2 hs |>.trans (one_div _)
  rw [normalizedWeightInsertion, LinearMap.mulLeft_apply, scalarPart_mul, hinv,
    div_eq_mul_inv, mul_comm]

/-- The exterior part of the normalized moment is the actual one-source
logarithm derivative. -/
theorem normalizedWeightInsertion_sub_scalar {m : ℕ} (W A : Alg m) :
    normalizedWeightInsertion W A -
      algebraMap ℂ (Alg m) (scalarPart (normalizedWeightInsertion W A)) =
      gmt20NativeLogInsertion W A := rfl

/-- A factored first derivative of the weight gives the first derivative
of the normalized logarithm by removing its scalar component. -/
theorem logInsertion_mul_of_vacuum {m : ℕ} {W : Alg m}
    (hW : scalarPart W ≠ 0) (X : Alg m) :
    gmt20NativeLogInsertion W (W * X) =
      X - algebraMap ℂ (Alg m) (scalarPart X) := by
  change positivePart (inverseWeight W * (W * X)) = positivePart X
  rw [← mul_assoc, inverseWeight_mul hW, one_mul]

/-- The signed difference from the unit ordinary weight. Both terms
contain an ordinary weight difference, including the vacuum subtraction. -/
theorem logInsertion_sub_free_eq {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (hF : F 1 = 1) (U J : Alg m) (hW : scalarPart (F U) ≠ 0) :
    let W := F U
    gmt20NativeLogInsertion W (F (U * J)) - gmt20NativeLogInsertion 1 (F J) =
      gmt20NativeLogInsertion W (F ((U - 1) * J) - F (U - 1) * F J) := by
  intro W
  have hunit : inverseWeight (1 : Alg n) = 1 := by
    have h := inverseWeight_mul (W := (1 : Alg n)) (by rw [scalarPart_one]; exact one_ne_zero)
    rwa [mul_one] at h
  have h (V A : Alg n) : gmt20NativeLogInsertion V A = positivePart (inverseWeight V * A) :=
    rfl
  have hsplit : F ((U - 1) * J) - F (U - 1) * F J = F (U * J) - W * F J := by
    simp only [sub_mul, one_mul, map_sub, hF, W]
    abel
  rw [hsplit, h, h, h, hunit, one_mul, mul_sub, ← mul_assoc (inverseWeight W),
    inverseWeight_mul hW, one_mul, positivePart_sub]

/-- The native kinetic ratio before the incoming field rescaling. -/
@[expose] noncomputable def nativeStepRatio (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) : ℂ :=
  (packet7C3Parameters D).scalarRatio (limitLocalValues (packet7InitialRadius D)
    (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j))

/-- The absorbed covariance acting on the native finite-volume carrier. -/
@[expose] noncomputable def nativeReceivingCovariance (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) : Fin (irDim (packet7InitialRadius D) L) → ℂ :=
  (packet7C3Parameters D).shellCovariance (packet7InitialRadius D) L j (nativeStepRatio D g j)

/-- The actual ordinary weight before Wick integration at this depth. -/
@[expose] noncomputable def nativeReceivingWeight (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) : Alg (irDim (packet7InitialRadius D) L) :=
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
  expTrunc (substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V L)))

/-- The scalar ordinary weight after the finite-volume integration. -/
@[expose] noncomputable def nativeReceivingVacuum (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) : ℂ :=
  scalarPart (partialWick (nativeReceivingCovariance D g L j) (nativeReceivingWeight D g L j))

/-- The signed part of a one-source transfer containing the ordinary weight
difference. The two terms are the mixed Wick term and its disconnected
product on the same finite-volume carrier. -/
@[expose] noncomputable def nativeInteractionInsertion (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (X : Alg (irDim (packet7InitialRadius D) L)) :
    Alg (irDim (packet7InitialRadius D) L) :=
  let wick := partialWick (nativeReceivingCovariance D g L j)
  let U := nativeReceivingWeight D g L j
  let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ X)
  gmt20NativeLogInsertion (wick U) (wick ((U - 1) * J) - wick (U - 1) * wick J)

/-- The actual transfer of the local source is the exact direct carry
plus a signed insertion with an ordinary weight difference. -/
theorem nativeReceivingTransfer_unit_of_vacuum (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) (hdiv : nativeDivisor D g j ≠ 0)
    (hnext : nativeDivisor D g (j + 1) ≠ 0)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    nativeReceivingTransfer D g L j (nativeSourceUnit D g w L j) =
      nativeCarry D j g • nativeSourceUnit D g w L (j + 1) +
        nativeInteractionInsertion D g L j (nativeSourceUnit D g w L j) := by
  let cov := nativeReceivingCovariance D g L j
  let U := nativeReceivingWeight D g L j
  let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (nativeSourceUnit D g w L j))
  have hsub := logInsertion_sub_free_eq (partialWick cov) (partialWick_one cov) U J
    (show scalarPart (partialWick cov U) ≠ 0 from hW)
  have hfree := freeWick_nativeSourceUnit D g w L j hdiv hnext cov
  change gmt20NativeLogInsertion 1 (partialWick cov J) =
    nativeCarry D j g • nativeSourceUnit D g w L (j + 1) at hfree
  dsimp only at hsub
  rw [hfree] at hsub
  have h := sub_eq_iff_eq_add.mp hsub
  rw [add_comm] at h
  simpa only [nativeInteractionInsertion, cov, U, J, nativeReceivingTransfer, nativeSourceTransfer,
    nativeReceivingCovariance, nativeReceivingWeight, nativeStepRatio, nativeDivisor,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]
    using h

/-- At a positive birth lag the direct carry cancels at the actual
projection, before summing any subsequent history. -/
theorem nativeReceivingRemainder_unit_of_transfer (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j : ℕ) (hnext : nativeDivisor D g (j + 1) ≠ 0)
    (hT : nativeReceivingTransfer D g L j (nativeSourceUnit D g w L j) =
      nativeCarry D j g • nativeSourceUnit D g w L (j + 1) +
        nativeInteractionInsertion D g L j (nativeSourceUnit D g w L j)) :
    nativeReceivingRemainder D g w L j (nativeSourceUnit D g w L j) =
      nativeInteractionInsertion D g L j (nativeSourceUnit D g w L j) -
      (nativeOutgoingProbe D g w L (j + 1)
        (nativeInteractionInsertion D g L j (nativeSourceUnit D g w L j))) •
        nativeSourceUnit D g w L (j + 1) := by
  simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply, hT, map_add, map_smul,
    nativeOutgoingProbe_unit w hL hn (j + 1) hnext, one_smul, add_sub_add_left_eq_sub]

/-- At zero lag the carry subtracts from the same outgoing probe, leaving
only the signed interacting contribution. -/
theorem nativeBirthColumn_self_of_transfer (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j : ℕ) (hnext : nativeDivisor D g (j + 1) ≠ 0)
    (hT : nativeReceivingTransfer D g L j (nativeSourceUnit D g w L j) =
      nativeCarry D j g • nativeSourceUnit D g w L (j + 1) +
        nativeInteractionInsertion D g L j (nativeSourceUnit D g w L j)) :
    nativeBirthColumn D g w L j j = nativeOutgoingProbe D g w L (j + 1)
      (nativeInteractionInsertion D g L j (nativeSourceUnit D g w L j)) := by
  simp only [nativeBirthColumn, ite_true, hT, map_add, map_smul, smul_eq_mul,
    nativeOutgoingProbe_unit w hL hn (j + 1) hnext, mul_one, add_sub_cancel_left]

end TiltedIsing.Impl.Reference.Packet7R1
