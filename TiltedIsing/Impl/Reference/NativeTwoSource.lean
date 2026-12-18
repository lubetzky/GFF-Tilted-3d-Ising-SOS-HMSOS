-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.C3TestedDensity
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # The joint two-source endpoint and the native shell scalar -/

public section

open Finset

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem scalarPart_gmt20NativeRestrictModes (b c L : ℝ) (A : Alg (irDim b L)) :
    scalarPart (gmt20NativeRestrictModes b c L A) = scalarPart A := by
  have h : (ExteriorAlgebra.algebraMapInv : Alg (irDim c L) →ₐ[ℂ] ℂ).comp
      (gmt20NativeRestrictModes b c L) = ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp [gmt20NativeRestrictModes, ExteriorAlgebra.algebraMapInv]
  rw [scalarPart_apply, scalarPart_apply, ← AlgHom.comp_apply, h]

/-- At a fixed ordinary Wick weight, the mixed logarithm is linear jointly
in the first source and the incoming coefficient carrying both labels.
The second source is held at its actual value. -/
@[expose] noncomputable def mixedLogInsertionLinear {m n : ℕ}
    (F : Alg m →ₗ[ℂ] Alg n) (U Y : Alg m) : Alg m × Alg m →ₗ[ℂ] Alg n :=
  let M := (normalizedWeightInsertion (F U)).comp (F.comp (LinearMap.mulLeft ℂ U))
  (M.comp (LinearMap.mulRight ℂ Y) -
    (LinearMap.mulRight ℂ (M Y)).comp M).coprod M

/-- The mixed scalar on a finite carrier has both its disconnected product
and the contribution linear in the joint incoming endpoint. -/
theorem scalarPart_mixedLogInsertionLinear {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (U X Y H : Alg m) (hW : scalarPart (F U) ≠ 0) :
    scalarPart (mixedLogInsertionLinear F U Y (X, H)) =
      scalarPart (F (U * (X * Y + H))) / scalarPart (F U) -
        (scalarPart (F (U * X)) / scalarPart (F U)) *
          (scalarPart (F (U * Y)) / scalarPart (F U)) := by
  simp only [mixedLogInsertionLinear, LinearMap.coprod_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_add, map_sub,
    scalarPart_mul, scalarPart_normalizedWeightInsertion hW, mul_add, add_div]
  ring

/-- The two independently labelled point sources at the finite UV restart
of the proof of Proposition 5.50 [`thm:sharp-source-flow`]. The complete mixed insertion retains its scalar for
the UV readout and its positive exterior component for the joint endpoint. -/
@[expose] noncomputable def nativeUVJointInsertion (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (w₁ w₂ : ℤˣ) (x y : ℝ × ℝ) :
    Alg (irDim (packet7InitialRadius D) L) :=
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius D
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let source w z := (P.Z : ℂ)⁻¹ • substitute
    (packet7C3PointField D L N true w z * packet7C3PointField D L N false w z)
  mixedLogInsertionLinear F U (source w₂ y) (source w₁ x, 0)

/-- With the two bare field calibrations retained, the signed joint UV
scalar agrees with the finite native two-density covariance at stop zero. -/
theorem scalarPart_nativeUVJointInsertion_eq_bandDensity_of_vacuum
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ)
    (hW : scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0) :
    scalarPart (nativeUVJointInsertion D g L N w w x 0) =
      ((packet7C3Parameters D).Z : ℂ)⁻¹ ^ 2 * packet7C3BandDensity D g L N 0 w x := by
  classical
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius D
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let U := expTrunc
    (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N))
  let J z := substitute
    (packet7C3PointField D L N true w z * packet7C3PointField D L N false w z)
  have hW' : scalarPart (F U) ≠ 0 := hW
  have hm := scalarPart_mixedLogInsertionLinear F U (J x) (J 0) 0 hW'
  change scalarPart (mixedLogInsertionLinear F U
    (((packet7C3Parameters D).Z : ℂ)⁻¹ • J 0)
    (((packet7C3Parameters D).Z : ℂ)⁻¹ • J x, 0)) = _
  simp only [packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul, one_pow, one_mul]
  simpa only [F, J, U, P, c, packet7C3BandDensity, pow_zero, div_one, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, scalarPart_gmt20NativeRestrictModes, add_zero, mul_assoc] using hm

/-- The same absorbed covariance, ordinary Wick weight and field divisor
as the one-source transfer. The mixed result keeps its scalar for the
shell readout before the field-dependent component is propagated. -/
@[expose] noncomputable def nativeReceivingMixed (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (Y : Alg (irDim (packet7InitialRadius D) L)) :
    Alg (irDim (packet7InitialRadius D) L) × Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ]
      Alg (irDim (packet7InitialRadius D) L) :=
  let prepare := substitute.toLinearMap.comp (rescaleEven (nativeDivisor D g j)⁻¹)
  (mixedLogInsertionLinear (partialWick (nativeReceivingCovariance D g L j))
    (nativeReceivingWeight D g L j) (prepare Y)).comp (prepare.prodMap prepare)

/-- If the first label reaches this step entirely inside a joint endpoint,
its scalar is the same vacuum-normalized linear readout as for a single
insertion. This term persists when the disconnected product vanishes. -/
theorem scalarPart_nativeReceivingMixed_joint_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Y H : Alg (irDim (packet7InitialRadius D) L)) (hW : nativeReceivingVacuum D g L j ≠ 0) :
    scalarPart (nativeReceivingMixed D g L j Y (0, H)) =
      scalarPart (partialWick (nativeReceivingCovariance D g L j)
        (nativeReceivingWeight D g L j * substitute (rescaleEven (nativeDivisor D g j)⁻¹ H))) /
          nativeReceivingVacuum D g L j := by
  unfold nativeReceivingMixed
  simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, map_zero]
  rw [scalarPart_mixedLogInsertionLinear _ _ _ _ _ hW]
  simp [nativeReceivingVacuum]

/-- Propagate the first label and the joint exterior component together,
holding the second label's history fixed. The mixed scalar is read separately. -/
@[expose] noncomputable def nativeReceivingPairStep (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (Y : Alg (irDim (packet7InitialRadius D) L)) :
    Alg (irDim (packet7InitialRadius D) L) × Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ]
      Alg (irDim (packet7InitialRadius D) L) × Alg (irDim (packet7InitialRadius D) L) :=
  let center := LinearMap.id - (Algebra.linearMap ℂ _).comp scalarPart
  ((nativeReceivingTransfer D g L j).comp (LinearMap.fst ℂ _ _)).prod
    (center.comp (nativeReceivingMixed D g L j Y))

/-- Joint field dependence from the initial endpoint follows the same
linear transfer as the first label. Only the scalar is emitted at this step. -/
theorem nativeReceivingPairStep_joint (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (Y H : Alg (irDim (packet7InitialRadius D) L)) :
    nativeReceivingPairStep D g L j Y (0, H) = (0, nativeReceivingTransfer D g L j H) := by
  apply Prod.ext
  · simp [nativeReceivingPairStep]
  · have hmix : nativeReceivingMixed D g L j Y (0, H) =
        normalizedWeightInsertion
          (partialWick (nativeReceivingCovariance D g L j) (nativeReceivingWeight D g L j))
          (partialWick (nativeReceivingCovariance D g L j)
            (nativeReceivingWeight D g L j * substitute (rescaleEven (nativeDivisor D g j)⁻¹ H))) := by
      simp [nativeReceivingMixed, mixedLogInsertionLinear, LinearMap.prodMap_apply]
    simp only [nativeReceivingPairStep, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, Algebra.linearMap_apply,
      hmix, normalizedWeightInsertion_sub_scalar, nativeReceivingTransfer, nativeSourceTransfer,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply,
      nativeReceivingCovariance, nativeReceivingWeight, nativeStepRatio, nativeDivisor]

/-- Evolve only the components that carry the first label. The second
label's coefficient is supplied at every depth on the same ordinary history. -/
@[expose] noncomputable def nativeReceivingPairHistory (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (Y : ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X₀ H₀ : Alg (irDim (packet7InitialRadius D) L)) :
    ℕ → Alg (irDim (packet7InitialRadius D) L) × Alg (irDim (packet7InitialRadius D) L)
  | 0 => (X₀, H₀)
  | j + 1 => nativeReceivingPairStep D g L j (Y j)
      (nativeReceivingPairHistory D g L Y X₀ H₀ j)

/-- The signed finite-volume shell scalar is indexed by the first label's
initial remainder or one of its local births, the proof of Proposition 5.50 [`thm:sharp-source-flow`]. The
initial remainder contains the full joint exterior input `H₀`. The
local probe and the unit in this identity are in the same field units. -/
theorem nativeReceivingMixed_scalar_eq_signed_columns (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (Y : ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X₀ H₀ : Alg (irDim (packet7InitialRadius D) L))
    (probe : ℕ → Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ)
    (unit : ℕ → Alg (irDim (packet7InitialRadius D) L)) (j : ℕ) :
    let X := nativeReceivingPairHistory D g L Y X₀ H₀
    let T := fun t => nativeReceivingPairStep D g L t (Y t)
    let read := fun t => (probe t).comp (LinearMap.fst ℂ _ _)
    let u := fun t => (unit t, 0)
    let q := fun t => probe t (X t).1
    let R := trimSourceTransfer T read u
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (Y j))
    emit (X j) =
      emit (sourceRemainderEvolution R 0 j ((X₀, H₀) - q 0 • u 0)) +
        ∑ t ∈ range (j + 1), q t * emit (if t = j then u j else
          sourceRemainderEvolution R (t + 1) j (R t (u t))) := by
  intro X T read u q R emit
  have hstep (t : ℕ) : X (t + 1) = T t (X t) := rfl
  have h := congrArg emit (source_eq_signed_birth_rows T read u X hstep j)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
  change emit (X j) =
    (emit (sourceRemainderEvolution R 0 j ((X₀, H₀) - q 0 • u 0)) +
      ∑ t ∈ range j, q t * emit (sourceRemainderEvolution R (t + 1) j (R t (u t)))) +
    q j * emit (u j) at h
  rw [sum_range_succ, ite_eq_left rfl, ← add_assoc]
  have heq : (∑ t ∈ range j, q t * emit (if t = j then u j else
      sourceRemainderEvolution R (t + 1) j (R t (u t)))) =
      ∑ t ∈ range j, q t * emit (sourceRemainderEvolution R (t + 1) j (R t (u t))) := by
    apply sum_congr rfl
    intro t ht
    rw [ite_eq_right (Nat.ne_of_lt (mem_range.mp ht))]
  rw [heq]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
