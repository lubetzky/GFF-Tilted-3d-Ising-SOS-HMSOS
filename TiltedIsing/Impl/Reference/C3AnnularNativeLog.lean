-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularPinning
public import TiltedIsing.Impl.Reference.C3AnnularSpatialCumulant
public import TiltedIsing.Impl.Reference.C3AnnularLogPolarization
public import TiltedIsing.Impl.Reference.C3AnnularLogResummation
import Mathlib.Tactic

/-! # The finite native partition with two distinct point marks -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem parityMap_exteriorMap_apply {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (J : A →ₗ[ℂ] B) (U : ExteriorAlgebra ℂ A) :
    parityMap B (ExteriorAlgebra.map J U) = ExteriorAlgebra.map J (parityMap A U) := by
  change ((parityMap B).comp (ExteriorAlgebra.map J)) U =
    ((ExteriorAlgebra.map J).comp (parityMap A)) U
  simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
    LinearMap.id_comp, LinearMap.comp_id]

private theorem parityMap_nativePhiMode {b L : ℝ} (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    parityMap (Gen (irDim b L)) (phiMode b L p n w) = -phiMode b L p n w := by
  unfold phiMode
  split_ifs
  · simp [phi, gen, parityMap, ExteriorAlgebra.map_apply_ι]
  · simp

private theorem parityMap_nativeVertex (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) :
    let V := gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N
    parityMap _ V = V := by
  intro V
  let b := gmt20NativeUVRadius N
  let U (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) : Alg (irDim b L) :=
    if packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n = 0 then 0 else phiMode b L p n w
  have h (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) : parityMap _ (U p n w) = -U p n w := by
    unfold U
    split_ifs
    · simp
    · exact parityMap_nativePhiMode p n w
  let p (a d k : ℤ × ℤ) :=
    packet7Gaussian.fourier (adaptedMode L a - adaptedMode L d) •
      (U true a 1 * U false d 1 * U true k (-1) * U false (a-d+k) (-1))
  have hp (a d k : ℤ × ℤ) : parityMap _ (p a d k) = p a d k := by
    simp only [p, map_smul, map_mul, h, mul_neg, neg_mul, neg_neg]
  have hV : V = ((g : ℂ) / (L : ℂ)^6) •
      ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L, p a d k := rfl
  change parityMap (Gen (irDim b L)) V = V
  rw [hV]
  simp only [map_smul, map_sum]
  refine congrArg (((g : ℂ) / (L : ℂ)^6) • ·) ?_
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => hp a d k

private theorem parityMap_pointField (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (p : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    parityMap _ (packet7C3PointField G L N p w x) = -packet7C3PointField G L N p w x := by
  simp only [packet7C3PointField, map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  apply congrArg (((L : ℂ)^2)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro n _
  split_ifs
  · simp
  · rw [map_smul, parityMap_nativePhiMode, smul_neg]

/-- The ordinary insertion and the two point densities used in the native
UV weight, indexed by the coupling and two independent source variables. -/
@[expose] noncomputable def packet7C3UVMarkedInsertions (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) :
    Option (Fin 2) → Alg (irDim (gmt20NativeUVRadius N) L)
  | none => gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N
  | some i => packet7C3PointField G L N true w (![x,0] i) *
      packet7C3PointField G L N false w (![x,0] i)

private theorem parityMap_markedInsertion (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) (i : Option (Fin 2)) :
    let U := packet7C3UVMarkedInsertions G g L N w x i
    parityMap _ U = U := by
  cases i with
  | none => exact parityMap_nativeVertex G g L N
  | some i =>
    simp only [packet7C3UVMarkedInsertions, map_mul, parityMap_pointField, neg_mul_neg]

private theorem restore_markedInsertion (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) (i : Option (Fin 2)) :
    let m := irDim (gmt20NativeUVRadius N) L
    let U := packet7C3UVMarkedInsertions G g L N w x i
    ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (gmt20NativeUVBareColourMap m U) = U := by
  cases i with
  | none => exact packet7C3_restore_uvVertex G g L N
  | some i =>
    simp only [packet7C3UVMarkedInsertions, map_mul]
    rw [packet7C3_restore_pointField, packet7C3_restore_pointField]

/-- The actual native insertions expressed in the commutative even
black-white algebra before the addition of the Gaussian field. -/
@[expose] noncomputable def packet7C3UVMarkedEvenInsertions (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) :
    Option (Fin 2) → Algebra.even (irDim (gmt20NativeUVRadius N) L) := fun i =>
  ⟨gmt20NativeUVBareColourMap _ (packet7C3UVMarkedInsertions G g L N w x i), by
    change GrassmannEven (gmt20NativeUVBareColourMap _ (packet7C3UVMarkedInsertions G g L N w x i))
    rw [grassmannEven_iff_parityMap]
    unfold gmt20NativeUVBareColourMap
    rw [parityMap_exteriorMap_apply, parityMap_markedInsertion]⟩

/-- Embed a bare even polynomial into the native split generators. -/
@[expose] noncomputable def packet7C3UVMarkedSplit (m : ℕ) :
    Algebra.even m →ₐ[ℂ] GaussianExternalAlgebra m m :=
  splitAlg.comp (substitute.comp ((ExteriorAlgebra.map (gmt20NativeUVExternalGen m)).comp
    (Algebra.even m).val))

/-- Field addition and the native splitting preserve even parity. -/
theorem packet7C3_parityMap_markedSplit (m : ℕ) (U : Algebra.even m) :
    parityMap _ (packet7C3UVMarkedSplit m U) = packet7C3UVMarkedSplit m U := by
  simp only [packet7C3UVMarkedSplit, AlgHom.comp_apply, splitAlg, substitute,
    parityMap_exteriorMap_apply]
  have h : parityMap (GeneratorSpace m) (U : Algebra m) = U :=
    (grassmannEven_iff_parityMap _).mp U.property
  exact congrArg (fun T => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) T))) h

private theorem markedSplit_evenInsertions (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) (i : Option (Fin 2)) :
    packet7C3UVMarkedSplit _ (packet7C3UVMarkedEvenInsertions G g L N w x i) =
      splitAlg (substitute (packet7C3UVMarkedInsertions G g L N w x i)) := by
  simp only [packet7C3UVMarkedSplit, packet7C3UVMarkedEvenInsertions, AlgHom.comp_apply]
  exact congrArg (fun U => splitAlg (substitute U)) (restore_markedInsertion G g L N w x i)

/-- The native formal UV partition series on the exterior carrier that
survives the diagonal Wick integration, before the momentum restriction. -/
@[expose] noncomputable def packet7C3UVMarkedPartition (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) :
    MvPowerSeries (Option (Fin 2)) (Algebra.even (irDim (gmt20NativeUVRadius N) L)) :=
  let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) L N
  referenceUV_exponentialPartition
    (packet7C3EvenExpectation (Matrix.diagonal C) (packet7C3UVMarkedSplit _) (packet7C3_parityMap_markedSplit _))
    (packet7C3UVMarkedEvenInsertions G g L N w x)

/-- The mixed coefficient of the native formal UV logarithm is the actual
signed two-mark cumulant on the very same bare interaction and point fields.
The two separate labels remove the source factorial and leave `1/r!`. -/
theorem packet7C3UVMarkedPartition_twoMarks_eq_cumulant (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) (r : ℕ) :
    let Z := packet7C3UVMarkedPartition G g L N w x
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) 1 + Finsupp.single (some 1) 1
    let U := packet7C3UVMarkedInsertions G g L N w x
    let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) L N
    (coeff a (referenceUV_formalSourceLog Z)).val =
      (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i : Fin (r+2) => splitAlg (substitute
          (Fin.addCases (fun _ : Fin r => U none) (fun j : Fin 2 => U (some j)) i))) := by
  intro Z a U C
  let X := packet7C3UVMarkedEvenInsertions G g L N w x
  have h := packet7C3_exponentialPartition_log_twoMarks_eq_cumulant (Matrix.diagonal C)
    (packet7C3UVMarkedSplit _) (packet7C3_parityMap_markedSplit _) X r
  dsimp only at h
  refine h.trans (congrArg ((r.factorial : ℂ)⁻¹ • ·) ?_)
  apply congrArg (gaussianCovarianceJointCumulant (Matrix.diagonal C))
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Fin.addCases_left, X, U, markedSplit_evenInsertions]
  · intro j
    simp only [Fin.addCases_right, X, U, markedSplit_evenInsertions]

end TiltedIsing.Impl.Reference
