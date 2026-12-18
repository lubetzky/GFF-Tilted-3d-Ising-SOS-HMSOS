-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import all TiltedIsing.Impl.Reference.FreeInsertion
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # Haar restoration of the exact finite centered source -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The ordered native source word before integrating its common
translation. The phase of the common translation is periodic because
the two fields have opposite antiperiodic momenta. -/
@[expose] noncomputable def nativeCenteredRootHaarWord (c L : ℝ) (w : ℤˣ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (y : ReferenceUVSquareTorus L) : Alg (irDim c L) :=
  (((L : ℂ)^2)⁻¹)^2 • ∑ n ∈ irModes c L, ∑ k ∈ irModes c L,
    (sourceBilinearPhase (adaptedMode L n) (adaptedMode L k) x *
      referenceUV_densityPhase L (k-n) y) • (phiMode c L true n w * phiMode c L false k w)

/-- On a lift, the common translation acts on the two original source
positions with their native signs. The field order is plus then minus. -/
theorem nativeCenteredRootHaarWord_lift (c L : ℝ) (w : ℤˣ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ × ℝ) :
    nativeCenteredRootHaarWord c L w x (referenceUV_toSquareTorus L u) =
      (((L : ℂ)^2)⁻¹)^2 • ∑ n ∈ irModes c L, ∑ k ∈ irModes c L,
        sourceBilinearPhase (adaptedMode L n) (adaptedMode L k) (x.1+u,x.2+u) •
          (phiMode c L true n w * phiMode c L false k w) := by
  unfold nativeCenteredRootHaarWord
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [referenceUV_densityPhase_toSquareTorus, sourceBilinearPhase, sourceBilinearPhase,
    referenceDensityTorusDifferencePhase, ← Complex.exp_add]
  congr 1
  simp only [adaptedMode, momentumPairing, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Int.cast_sub]
  push_cast
  ring

/-- Haar integration restores exactly the native zero-transfer bilinear
in its divided field units. The Haar area cancels one inverse-area
factor and all off-diagonal mesh modes integrate to zero. -/
theorem nativeCenteredRootHaarWord_integral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) [hL : Fact (0 < L)]
    (j : ℕ) (hd : nativeDivisor D g j ≠ 0) (x : (ℝ × ℝ) × (ℝ × ℝ))
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    (∫ y : ReferenceUVSquareTorus L, read (nativeCenteredRootHaarWord c L w x y)) =
      read (rescaleEven (nativeDivisor D g j)⁻¹
        (nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1))) := by
  classical
  intro c
  let d := nativeDivisor D g j
  let A := (L : ℂ)^2
  let S := irModes c L
  let m (n k : ℤ × ℤ) := phiMode c L true n w * phiMode c L false k w
  let p (n k : ℤ × ℤ) := sourceBilinearPhase (adaptedMode L n) (adaptedMode L k) x
  let f (n k : ℤ × ℤ) (y : ReferenceUVSquareTorus L) :=
    (p n k * read (m n k)) * referenceUV_densityPhase L (k-n) y
  have hF (n k : ℤ × ℤ) : Integrable (f n k) := by
    exact ((continuous_densityPhase L (k-n)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hword (y : ReferenceUVSquareTorus L) :
      read (nativeCenteredRootHaarWord c L w x y) = A⁻¹^2 * ∑ n ∈ S, ∑ k ∈ S, f n k y := by
    simp only [nativeCenteredRootHaarWord, map_smul, map_sum, smul_eq_mul, A, S, f, m, p]
    congr 1
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
  have hterm (n k : ℤ × ℤ) : (∫ y, f n k y) =
      if k = n then (p n k * read (m n k)) * A else 0 := by
    rw [show (fun y => f n k y) = (fun y => (p n k * read (m n k)) *
      referenceUV_densityPhase L (k-n) y) from rfl, integral_const_mul,
      referenceUV_densityPhase_integral]
    by_cases he : k = n <;> simp [sub_eq_zero, he, A]
  simp_rw [hword]
  rw [integral_const_mul, integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun k _ => hF n k))]
  simp_rw [integral_finsetSum _ (fun k _ => hF _ k), hterm]
  have hin (n : ℤ × ℤ) (hn : n ∈ S) :
      (∑ k ∈ S, if k = n then (p n k * read (m n k)) * A else 0) =
        (p n n * read (m n n)) * A := by simp [Finset.sum_ite_eq', hn]
  simp only [nativeReceivingBilinear, VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply',
    mul_one, map_smul, map_sum, smul_eq_mul]
  change _ = d * (A⁻¹ * ∑ n ∈ S, p n n * read (rescaleEven d⁻¹ (m n n)))
  have hscale (n : ℤ × ℤ) (hn : n ∈ S) :
      rescaleEven d⁻¹ (m n n) = d⁻¹ • m n n := by
    simp only [m, phiMode, dite_eq_left (show n ∈ irModes c L from hn), rescale_density_pair]
  have hL₂ : A ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.out.ne')
  calc
    _ = A⁻¹^2 * (∑ n ∈ S, p n n * read (m n n)) * A := by
      rw [mul_assoc, Finset.sum_mul]
      exact congrArg (A⁻¹^2 * ·) (Finset.sum_congr rfl hin)
    _ = A⁻¹ * ∑ n ∈ S, p n n * read (m n n) := by
      rw [mul_right_comm, pow_two, mul_assoc A⁻¹ A⁻¹, inv_mul_cancel₀ hL₂, mul_one]
    _ = _ := by
      rw [mul_left_comm d A⁻¹]
      apply congrArg (A⁻¹ * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hscale n hn, map_smul, smul_eq_mul]
      rw [mul_left_comm d (p n n), ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd, one_mul]

/-- The Haar representation uses the finite probe phase for the
subtracted contact and the same kinetic divisor as the native
rooted cumulant. -/
theorem nativeCenteredAtom_rootHaarPairing
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) [hL : Fact (0 < L)]
    (j : ℕ) (hd : nativeDivisor D g j ≠ 0)
    (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let p := adaptedMode L (0,0)
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    (∫ y : ReferenceUVSquareTorus L, read (nativeCenteredRootHaarWord c L w x y -
        sourceBilinearPhase p p x • nativeCenteredRootHaarWord c L w 0 y)) =
      read (rescaleEven (nativeDivisor D g j)⁻¹ V) := by
  intro c p X V
  have hI (a : (ℝ × ℝ) × (ℝ × ℝ)) :
      Integrable (fun y => read (nativeCenteredRootHaarWord c L w a y)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    simp only [nativeCenteredRootHaarWord, map_smul, map_sum, smul_eq_mul]
    refine continuous_const.mul (continuous_finsetSum _ fun n _ =>
      continuous_finsetSum _ fun k _ => ?_)
    exact (continuous_const.mul (continuous_densityPhase L (k-n))).mul continuous_const
  simp only [map_sub, map_smul, smul_eq_mul]
  rw [integral_sub (hI x) ((hI 0).const_mul _), integral_const_mul]
  rw [nativeCenteredRootHaarWord_integral D g w L j hd x read,
    nativeCenteredRootHaarWord_integral D g w L j hd 0 read,
    nativeReceivingBilinear_contact]
  have hp : nativeOutgoingProbe D g w L j X = sourceBilinearPhase p p x := by
    rw [nativeOutgoingProbe_nativeReceivingBilinear D g w hL.out j hn hd]
    simp only [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one, p]
  simp only [V, hp, map_sub, map_smul, smul_eq_mul, X]

end TiltedIsing.Impl.Reference.Packet7R1
