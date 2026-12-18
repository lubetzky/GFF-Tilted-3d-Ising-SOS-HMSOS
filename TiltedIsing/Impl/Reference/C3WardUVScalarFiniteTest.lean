-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarCharacter
import all TiltedIsing.Impl.Reference.C3WardUVScalar
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import Mathlib.Tactic

/-! # Finite weighted two-profile tests of the smoothed C.3 scalar -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Pairing two finite Fourier profiles against a restored scalar reduces
to one signed Fourier pairing for each conserved momentum pair. -/
theorem packet7C3WardRestoredScalar_finiteFourierPair
    (L : ℝ) [Fact (0 < L)] (S₁ S₂ : Finset (ℤ × ℤ)) (a₁ a₂ : (ℤ × ℤ) → ℂ)
    (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := referenceUV_toSquareTorus L
    let J₁ := packet7C3WardSpatialProfile L S₁ a₁
    let J₂ := packet7C3WardSpatialProfile L S₂ a₂
    let D := referenceUV_torusScalarDisplacement L
    (∫ᵛ x, J₁ (Q (x (.inr 0))) * J₂ (Q (x (.inr 1)))
      ∂[B; referenceUV_restoreCoefficient L μ]) =
      ∑ p ∈ S₁, ∑ q ∈ S₂, (a₁ p * a₂ q) *
        (if p+q = 0 then (L : ℂ)^2 * (∫ᵛ z, referenceUV_densityPhase L (-q) z
          ∂[B; μ.map D]) else 0) := by
  intro B Q J₁ J₂ D
  let ν := referenceUV_restoreCoefficient L μ
  let F (p q : ℤ × ℤ) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
    referenceUV_densityPhase L (-p) (Q (x (.inr 0))) *
    referenceUV_densityPhase L (-q) (Q (x (.inr 1)))
  have finiteRestored : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L μ)
  have hF (p q : ℤ × ℤ) : ν.Integrable (F p q) := by
    have hm (k : ℤ × ℤ) (i : Fin 0 ⊕ Fin 2) :
        Measurable (fun x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ => referenceUV_densityPhase L (-k) (Q (x i))) :=
      (continuous_densityPhase L (-k)).measurable.comp
        ((referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i))
    exact Integrable.of_bound ((hm p (.inr 0)).mul (hm q (.inr 1))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simp only [F, norm_mul, densityPhase_norm, mul_one, le_refl])
  have hExpand (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      J₁ (Q (x (.inr 0))) * J₂ (Q (x (.inr 1))) =
        ∑ p ∈ S₁, ∑ q ∈ S₂, (a₁ p * a₂ q) * F p q x := by
    simp only [J₁, J₂, packet7C3WardSpatialProfile]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold F
    rw [mul_mul_mul_comm]
  simp_rw [hExpand]
  rw [VectorMeasure.integral_finsetSum (B := B) (f := fun p x =>
    ∑ q ∈ S₂, (a₁ p * a₂ q) * F p q x) S₁ (fun p _ =>
    VectorMeasure.Integrable.fun_finsetSum _ (fun q _ => (hF p q).const_mul _))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [VectorMeasure.integral_finsetSum (B := B) (f := fun q x => (a₁ p * a₂ q) * F p q x)
    S₂ (fun q _ => (hF p q).const_mul _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [referenceTorus_vectorIntegral_const_mul]
  exact congrArg ((a₁ p * a₂ q) * ·) (packet7C3WardRestoredScalar_characterPair L p q μ)

/-- The actual coupling-order scalar for two independently tested
finite Fourier profiles is read from the smoothed quadratic measure.
No spatial contact is removed in either test. -/
theorem packet7C3WardUVOrder_empty_finiteFourierPair
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin 2 → ℤˣ) (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (ha : ∀ i k, k ∉ S i → a i k = 0) (r : ℕ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let v := nativeUVTorusPotential T s hT hs
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
    Continuous v → (∀ z, v (-z) = v z) →
    packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r ω a ∅ =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (2 : ℂ) *
        ∑ p ∈ S 0, ∑ q ∈ S 1, (a 0 p * a 1 q) *
          (if p+q = 0 then (T : ℂ)^2 *
            ((∫ᵛ y, referenceUV_densityPhase T (-q) (referenceUV_toSquareTorus T y)
              ∂[ContinuousLinearMap.mul ℝ ℂ;
                nativeUVC3TopSmoothed T s hT hs top M r (fun i => decide (ω i = 1))]) /
                gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) T (-q))
          else 0) := by
  intro s P T hT v A hv hev
  let c := packet7InitialRadius G
  let u : Finset (Fin (4*irDim c L)) := ∅
  let j : Fin u.card ⊕ Fin 2 := .inr 1
  let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let χ (i : Fin 2) : Bool := decide (ω i = 1)
  let J (i : Fin 2) := packet7C3WardSpatialProfile T (S i) (a i)
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
    J 0 (referenceUV_toSquareTorus T (x (.inr 0))) * J 1 (referenceUV_toSquareTorus T (x (.inr 1)))
  let vertices : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have hRead := packet7C3WardUVOrder_eq_restoredPairings (q := 2) (r := r)
    G g L hL k hs hk top M hM htop ω S a ha u j hv hev
  change packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r ω a ∅ =
    ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (Nat.factorial 2 : ℂ) *
      ∑ β : Fin 0 → Bool × Bool, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M χ β (.inr 1)] at hRead
  have hF (β : Fin 0 → Bool × Bool) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      packet7C3WardRetainedTest c L T d u β J x = F x := by
    unfold packet7C3WardRetainedTest
    change (∏ i, J i (referenceUV_toSquareTorus T (x (.inr i)))) *
      (basis (irDim c L)).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0
        (fun i => packet7C3RetainedPositionProbe c L T d (β i) (x (.inl i)))) = _
    rw [ExteriorAlgebra.ιMulti_zero_apply, show (basis (irDim c L)).coord ∅ 1 = 1 from scalarPart_one,
      mul_one, Fin.prod_univ_two]
  let U := nativeUVC3TopCoefficient T s hT hs top 0 M r χ Fin.elim0 (.inr 1)
  let finiteU : IsFiniteMeasure U.variation :=
    topCoefficient_finiteVariation T hT s hs hv top 0 M χ Fin.elim0 (.inr 1)
  have hSingle (β : Fin 0 → Bool × Bool) : β = Fin.elim0 := Subsingleton.elim _ _
  rw [hRead]
  simp only [hF, Fintype.sum_unique, hSingle, show (Nat.factorial 2 : ℂ) = 2 by norm_num]
  have hRestore := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
    T hT s hs hv top 0 M χ Fin.elim0 (.inr 1)
  simp only [Nat.cast_zero] at hRestore
  rw [hRestore]
  change ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * 2 *
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = _
  rw [show (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = _ from
    packet7C3WardRestoredScalar_finiteFourierPair T (S 0) (S 1) (a 0) (a 1) U]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [packet7C3WardUVScalar_fourier_eq_smoothed_div T s hT hs top M r χ hv]

end TiltedIsing.Impl.Reference
