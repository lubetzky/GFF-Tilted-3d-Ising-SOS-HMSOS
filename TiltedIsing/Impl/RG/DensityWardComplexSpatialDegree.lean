-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.DensityWardComplexMergerDegree
public import TiltedIsing.Impl.RG.WardSpatialDecay
import all TiltedIsing.Impl.RG.WardSpatialDecay
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

@[expose] public section
open Filter MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Packet7R1
namespace TiltedIsing.Impl.RG.Weak51.WardMerger
noncomputable section

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
variable {m : ℕ} [NeZero m] [Fact (0 < (packet7InitialRadius D / 2)*L)]

/-- Activity and complex density normalization of the restored UV insertion. -/
def complexWardWordFactor (ω : Fin m → ℤˣ) (r : ℕ) : ℂ :=
  let s := packet7InitialRadius D / 2
  let T := s*L
  let P := packet7C3Parameters D
  let A i := (s : ℂ) * (L : ℂ)^2 /
    ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity D g (ω i))
  ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (m.factorial : ℂ)

variable (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)

omit [NeZero m] in
private theorem complexPinnedWord_off (r : ℕ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (h : ¬ (2 ≤ u.card ∧ Even u.card)) :
    complexPinnedWord D g L hL hs top M ω S a r u = 0 := by
  unfold complexPinnedWord
  split
  · rename_i hu
    have ho : Odd u.card := Nat.not_even_iff_odd.mp fun he => by
      obtain ⟨k,hk⟩ := he
      exact h ⟨by omega, k, hk⟩
    have hz {b : ℕ} (T : ℝ) [Fact (0 < T)] :
        referenceUV_restoreCoefficient T (0 : VectorMeasure (Slots b m) ℂ) = 0 := by
      have : IsFiniteMeasure (0 : VectorMeasure (Slots b m) ℂ).variation := by
        rw [VectorMeasure.variation_zero]
        infer_instance
      simpa using referenceUV_restoreCoefficient_smul T (0 : ℂ) (0 : VectorMeasure (Slots b m) ℂ)
    simp only [nativeUVC3TopCoefficient_eq_zero_of_odd ho, hz, VectorMeasure.integral_zero_vectorMeasure,
      Finset.sum_const_zero, mul_zero]
  · rfl

/-- Integrate the complex position-word price against the restored UV measure. -/
theorem complexPinnedWord_degree_le_of_pointWord (r f : ℕ) (G Z B P K : ℝ≥0∞) (κ ε : ℝ)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) (E : Field D L →ₗ[ℂ] ℂ) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    ‖complexWardWordFactor D g L ω r‖ₑ * P ≤ B * (G^r * Z^m) →
    (∀ x : Slots f m, (∫⁻ b : ReferenceUVSquareTorus T,
      ‖profileProduct T J (referenceUV_restoreLift T (b,x))‖ₑ) ≤ P) →
    (2 ≤ f ∧ Even f → ∀ β : Fin f → Bool × Bool, ∀ y : Slots f m,
      ‖E (pointWord D L β y)‖ₑ ≤
        K * ENNReal.ofReal (ε⁻¹^f) * referenceUV_torusSteinerWeight T κ y) →
    ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      complexPinnedWord D g L hL hs top M ω S a r u * E (basis _ u)‖ₑ ≤
        (B * K) * (G^r * Z^m * W r m f) := by
  intro s T J W hB hP hE
  let U := (Finset.univ : Finset (Finset (Fin (4 * irDim (packet7InitialRadius D) L)))).filter
    (fun u => u.card = f)
  by_cases hf : 2 ≤ f ∧ Even f
  · let χ i := decide (ω i = 1)
    let j : Fin f ⊕ Fin m := .inl ⟨0,by omega⟩
    let μ (β : Fin f → Bool × Bool) := nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r χ β j
    let C := complexWardWordFactor D g L ω r
    let F (β : Fin f → Bool × Bool) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :=
      ∫ᵛ y, profileProduct T J y * (basis _).coord u (pointWord D L β y)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ β)]
    have he (u) (hu : u ∈ U) : complexPinnedWord D g L hL hs top M ω S a r u * E (basis _ u) =
        C * ∑ β, E (basis _ u) * F β u := by
      have h := (Finset.mem_filter.mp hu).2
      subst f
      rw [complexPinnedWord, dite_eq_left (by omega : 0 < u.card), mul_comm _ (E _), mul_left_comm,
        ← Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum, Finset.sum_comm, enorm_mul]
    let V (c : Fin m → Bool) (β : Fin f → Bool × Bool) :=
      ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂
        (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r c β j).variation
    let R := ENNReal.ofReal (ε⁻¹^f)
    have hsum : ‖∑ β, ∑ u ∈ U, E (basis _ u) * F β u‖ₑ ≤ P * (K * R) * ∑ c, ∑ β, V c β := by
      refine (enorm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul' le_rfl
        (Finset.single_le_sum (f := fun c => ∑ β, V c β) (fun _ _ => zero_le) (Finset.mem_univ χ)))
      rw [Finset.mul_sum]
      obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
      apply Finset.sum_le_sum
      intro β _
      have : Nonempty (Fin (r+m)) := ⟨⟨0, by have := NeZero.pos m; omega⟩⟩
      have : IsFiniteMeasure (μ β).variation :=
        topCoefficient_finiteVariation T (mul_pos hs hL) s hs
          (H T (mul_pos hs hL) hside).continuous top 0 M χ β j
      exact color_le D L β (μ β) J (fun i => packet7C3WardSpatialProfile_continuous _ _ _)
        κ (K*R) P E hP (hE hf β)
    have hp : (finSumFinEquiv.symm (⟨0,by omega⟩ : Fin (f+m)) : Fin f ⊕ Fin m) = j := by
      apply finSumFinEquiv.injective
      exact (finSumFinEquiv.apply_symm_apply _).trans (Fin.ext rfl)
    have hw : W r m f = R * ∑ c, ∑ β, V c β := by
      unfold W nativeUVC3TopSteinerInputMass
      rw [dite_eq_left hf]
      simp only [hp]
      rfl
    rw [hw]
    refine (mul_le_mul' le_rfl hsum).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_mul' (mul_le_mul' hB le_rfl) le_rfl).trans_eq (by ac_rfl)
  · rw [Finset.sum_eq_zero (fun u hu => ?_), enorm_zero]
    · exact zero_le
    · rw [complexPinnedWord_off D g L hL hs top M ω S a r u (by rw [(Finset.mem_filter.mp hu).2]; exact hf),
        zero_mul]

/-- The signed complex coefficients inherit the spatial price in every degree. -/
theorem complexDegreeControl_of_pointWord
    (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)
    (R : ℕ → Field D L → ℝ≥0∞ → Prop) (r f : ℕ) (G Z B P : ℝ≥0∞) (κ ε : ℝ)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    ‖complexWardWordFactor D g L ω r‖ₑ * P ≤ B * (G^r * Z^m) →
    (∀ x : Slots f m, (∫⁻ b : ReferenceUVSquareTorus T,
      ‖profileProduct T J (referenceUV_restoreLift T (b,x))‖ₑ) ≤ P) →
    (2 ≤ f ∧ Even f → ∀ β : Fin f → Bool × Bool, ∀ y : Slots f m,
      R 0 (pointWord D L β y) (ENNReal.ofReal (ε⁻¹^f) * referenceUV_torusSteinerWeight T κ y)) →
    DegreeControl D L R (complexPinnedWord D g L hL hs top M ω S a r) f
      (B * (G^r * Z^m * W r m f)) := by
  intro s T J W hB hP hr K E hE
  rw [← mul_assoc, mul_comm K B]
  apply complexPinnedWord_degree_le_of_pointWord D g L hL hs top M ω S a r f G Z B P K κ ε
    hside E hB hP
  intro hf β y
  rw [mul_assoc]
  exact hE _ _ (hr hf β y)

end
end TiltedIsing.Impl.RG.Weak51.WardMerger
