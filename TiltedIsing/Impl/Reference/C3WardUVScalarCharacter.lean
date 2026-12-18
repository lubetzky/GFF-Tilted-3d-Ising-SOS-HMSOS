-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalar
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import all TiltedIsing.Impl.Reference.C3WardUVScalar
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import Mathlib.Tactic

/-! # Fourier characters of the restored C.3 scalar coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem densityPhase_neg_argument (L : ℝ) (p : ℤ × ℤ) (x : ReferenceUVSquareTorus L) :
    referenceUV_densityPhase L (-p) x = referenceUV_densityPhase L p (-x) := by
  simp only [referenceUV_densityPhase, Prod.fst_neg, Prod.snd_neg, neg_neg, fourier_apply,
    zsmul_neg, neg_zsmul, neg_neg]

/-- With zero fermion slots the restored common translation imposes
conservation of the two tested momenta. The surviving phase tests the
second position minus the first, with one factor of the torus area. -/
theorem packet7C3WardRestoredScalar_characterPair
    (L : ℝ) [Fact (0 < L)] (p q : ℤ × ℤ)
    (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := referenceUV_toSquareTorus L
    let P := referenceUV_densityPhase L
    (∫ᵛ x, P (-p) (Q (x (.inr 0))) * P (-q) (Q (x (.inr 1)))
      ∂[B; referenceUV_restoreCoefficient L μ]) =
      if p+q = 0 then (L : ℂ)^2 * (∫ᵛ z, P (-q) z
        ∂[B; μ.map (referenceUV_torusScalarDisplacement L)]) else 0 := by
  intro B Q P
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := P (-p) (Q (x (.inr 0))) * P (-q) (Q (x (.inr 1)))
  have hF : Measurable F := by
    exact ((continuous_densityPhase L (-p)).measurable.comp
      ((referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _))).mul
      ((continuous_densityPhase L (-q)).measurable.comp
        ((referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)))
  have hFn (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
    simp only [F, P, norm_mul, densityPhase_norm, mul_one, le_refl]
  change (∫ᵛ x, F x ∂[B; referenceUV_restoreCoefficient L μ]) = _
  rw [referenceUV_restoreCoefficient_complexPair L μ F hF 1 hFn]
  have hre (a : ReferenceUVSquareTorus L) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      F (referenceUV_restoreLift L (a,x)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x)) =
        F x * P (-(p+q)) a := by
    simp only [F, referenceUV_liftSign, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Q, referenceUV_restoreLift, referenceUV_squareCellLift_quotient, P, densityPhase_add]
    rw [mul_mul_mul_comm, densityPhase_indexAdd, ← neg_add]
  have hInner (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      (∫ a : ReferenceUVSquareTorus L, F (referenceUV_restoreLift L (a,x)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x))) =
        F x * (if p+q = 0 then (L : ℂ)^2 else 0) := by
    simp_rw [hre]
    rw [integral_const_mul]
    dsimp only [P]
    rw [referenceUV_densityPhase_integral]
    simp only [neg_eq_zero]
  simp_rw [hInner]
  split_ifs with hpq
  · have hp : -p = q := by
      have h := congrArg (fun z : ℤ × ℤ => -p + z) hpq
      simpa only [← add_assoc, neg_add_cancel, zero_add, add_zero] using h.symm
    let D := referenceUV_torusScalarDisplacement L
    have hD : Measurable D := referenceUV_torusScalarDisplacement_measurable L
    have hP : Measurable (P (-q)) := (continuous_densityPhase L (-q)).measurable
    have hI : μ.Integrable (P (-q) ∘ D) := Integrable.of_bound (hP.comp hD).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (densityPhase_norm L (-q) (D x)).le)
    rw [VectorMeasure.integral_map hD hP.aestronglyMeasurable hI]
    simp_rw [show ∀ x, F x * (L : ℂ)^2 = (L : ℂ)^2 * (P (-q) ∘ D) x from by
      intro x
      rw [mul_comm (F x)]
      congr 1
      change P (-p) (Q (x (.inr 0))) * P (-q) (Q (x (.inr 1))) =
        P (-q) (Q (x (.inr 1)) - Q (x (.inr 0)))
      rw [hp, sub_eq_add_neg]
      dsimp only [P]
      rw [densityPhase_add, mul_comm (referenceUV_densityPhase L (-q) (Q (x (.inr 1)))),
        ← densityPhase_neg_argument, neg_neg]]
    rw [referenceTorus_vectorIntegral_const_mul]
    rfl
  · simp only [mul_zero, VectorMeasure.integral_zero]

/-- The scalar coefficient of the actual separately labelled finite
cumulant, tested on a pair of modes, is recovered from the smoothed UV
measure. The source normalization and the Haar area arise from the
selected C.3 readout at the transported period. -/
theorem packet7C3WardUVOrder_empty_characterPair
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin 2 → ℤˣ) (p : Fin 2 → ℤ × ℤ) (r : ℕ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let v := nativeUVTorusPotential T s hT hs
    let a (i : Fin 2) (n : ℤ × ℤ) : ℂ := if n = p i then 1 else 0
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
    Continuous v → (∀ z, v (-z) = v z) →
    packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r ω a ∅ =
      if p 0 + p 1 = 0 then
        ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (2 : ℂ) * (T : ℂ)^2 *
          ((∫ᵛ y, referenceUV_densityPhase T (-p 1) (referenceUV_toSquareTorus T y)
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              nativeUVC3TopSmoothed T s hT hs top M r (fun i => decide (ω i = 1))]) /
              gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) T (-p 1))
      else 0 := by
  intro s P T hT v a A hv hev
  let c := packet7InitialRadius G
  let u : Finset (Fin (4*irDim c L)) := ∅
  let j : Fin u.card ⊕ Fin 2 := .inr 1
  let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let χ (i : Fin 2) : Bool := decide (ω i = 1)
  let S (i : Fin 2) : Finset (ℤ × ℤ) := {p i}
  let J (i : Fin 2) := packet7C3WardSpatialProfile T (S i) (a i)
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
    referenceUV_densityPhase T (-p 0) (referenceUV_toSquareTorus T (x (.inr 0))) *
    referenceUV_densityPhase T (-p 1) (referenceUV_toSquareTorus T (x (.inr 1)))
  let vertices : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have ha (i : Fin 2) (n : ℤ × ℤ) (hn : n ∉ S i) : a i n = 0 := by
    rw [show a i n = (if n = p i then 1 else 0) from rfl, ite_eq_right]
    exact fun he => hn (Finset.mem_singleton.mpr he)
  have hRead := packet7C3WardUVOrder_eq_restoredPairings (q := 2) (r := r)
    G g L hL k hs hk top M hM htop ω S a ha u j hv hev
  change packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r ω a ∅ =
    ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (Nat.factorial 2 : ℂ) *
      ∑ β : Fin 0 → Bool × Bool, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M χ β (.inr 1)] at hRead
  have hJ (i : Fin 2) (x : ReferenceUVSquareTorus T) :
      J i x = referenceUV_densityPhase T (-p i) x := by
    simp [J, packet7C3WardSpatialProfile, S, a]
  have hF (β : Fin 0 → Bool × Bool) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      packet7C3WardRetainedTest c L T d u β J x = F x := by
    unfold packet7C3WardRetainedTest
    change (∏ i, J i (referenceUV_toSquareTorus T (x (.inr i)))) *
      (basis (irDim c L)).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0
        (fun i => packet7C3RetainedPositionProbe c L T d (β i) (x (.inl i)))) = _
    rw [ExteriorAlgebra.ιMulti_zero_apply, show (basis (irDim c L)).coord ∅ 1 = 1 from scalarPart_one,
      mul_one, Fin.prod_univ_two, hJ, hJ]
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
    packet7C3WardRestoredScalar_characterPair T (p 0) (p 1) U]
  split_ifs
  · rw [packet7C3WardUVScalar_fourier_eq_smoothed_div T s hT hs top M r χ hv]
    exact (mul_assoc _ _ _).symm
  · rw [mul_zero]

end TiltedIsing.Impl.Reference
