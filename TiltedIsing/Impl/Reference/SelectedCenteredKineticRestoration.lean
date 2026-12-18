-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticPairing
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import TiltedIsing.Impl.RG.ReferenceDensityTorusFourierIntegration
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Restoring the quadratic counterterm on the retained field carrier -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private abbrev Positions := (Fin 2 ⊕ Fin 0) → ℝ × ℝ

private noncomputable def negativePhase (T : ℝ) (n : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (referenceDensityTorusRawFourierPhase T n x)

private theorem negativePhase_eq (T : ℝ) (n : ℤ × ℤ) (x : ℝ × ℝ) :
    negativePhase T n x = twoPointFourierPhase (adaptedMode T n) (-x) := by
  unfold negativePhase referenceDensityTorusRawFourierPhase twoPointFourierPhase dot
  change Complex.exp (-Complex.I * (dot (adaptedMode T n) x : ℂ)) = _
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  congr 1
  push_cast
  ring

private theorem norm_negativePhase (T : ℝ) (n : ℤ × ℤ) (x : ℝ × ℝ) :
    ‖negativePhase T n x‖ = 1 := by
  rw [negativePhase_eq]
  simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem negativePhase_continuous (T : ℝ) (n : ℤ × ℤ) :
    Continuous (negativePhase T n) := by
  rw [show negativePhase T n = _ from funext (negativePhase_eq T n)]
  unfold twoPointFourierPhase dot
  fun_prop

private theorem negativePhase_add (T : ℝ) (n : ℤ × ℤ) (x y : ℝ × ℝ) :
    negativePhase T n (x+y) = negativePhase T n x * negativePhase T n y := by
  simp only [negativePhase_eq, twoPointFourierPhase, ← Complex.exp_add, dot,
    Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
  congr 1
  push_cast
  ring

private theorem negativePhase_difference (T : ℝ) (n k : ℤ × ℤ) (x : ℝ × ℝ) :
    negativePhase T n x * negativePhase T k (-x) =
      referenceDensityTorusCharacter T (n-k) (referenceUV_toSquareTorus T x) := by
  rw [referenceDensityTorusCharacter_onLift, negativePhase_eq, negativePhase_eq, neg_neg,
    twoPointFourierPhase, twoPointFourierPhase, ← Complex.exp_add]
  unfold referenceDensityTorusDifferencePhase
  congr 1
  simp only [dot, adaptedMode, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem restoredKineticPhase_pair (T : ℝ) [Fact (0 < T)] (n k : ℤ × ℤ)
    (μ : VectorMeasure Positions ℂ) [IsFiniteMeasure μ.variation] :
    let D (x : Positions) := x (.inl 1) - x (.inl 0)
    let F (x : Positions) := negativePhase T n (x (.inl 0)) *
      negativePhase T k (-x (.inl 1))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) =
      if n = k then (T : ℂ)^2 * twoPointFourier (μ.map D) (adaptedMode T n) else 0 := by
  intro D F
  have hT : 0 < T := Fact.out
  have hF : Measurable F :=
    ((negativePhase_continuous T n).measurable.comp (measurable_pi_apply _)).mul
      ((negativePhase_continuous T k).measurable.comp ((measurable_pi_apply _).neg))
  have hnorm (x : Positions) : ‖F x‖ ≤ 1 := by
    simp [F, norm_negativePhase]
  let Q := referenceUV_squareCellLift T
  have hwrap (a : ReferenceUVSquareTorus T) (x : Positions) :
      F (referenceUV_restoreLift T (a,x)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages T (a,x)) =
      F x * referenceDensityTorusCharacter T (n-k) a := by
    let I := referenceUV_restoreLiftImages T (a,x)
    let S := fun i : Fin 2 ⊕ Fin 0 => referenceDensityTorusImageSign (I i)
    have hsign (i) : S i * S i = 1 := by
      unfold S referenceDensityTorusImageSign
      split_ifs <;> norm_num
    have hneg (y : ℝ × ℝ) (u : ℤ × ℤ) :
        -(y + referenceUV_imageDisplacement T u) =
          -y + (T * ((-u).1 : ℝ), T * ((-u).2 : ℝ)) := by
      ext <;> simp [referenceUV_imageDisplacement, mul_neg, add_comm]
    have symmSign (i) : referenceDensityTorusImageSign (-I i) = S i := by
      simp only [S, referenceDensityTorusImageSign, Prod.fst_neg, Prod.snd_neg, ← neg_add, even_neg]
    have e₁ : negativePhase T n (referenceUV_restoreLift T (a,x) (.inl 0)) =
        S (.inl 0) * negativePhase T n (x (.inl 0)) * negativePhase T n (Q a) := by
      rw [referenceUV_restoreLift_apply_eq_add_image, referenceUV_imageDisplacement, negativePhase,
        referenceTorus_rawPhase_add_image T hT]
      change S (.inl 0) * negativePhase T n (x (.inl 0) + Q a) = _
      rw [negativePhase_add, mul_assoc]
    have e₂ : negativePhase T k (-referenceUV_restoreLift T (a,x) (.inl 1)) =
        S (.inl 1) * negativePhase T k (-x (.inl 1)) * negativePhase T k (-Q a) := by
      rw [referenceUV_restoreLift_apply_eq_add_image, hneg, negativePhase,
        referenceTorus_rawPhase_add_image T hT, symmSign, neg_add]
      change S (.inl 1) * negativePhase T k (-x (.inl 1) + -Q a) = _
      rw [negativePhase_add, mul_assoc]
    have e₃ : negativePhase T n (Q a) * negativePhase T k (-Q a) =
        referenceDensityTorusCharacter T (n-k) a := by
      rw [negativePhase_difference, referenceUV_squareCellLift_quotient]
    dsimp only [F]
    rw [e₁, e₂, ← e₃, referenceUV_liftSign, Fin.prod_univ_two]
    change _ * (S (.inl 0) * S (.inl 1)) = _
    calc
      _ = (S (.inl 0) * S (.inl 0)) * (S (.inl 1) * S (.inl 1)) *
          (negativePhase T n (x (.inl 0)) * negativePhase T k (-x (.inl 1)) *
            (negativePhase T n (Q a) * negativePhase T k (-Q a))) := by ring
      _ = _ := by rw [hsign, hsign, one_mul, one_mul]
  rw [referenceUV_restoreCoefficient_complexPair T μ F hF 1 hnorm]
  simp_rw [hwrap, integral_const_mul, referenceDensityTorusCharacter_integral]
  simp only [sub_eq_zero]
  split_ifs with he
  · subst k
    have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hphase : Continuous (twoPointFourierPhase (adaptedMode T n)) := by
      unfold twoPointFourierPhase dot
      fun_prop
    have hloc (x : Positions) : F x =
        twoPointFourierPhase (adaptedMode T n) (D x) := by
      rw [show F x = negativePhase T n (x (.inl 0)) *
        negativePhase T n (-x (.inl 1)) from rfl, ← negativePhase_add, negativePhase_eq]
      rw [neg_add, neg_neg, add_comm]
      simp only [D, sub_eq_add_neg]
    let G := twoPointFourierPhase (adaptedMode T n) ∘ D
    have hG : μ.Integrable G := Integrable.of_bound (hphase.measurable.comp hD).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa only [G, Function.comp_apply, ← hloc x] using hnorm x)
    simp_rw [hloc, mul_comm _ ((T : ℂ)^2)]
    change (∫ᵛ x, (T : ℂ)^2 * G x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
    rw [referenceUV_pair_const_mul μ G hG, twoPointFourier,
      VectorMeasure.integral_map hD hphase.aestronglyMeasurable hG]
    rfl
  · simp

private theorem chiralityBit_eq_iff (v w : ℤˣ) :
    decide (v = 1) = decide (w = 1) ↔ v = w := by
  rcases Int.units_eq_one_or v with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;> decide

private theorem retainedKineticProbe_ι (c L T : ℝ) (a : ℂ)
    (w : ℤˣ) (b : Bool) (x : ℝ × ℝ) :
    ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a (decide (w = 1), b) x) =
      ∑ n : {n // n ∈ irModes c L},
        (((T : ℂ)^2)⁻¹ * negativePhase T n (if b then x else -x) *
          (if b then -a⁻¹ else a⁻¹)) • phi (!b) (irEquiv c L (n,w)) := by
  classical
  unfold packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul, chiralityBit_eq_iff, Fintype.sum_prod_type,
    negativePhase, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, phi, gen]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_smul, smul_smul]

/-- The Haar-restored pinned coefficient pairs with every retained
exterior coordinate, including off-diagonal momenta. There is one
position order per chirality. The field probes remove two inverse
powers of the transported period and the signed colour conversion
leaves the positive `φ⁺φ⁻` counterterm. -/
theorem retainedKineticCoefficient_pair (c L T R : ℝ) [Fact (0 < T)]
    (a : ℂ) (w : ℤˣ) (m : ℝ × ℝ → ℂ)
    (hmode : irModes c L ⊆ irModes R T)
    (S : Finset (Fin (4 * irDim c L))) :
    let μ := pinnedKineticCoefficient R T m
    let v (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ 2
        (fun i => packet7C3RetainedPositionProbe c L T a
          (decide (w = 1), i = 0) (x (.inl i)))
    ((basis _).coord S
      ((((T : ℂ)^2)⁻¹ * a⁻¹ ^ 2) •
        ∑ n : {n // n ∈ irModes c L}, m (adaptedMode T n) •
          (phi true (irEquiv c L (n,w)) * phi false (irEquiv c L (n,w))))) =
      ∫ᵛ x, (basis _).coord S (v x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ] := by
  classical
  intro μ v
  let N := {n // n ∈ irModes c L}
  let Rₛ := (basis (irDim c L)).coord S
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ν := referenceUV_restoreCoefficient T μ
  have : IsFiniteMeasure μ.variation := pinnedKineticCoefficient_finite _ _ _
  have : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T μ)
  let f (n k : N) (x : Positions) :=
    negativePhase T n (x (.inl 0)) * negativePhase T k (-x (.inl 1))
  let P (n k : N) :=
    Rₛ (phi true (irEquiv c L (k,w)) * phi false (irEquiv c L (n,w)))
  have hcoord (x : Positions) : Rₛ (v x) =
      ∑ n : N, ∑ k : N, (((T : ℂ)^2)⁻¹ ^ 2 * a⁻¹ ^ 2 * P n k) * f n k x := by
    dsimp only [v]
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    have hs : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
    have hn : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.vecTail, Function.comp_apply, hs, decide_true, hn, decide_false,
      retainedKineticProbe_ι, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false]
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    let A := phi false (irEquiv c L (n,w))
    let C := phi true (irEquiv c L (k,w))
    have hac : A * C = -(C * A) := gen_anticomm _ _
    rw [smul_mul_smul_comm, hac, map_smul, map_neg]
    simp only [P, A, C, f, smul_eq_mul]
    ring
  have hf (n k : N) : Measurable (f n k) :=
    ((negativePhase_continuous T n).measurable.comp (measurable_pi_apply _)).mul
      ((negativePhase_continuous T k).measurable.comp ((measurable_pi_apply _).neg))
  have hi (n k : N) : ν.Integrable (f n k) :=
    Integrable.of_bound (hf n k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by simp [f, norm_negativePhase]))
  have hrow (n k : N) : (∫ᵛ x, f n k x ∂[B; ν]) =
      if n = k then (T : ℂ)^2 * m (adaptedMode T n) else 0 := by
    have H := restoredKineticPhase_pair T n k μ
    dsimp only at H
    change (∫ᵛ x, f n k x ∂[B; ν]) = _ at H
    rw [H, pinnedKineticCoefficient_fourier m n (hmode n.property)]
    congr 1
    exact propext ⟨Subtype.ext, congrArg Subtype.val⟩
  let e (n k : N) := (((T : ℂ)^2)⁻¹ ^ 2 * a⁻¹ ^ 2 * P n k)
  have hinner (n : N) :
      (∫ᵛ x, (∑ k : N, e n k * f n k x) ∂[B; ν]) =
        ∑ k : N, e n k * (if n = k then (T : ℂ)^2 * m (adaptedMode T n) else 0) := by
    rw [VectorMeasure.integral_finsetSum (f := fun k x => e n k * f n k x)
      _ (fun k _ => (hi n k).const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    change (∫ᵛ x, e n k * f n k x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) = _
    rw [referenceUV_pair_const_mul ν (f n k) (hi n k), hrow]
  change _ = ∫ᵛ x, Rₛ (v x) ∂[B; ν]
  simp_rw [hcoord]
  change _ = ∫ᵛ x, (∑ n : N, ∑ k : N, e n k * f n k x) ∂[B; ν]
  rw [VectorMeasure.integral_finsetSum (f := fun n x => ∑ k : N, e n k * f n k x)
    _ (fun n _ => VectorMeasure.Integrable.fun_finsetSum _ (fun k _ => (hi n k).const_mul _))]
  simp_rw [hinner]
  simp only [map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single n]
  · simp only [ite_true, e, P]
    have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
    field_simp [hT]
    ring
  · intro k _ hk
    simp only [ite_eq_right hk.symm, mul_zero]
  · simp

private theorem kineticSymbol_dilate (P : GMT20Parameters) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (j : ℕ) (z : ℂ) (w : ℤˣ) (n : ℤ × ℤ) :
    nativeCenteredKineticSymbol P (2*s) j z w (adaptedMode L n) =
      (s : ℂ) * nativeCenteredKineticSymbol P 2 j z w (adaptedMode (s*L) n) := by
  have h := nativeUVC3_adaptedMode_dilate s L hs hL n
  have hc : P.irCutoff (2 * (2*s)) j (adaptedMode L n) =
      P.irCutoff (2 * 2) j (adaptedMode (s*L) n) := by
    unfold irCutoff irProfile
    rw [h, planeNorm_smul, abs_of_pos hs]
    congr 1
    field_simp [hs.ne']
  simp only [nativeCenteredKineticSymbol, hc]
  rw [h]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The kinetic coefficient in the transported C.3 length and field
units. The normalization is the inverse of that of the two retained
probes and the area conversion. -/
@[expose] noncomputable def nativeCenteredC3KineticCoefficient (P : GMT20Parameters)
    (s T : ℝ) (j : ℕ) (z a : ℂ) (w : ℤˣ) :
    VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  pinnedKineticCoefficient 4 T
    (fun q => a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol P 2 j z w q)

/-- The original localized subtraction, tested on the very same
transported period and field probes as the ordinary C.3 restart. The
counterterm retains one pinned two-field coefficient per chirality. -/
theorem nativeCenteredKinetic_coord_eq_restoredPairings (P : GMT20Parameters)
    {c s L : ℝ} (hc : c = 2*s) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z a : ℂ) (ha : a ≠ 0) (S : Finset (Fin (4 * irDim c L))) :
    let T := s*L
    let μ := nativeCenteredC3KineticCoefficient P s T j z a
    (basis _).coord S (nativeCenteredKinetic P c L j z) =
      ∑ w : ℤˣ, ∫ᵛ x, (basis _).coord S (ExteriorAlgebra.ιMulti ℂ 2
        (fun i => packet7C3RetainedPositionProbe c L T a
          (decide (w = 1), i = 0) (x (.inl i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ w)] := by
  classical
  subst c
  intro T μ
  let c := 2*s
  have hmode : irModes c L ⊆ irModes 4 T := by
    change irModes (2*s) L ⊆ irModes 4 T
    rw [nativeUVC3_irModes_dilate s L hs hL]
    intro n hn
    by_contra h
    have h₁ : planeNorm (adaptedMode T n) < 2 := (Finset.mem_filter.mp hn).2
    have h₂ := le_planeNorm_of_not_mem_irModes (by norm_num : 0 < (4 : ℝ))
      (mul_pos hs hL) h
    linarith
  dsimp only [μ, nativeCenteredC3KineticCoefficient]
  let m (w : ℤˣ) (q : ℝ × ℝ) :=
    a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol P 2 j z w q
  trans ∑ w : ℤˣ, (basis _).coord S
    ((((T : ℂ)^2)⁻¹ * a⁻¹ ^ 2) •
      ∑ n : {n // n ∈ irModes c L}, m w (adaptedMode T n) •
        (phi true (irEquiv c L (n,w)) * phi false (irEquiv c L (n,w))))
  swap
  · exact Finset.sum_congr rfl fun w _ =>
      retainedKineticCoefficient_pair c L T 4 a w (m w) hmode S
  simp only [nativeCenteredKinetic, map_smul, map_sum, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  let f (n : ℤ × ℤ) := nativeCenteredKineticSymbol P c j z w (adaptedMode L n) *
    (basis (irDim c L)).coord S (phiMode c L true n w * phiMode c L false n w)
  change ((L : ℂ)^2)⁻¹ * (∑ n ∈ irModes c L, f n) = _
  rw [Finset.sum_subtype (irModes c L) (fun _ => Iff.rfl) f, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [f, m, phiMode, dite_eq_left n.property, c, T,
    Complex.ofReal_mul]
  rw [kineticSymbol_dilate P hs hL]
  have hS : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp [ha, hS, hL']
  ring

end TiltedIsing.Impl.Reference.Packet7R1
