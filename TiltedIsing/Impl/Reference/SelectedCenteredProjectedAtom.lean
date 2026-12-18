-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedWords
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
import all TiltedIsing.Impl.Reference.FreeInsertion
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import Mathlib.Tactic

/-! # The receiving atom in the restored C.3 position words -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem retainedSourceProbe_ι (c L T : ℝ) (a : ℂ)
    (w : ℤˣ) (b : Bool) (x : ℝ × ℝ) :
    ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a (decide (w = 1), b) x) =
      ∑ n ∈ irModes c L,
        (((T : ℂ)^2)⁻¹ * negativePhase T n (if b then x else -x) *
          (if b then -a⁻¹ else a⁻¹)) • phiMode c L (!b) n w := by
  rw [retainedKineticProbe_ι]
  rw [← Finset.sum_coe_sort (irModes c L)]
  exact Finset.sum_congr rfl fun n _ => by simp only [phiMode, dite_eq_left n.property]

private theorem sourceProbe_phase (T : ℝ) (n k : ℤ × ℤ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    negativePhase T n (-x.1) * negativePhase T k x.2 =
      sourceBilinearPhase (adaptedMode T n) (adaptedMode T k) x := by
  rw [negativePhase_eq, negativePhase_eq, neg_neg, twoPointFourierPhase, twoPointFourierPhase,
    sourceBilinearPhase, ← Complex.exp_add]
  congr 1
  simp only [dot, momentumPairing, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private theorem retainedSourcePair_eq_modeSum (c L T : ℝ) (a : ℂ) (w : ℤˣ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    ExteriorAlgebra.ιMulti ℂ 2 (fun l => packet7C3RetainedPositionProbe c L T a
        (decide (w = 1), l = 1) (if l = 0 then x.1 else x.2)) =
      (-(((T : ℂ)^2)⁻¹)^2 * a⁻¹^2) •
        ∑ n ∈ irModes c L, ∑ k ∈ irModes c L,
          sourceBilinearPhase (adaptedMode T n) (adaptedMode T k) x •
            (phiMode c L true n w * phiMode c L false k w) := by
  classical
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  have h1 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Matrix.vecTail, Function.comp_apply, h1, h10, h01, decide_true, decide_false,
    ite_true, ite_false, retainedSourceProbe_ι, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, ← sourceProbe_phase]
  congr 1
  ring

/-- In native period units the Haar-restored centered source uses the
same ordered two C.3 position probes as the ordinary blocks. The
minus sign is the signed field conversion on the second occurrence.
The equality precedes taking any modulus (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredRootHaarWord_eq_retainedPair (c L : ℝ) (w : ℤˣ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ × ℝ) :
    nativeCenteredRootHaarWord c L w x (referenceUV_toSquareTorus L u) =
      -ExteriorAlgebra.ιMulti ℂ 2 (fun l => packet7C3RetainedPositionProbe c L L 1
        (decide (w = 1), l = 1) ((if l = 0 then x.1 else x.2) + u)) := by
  rw [nativeCenteredRootHaarWord_lift]
  have h (l : Fin 2) : (if l = 0 then x.1 else x.2) + u =
      if l = 0 then x.1 + u else x.2 + u := by split_ifs <;> rfl
  simp only [h]
  rw [retainedSourcePair_eq_modeSum c L L 1 w (x.1 + u, x.2 + u)]
  simp only [inv_one, one_pow, mul_one, neg_smul, neg_neg]

private theorem retainedWordCoord_measurable_bounded
    {f : ℕ} (c L T : ℝ) (a : ℂ) (γ : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L))) :
    let F (v : (Fin f ⊕ Fin 0) → ℝ × ℝ) :=
      (basis (irDim c L)).coord u (ExteriorAlgebra.ιMulti ℂ f
        (fun l => packet7C3RetainedPositionProbe c L T a (γ l) (v (.inl l))))
    ∃ B : ℝ, Measurable F ∧ ∀ v, ‖F v‖ ≤ B := by
  intro F
  by_cases hu : f = u.card
  · subst f
    obtain ⟨hF,B,hB⟩ := packet7C3RetainedPositionProbe_test_measurable_bounded
      c L T a (q := 0) u γ
    exact ⟨B,hF,hB⟩
  · have hF (v) : F v = 0 :=
      coord_wedge_eq_zero_of_card_ne _ u (2*irDim c L) (by omega) (Ne.symm hu)
    rw [show F = fun _ => 0 from funext hF]
    exact ⟨0, measurable_const, fun _ => by simp⟩

private theorem sourceBilinearPhase_dilate (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (n k : ℤ × ℤ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    sourceBilinearPhase (adaptedMode (s*L) n) (adaptedMode (s*L) k) (s • x.1, s • x.2) =
      sourceBilinearPhase (adaptedMode L n) (adaptedMode L k) x := by
  rw [nativeUVC3_adaptedMode_dilate s L hs hL n, nativeUVC3_adaptedMode_dilate s L hs hL k]
  simp only [sourceBilinearPhase, momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem sourceBilinearPhase_translate (T : ℝ) (n k : ℤ × ℤ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ × ℝ) :
    sourceBilinearPhase (adaptedMode T n) (adaptedMode T k) (x.1+u,x.2+u) =
      sourceBilinearPhase (adaptedMode T n) (adaptedMode T k) x *
        referenceUV_densityPhase T (k-n) (referenceUV_toSquareTorus T u) := by
  rw [referenceUV_densityPhase_toSquareTorus, sourceBilinearPhase, sourceBilinearPhase,
    referenceDensityTorusDifferencePhase, ← Complex.exp_add]
  congr 1
  simp only [adaptedMode, momentumPairing, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Int.cast_sub]
  push_cast
  ring

/-- The displaced receiving atom, after the single native field
division, is an ordinary two-leg Haar-restored position word in the
C.3 length units. Its coefficient includes the signed field conversion
and the ratio of the two Haar areas (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredPairedWord_dilatedSourceAtom
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L s : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)]
    (a : ℂ) (ha : a ≠ 0) (j : ℕ) (hd : nativeDivisor D g j ≠ 0)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let c := packet7InitialRadius D
    let y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun l =>
      if l = 0 then s • x.1 else s • x.2) Fin.elim0
    nativeCenteredPairedWord c L (s*L) a (fun l : Fin 2 => (decide (w = 1), l = 1))
        (VectorMeasure.dirac y (-((s : ℂ)*a)^2)) =
      rescaleEven (nativeDivisor D g j)⁻¹
        (nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)) := by
  classical
  intro c y
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let S := irModes c L
  let m (n k : ℤ × ℤ) := phiMode c L true n w * phiMode c L false k w
  let p (n k : ℤ × ℤ) := sourceBilinearPhase (adaptedMode L n) (adaptedMode L k) x
  let A := (T : ℂ)^2
  let J := -A⁻¹^2 * a⁻¹^2
  let b := basis (irDim c L)
  let γ (l : Fin 2) : Bool × Bool := (decide (w = 1), l = 1)
  let Z (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := ExteriorAlgebra.ιMulti ℂ 2 (fun l =>
    packet7C3RetainedPositionProbe c L T a (γ l) (v (.inl l)))
  let μ := VectorMeasure.dirac y (-((s : ℂ)*a)^2)
  apply b.ext_elem_iff.mpr
  intro u
  let read := b.coord u
  let F (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := read (Z v)
  have hc : read (nativeCenteredPairedWord c L T a γ μ) =
      ∫ᵛ v, F v ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ] := by
    change b.repr (∑ v, (∫ᵛ z, b.coord v (Z z)
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) • b v) u = _
    rw [b.repr_sum_self]
  have hphase (n k : ℤ × ℤ) (q : ReferenceUVSquareTorus T) :
      sourceBilinearPhase (adaptedMode T n) (adaptedMode T k)
        (s • x.1 + referenceUV_squareCellLift T q, s • x.2 + referenceUV_squareCellLift T q) =
      p n k * referenceUV_densityPhase T (k-n) q := by
    rw [sourceBilinearPhase_translate T n k (s • x.1, s • x.2),
      referenceUV_squareCellLift_quotient]
    exact congrArg (· * referenceUV_densityPhase T (k-n) q)
      (sourceBilinearPhase_dilate s L hs hL n k x)
  have hpair (q : ReferenceUVSquareTorus T) :
      F (referenceUV_restoreLift T (q,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (q,y)) =
        J * ∑ n ∈ S, ∑ k ∈ S, (p n k * read (m n k)) * referenceUV_densityPhase T (k-n) q := by
    have hr := congrArg read (nativeCenteredRetainedWord_restore_sign c L T hT a γ (q,y))
    rw [map_smul, smul_eq_mul, mul_comm] at hr
    change F (referenceUV_restoreLift T (q,y)) * _ = _ at hr
    rw [hr]
    have hy (l : Fin 2) :
        y (.inl l) + referenceUV_squareCellLift T q =
          if l = 0 then s • x.1 + referenceUV_squareCellLift T q
            else s • x.2 + referenceUV_squareCellLift T q := by
      change (if l = 0 then s • x.1 else s • x.2) + _ = _
      split_ifs <;> rfl
    simp only [hy, γ]
    rw [retainedSourcePair_eq_modeSum c L T a w
      (s • x.1 + referenceUV_squareCellLift T q, s • x.2 + referenceUV_squareCellLift T q)]
    simp only [map_smul, map_sum, smul_eq_mul, hphase]
    change J * (∑ n ∈ S, ∑ k ∈ S, (p n k * referenceUV_densityPhase T (k-n) q) *
      read (m n k)) = _
    congr 1
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨B,hF,hB⟩ := retainedWordCoord_measurable_bounded c L T a γ u
  let f (n k : ℤ × ℤ) (q : ReferenceUVSquareTorus T) :=
    (p n k * read (m n k)) * referenceUV_densityPhase T (k-n) q
  have hInt (n k : ℤ × ℤ) : Integrable (f n k) :=
    ((continuous_densityPhase T (k-n)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDiag (n k : ℤ × ℤ) : (∫ q, f n k q) =
      if k = n then (p n n * read (m n n)) * A else 0 := by
    change (∫ q, (p n k * read (m n k)) * referenceUV_densityPhase T (k-n) q) = _
    rw [integral_const_mul, referenceUV_densityPhase_integral]
    by_cases h : k = n <;> simp [sub_eq_zero, h, A]
  change read (nativeCenteredPairedWord c L T a γ μ) =
    read (rescaleEven (nativeDivisor D g j)⁻¹
      (nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)))
  rw [hc, referenceUV_restoreCoefficient_complexPair T μ F hF B hB]
  change (∫ᵛ v, _ ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac y (-((s : ℂ)*a)^2)]) = _
  rw [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']
  simp_rw [hpair]
  change (∫ q, J * ∑ n ∈ S, ∑ k ∈ S, f n k q) * (-((s : ℂ)*a)^2) = _
  rw [integral_const_mul, integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun k _ => hInt n k))]
  simp_rw [integral_finsetSum _ (fun k _ => hInt _ k), hDiag]
  have hsum (n : ℤ × ℤ) (hn : n ∈ S) :
      (∑ k ∈ S, if k = n then (p n n * read (m n n)) * A else 0) =
        (p n n * read (m n n)) * A := by simp [Finset.sum_ite_eq', hn]
  rw [Finset.sum_congr rfl (fun n hn => hsum n hn), ← Finset.sum_mul]
  let d := nativeDivisor D g j
  simp only [nativeReceivingBilinear, VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply',
    mul_one, map_smul, map_sum, smul_eq_mul]
  change (J * ((∑ n ∈ S, p n n * read (m n n)) * A)) * (-((s : ℂ)*a)^2) =
    d * (((L : ℂ)^2)⁻¹ * ∑ n ∈ S, p n n * read (rescaleEven d⁻¹ (m n n)))
  have hscale (n : ℤ × ℤ) (hn : n ∈ S) :
      rescaleEven d⁻¹ (m n n) = d⁻¹ • m n n := by
    simp only [m, phiMode, dite_eq_left (show n ∈ irModes c L from hn), rescale_density_pair]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  calc
    _ = ((L : ℂ)^2)⁻¹ * ∑ n ∈ S, p n n * read (m n n) := by
      dsimp only [J, A, T]
      push_cast
      field_simp
    _ = _ := by
      rw [mul_left_comm d (((L : ℂ)^2)⁻¹)]
      apply congrArg ((((L : ℂ)^2)⁻¹) * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hscale n hn, map_smul, smul_eq_mul]
      rw [mul_left_comm d (p n n), ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
