-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedPinnedFourier
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import all TiltedIsing.Impl.Reference.C3QuarticSlowProbeMass
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Exterior coordinates of the derivative-labelled position rows

The coordinate of a derivative-labelled native word is the signed permutation sum of
the antiperiodic leg characters, with one derivative phase factor per differentiated
leg.  This is the jet version of `packet7C3WardRetainedTest_eq_fourierSum`. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The product of the derivative phases of the differentiated legs: slot `k` carries mode
`n k`, colour sign `ε k` and the displacement vectors `dirs k`. -/
@[expose] noncomputable def planeJetPhaseFactor {f : ℕ} (T : ℝ)
    (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool) (dirs : Fin f → List (ℝ × ℝ)) : ℂ :=
  ∏ k, ((dirs k).map (fun v => referenceDensityTorusRawFourierPhase T (n k)
    (packet7C3RetainedPhaseSign (ε k) • v))).prod

private theorem retainedJetProbe_apply
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (x : ℝ × ℝ)
    (i : Fin (irDim c L)) (p : Bool) :
    let m := (irEquiv c L).symm i
    nativeOrdinaryOccurrenceJet c L T a β dirs x (phiIdx i p) =
      if β = (decide (m.2 = 1), !p) then
        (a⁻¹ * ((T : ℂ)^2)⁻¹) * (if p then 1 else -1) *
          Complex.exp (referenceDensityTorusRawFourierPhase T m.1.val
            (packet7C3RetainedPhaseSign (!p) • x)) *
          (dirs.map (fun v => referenceDensityTorusRawFourierPhase T m.1.val
            (packet7C3RetainedPhaseSign (!p) • v))).prod
      else 0 := by
  classical
  intro m
  unfold nativeOrdinaryOccurrenceJet
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single m]
  · rw [show irEquiv c L m = i from (irEquiv c L).apply_symm_apply i]
    rcases β with ⟨b, q⟩
    have hc : (b = decide (m.2 = 1)) ↔ (decide (m.2 = 1) = b) := eq_comm
    cases p <;> cases q <;>
      simp only [packet7C3RetainedPhaseSign, Prod.mk.injEq, hc, phiIdx_inj, Bool.not_true,
        Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, and_true, and_false,
        ite_true, ite_false, one_smul, neg_one_smul, mul_one, mul_zero] <;>
      split_ifs <;> ring
  · intro k _ hk
    have he : phiIdx i p ≠ phiIdx (irEquiv c L k) (!β.2) := by
      intro h
      exact hk ((irEquiv c L).injective
        ((phiIdx_inj.mp h).1.symm.trans ((irEquiv c L).apply_symm_apply i).symm))
    simp only [he, ite_false, mul_zero]
  · exact fun hm => (hm (Finset.mem_univ m)).elim

private theorem retainedCoordinate_eq_det {d l : ℕ} (hl : 2*d = l)
    (u : Finset (Fin l)) (v : Fin u.card → Fin l → ℂ) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
      (ExteriorAlgebra.ιMulti ℂ u.card v) =
        (Matrix.of fun i j => v i (u.orderEmbOfFin rfl j)).det := by
  subst l
  exact occupiedExterior_coord_eq_det u v

/-- On an ordered retained exterior word, the derivative-labelled native word has
coordinate the signed permutation sum of the antiperiodic leg characters, with one
derivative phase factor per differentiated leg.  Each permutation allocates the native
chirality and colour labels (jet version of `packet7C3WardRetainedTest_eq_fourierSum`). -/
theorem planeJetTest_eq_fourierSum
    (c L T : ℝ) (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ k, u.orderEmbOfFin rfl k = phiIdx (i k) (p k))
    (β : Fin u.card → Bool × Bool) (dirs : Fin u.card → List (ℝ × ℝ))
    (x : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :
    let m k := (irEquiv c L).symm (i k)
    let labels k := (decide ((m k).2 = 1), !(p k))
    (basis (irDim c L)).coord u (ExteriorAlgebra.ιMulti ℂ u.card
        (fun k => nativeOrdinaryOccurrenceJet c L T a (β k) (dirs k) (x (.inl k)))) =
      (a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (∏ k, if p k then (1 : ℂ) else -1) *
        ∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
          (if β = labels ∘ π then
            planeJetPhaseFactor T (fun k => (m (π k)).1.val) (fun k => !(p (π k))) dirs *
              packet7C3RetainedFourierPhase T (fun k => (m (π k)).1.val)
                (fun k => !(p (π k))) x
          else 0) := by
  classical
  intro m labels
  have hlen : 2 * (2 * irDim c L) = 4 * irDim c L := by omega
  rw [show TwoBlock.basis (irDim c L) =
    Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L))) from rfl,
    retainedCoordinate_eq_det hlen, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.transpose_apply, Matrix.of_apply, hu, retainedJetProbe_apply]
  by_cases hβ : β = labels ∘ π
  · rw [ite_eq_left hβ]
    have hlabel k : β k = (decide ((m (π k)).2 = 1), !p (π k)) := congrFun hβ k
    simp only [m, hlabel, ite_true, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, packet7C3RetainedFourierPhase, planeJetPhaseFactor]
    rw [Equiv.prod_comp π (fun k => if p k then (1 : ℂ) else -1)]
    ring
  · rw [ite_eq_right hβ, mul_zero, mul_zero]
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ (labels ∘ π) k := by
      by_contra! h
      exact hβ (funext h)
    have hz : (∏ j, if β j = (decide (((irEquiv c L).symm (i (π j))).2 = 1), !p (π j))
        then (a⁻¹ * ((T : ℂ)^2)⁻¹) * (if p (π j) then 1 else -1) *
          Complex.exp (referenceDensityTorusRawFourierPhase T
            ((irEquiv c L).symm (i (π j))).1.val
            (packet7C3RetainedPhaseSign (!p (π j)) • x (.inl j))) *
          ((dirs j).map (fun v => referenceDensityTorusRawFourierPhase T
            ((irEquiv c L).symm (i (π j))).1.val
            (packet7C3RetainedPhaseSign (!p (π j)) • v))).prod
        else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      exact ite_eq_right hk
    rw [hz, mul_zero]

private theorem retainedPhase_integrable' {f : ℕ} (T : ℝ) (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    μ.Integrable (packet7C3RetainedFourierPhase T n ε) := by
  have hm : Measurable (packet7C3RetainedFourierPhase T n ε) := by
    unfold packet7C3RetainedFourierPhase
    apply Finset.measurable_prod
    intro i _
    have hc : Continuous (fun x : ℝ × ℝ => Complex.exp
        (referenceDensityTorusRawFourierPhase T (n i) (packet7C3RetainedPhaseSign (ε i) • x))) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    exact hc.measurable.comp (measurable_pi_apply _)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  unfold packet7C3RetainedFourierPhase
  rw [norm_prod]
  simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one, le_refl]

/-- The coordinate of a derivative-labelled native word is the pairing of the coordinate of
its exterior word with the Haar-restored coefficient. -/
theorem nativeOrdinaryPairedJetWord_coord
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim c L))) :
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a β dirs μ) =
      ∫ᵛ y, (basis (irDim c L)).coord u (ExteriorAlgebra.ιMulti ℂ f
        (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
          ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ] := by
  classical
  unfold nativeOrdinaryPairedJetWord
  rw [map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- Haar restoration of a retained Fourier test: the translation integral over the torus
cell multiplies the plane pairing by the cell integral of the total character.  For zero
total momentum this is the torus area. -/
theorem planeRetainedPhase_restored_eq_char_mul
    {f : ℕ} (T : ℝ) [Fact (0 < T)] (hT : 0 < T)
    (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let F := packet7C3RetainedFourierPhase T n ε
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) =
      (∫ a : ReferenceUVSquareTorus T, ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase T (n i)
          (packet7C3RetainedPhaseSign (ε i) • referenceUV_squareCellLift T a))) *
        ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro F
  let X := (Fin f ⊕ Fin 0) → ℝ × ℝ
  let e (i : Fin f) := packet7C3RetainedPhaseSign (ε i)
  let phase (i : Fin f) := referenceDensityTorusRawFourierPhase T (n i)
  have hm : Measurable F := by
    unfold F packet7C3RetainedFourierPhase
    apply Finset.measurable_prod
    intro i _
    have hc : Continuous (fun x : ℝ × ℝ => Complex.exp (phase i (e i • x))) := by
      unfold phase referenceDensityTorusRawFourierPhase
      fun_prop
    exact hc.measurable.comp (measurable_pi_apply _)
  have hnorm (x : X) : ‖F x‖ ≤ 1 := by
    unfold F packet7C3RetainedFourierPhase
    rw [norm_prod]
    simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one, le_refl]
  have hrestored (a : ReferenceUVSquareTorus T) (x : X) :
      F (referenceUV_restoreLift T (a,x)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (a,x)) =
        F x * ∏ i, Complex.exp (phase i (e i • referenceUV_squareCellLift T a)) := by
    let A := referenceUV_restoreLiftImages T (a,x)
    let y := referenceUV_squareCellLift T a
    have hslot (i : Fin f) :
        Complex.exp (phase i (e i • referenceUV_restoreLift T (a,x) (.inl i))) =
          referenceDensityTorusImageSign (A (.inl i)) *
            (Complex.exp (phase i (e i • x (.inl i))) * Complex.exp (phase i (e i • y))) := by
      have hwrap : e i • referenceUV_imageDisplacement T (A (.inl i)) =
          referenceUV_imageDisplacement T (if ε i then A (.inl i) else -A (.inl i)) := by
        cases h : ε i <;> simp [e, h, packet7C3RetainedPhaseSign, referenceUV_imageDisplacement, mul_neg]
      have hchar : referenceDensityTorusImageSign (if ε i then A (.inl i) else -A (.inl i)) =
          referenceDensityTorusImageSign (A (.inl i)) := by
        cases h : ε i <;> simp [referenceDensityTorusImageSign_neg]
      rw [referenceUV_restoreLift_apply_eq_add_image T (a,x) (.inl i)]
      change Complex.exp (phase i (e i • (x (.inl i) + y + referenceUV_imageDisplacement T (A (.inl i))))) = _
      rw [smul_add, hwrap]
      change Complex.exp (referenceDensityTorusRawFourierPhase T (n i)
        (e i • (x (.inl i) + y) + (T * (↑(if ε i then A (.inl i) else -A (.inl i)).1 : ℝ),
          T * (↑(if ε i then A (.inl i) else -A (.inl i)).2 : ℝ)))) = _
      rw [referenceTorus_rawPhase_add_image T hT, hchar, smul_add, quarticRawPhase_add, Complex.exp_add]
    have hsign : referenceUV_liftSign A * referenceUV_liftSign A = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one A with h | h <;> simp [h]
    change (∏ i, Complex.exp (phase i (e i • referenceUV_restoreLift T (a,x) (.inl i)))) *
      referenceUV_liftSign A = F x * ∏ i, Complex.exp (phase i (e i • y))
    simp only [hslot, Finset.prod_mul_distrib]
    change (referenceUV_liftSign A * (F x * ∏ i, Complex.exp (phase i (e i • y)))) *
      referenceUV_liftSign A = F x * ∏ i, Complex.exp (phase i (e i • y))
    calc (referenceUV_liftSign A * (F x * ∏ i, Complex.exp (phase i (e i • y)))) *
          referenceUV_liftSign A =
        (referenceUV_liftSign A * referenceUV_liftSign A) *
          (F x * ∏ i, Complex.exp (phase i (e i • y))) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [referenceUV_restoreCoefficient_complexPair T μ F hm 1 hnorm]
  simp_rw [hrestored]
  have hconst (x : X) : (∫ a : ReferenceUVSquareTorus T,
      F x * ∏ i, Complex.exp (phase i (e i • referenceUV_squareCellLift T a))) =
      (∫ a : ReferenceUVSquareTorus T,
        ∏ i, Complex.exp (phase i (e i • referenceUV_squareCellLift T a))) * F x := by
    rw [integral_const_mul, mul_comm]
  simp_rw [hconst]
  exact referenceUV_pair_const_mul μ F (retainedPhase_integrable' T n ε μ) _

/-! ### Vanishing of non-conserved retained coordinates -/

private theorem oneD_char_integral_eq_zero (T : ℝ) (hT : 0 < T) (N : ℤ) (hN : N ≠ 0) :
    (∫ y in Set.Icc (-(T/2)) (T/2),
      Complex.exp (-Complex.I * (((2 * Real.pi / T * N : ℝ) * y : ℝ) : ℂ))) = 0 := by
  have hc : (-Complex.I * ((2 * Real.pi / T * N : ℝ) : ℂ)) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    push_cast
    simp [Complex.I_ne_zero, hpi, hT', hN']
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hf : ∀ y : ℝ, Complex.exp (-Complex.I * (((2 * Real.pi / T * N : ℝ) * y : ℝ) : ℂ)) =
      Complex.exp ((-Complex.I * ((2 * Real.pi / T * N : ℝ) : ℂ)) * (y : ℂ)) := by
    intro y; congr 1; push_cast; ring
  simp_rw [hf]
  rw [integral_exp_mul_complex hc]
  have h1 : (-Complex.I * ((2 * Real.pi / T * N : ℝ) : ℂ)) * ((T/2 : ℝ) : ℂ) = -((N * Real.pi : ℝ) : ℂ) * Complex.I := by
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    push_cast
    field_simp
  have h2 : (-Complex.I * ((2 * Real.pi / T * N : ℝ) : ℂ)) * ((-(T/2) : ℝ) : ℂ) = ((N * Real.pi : ℝ) : ℂ) * Complex.I := by
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  have hs : Complex.sin ((N * Real.pi : ℝ) : ℂ) = 0 := by
    have := Complex.sin_int_mul_pi N
    simpa using this
  have hs' : Complex.sin (-((N * Real.pi : ℝ) : ℂ)) = 0 := by rw [Complex.sin_neg, hs, neg_zero]
  rw [hs, hs', Complex.cos_neg]
  simp

private theorem torusCellCharacter_integral_eq_zero (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (A B : ℤ)
    (hAB : A ≠ 0 ∨ B ≠ 0) :
    (∫ a : ReferenceUVSquareTorus T,
      Complex.exp (-Complex.I * (((2 * Real.pi / T * A : ℝ) * (referenceUV_squareCellLift T a).1 +
        (2 * Real.pi / T * B : ℝ) * (referenceUV_squareCellLift T a).2 : ℝ) : ℂ))) = 0 := by
  let g : ℝ × ℝ → ℂ := fun y => Complex.exp (-Complex.I * (((2 * Real.pi / T * A : ℝ) * y.1 +
        (2 * Real.pi / T * B : ℝ) * y.2 : ℝ) : ℂ))
  have hg : Continuous g := by fun_prop
  have h1 : (∫ a : ReferenceUVSquareTorus T, g (referenceUV_squareCellLift T a)) =
      ∫ y, g y ∂(volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))) := by
    rw [← (referenceUV_squareCellLift_preserving T).map_eq]
    exact (integral_map (referenceUV_squareCellLift_measurable T).aemeasurable
      hg.aestronglyMeasurable).symm
  change (∫ a : ReferenceUVSquareTorus T, g (referenceUV_squareCellLift T a)) = 0
  rw [h1]
  have hball : Metric.closedBall (0 : ℝ × ℝ) (T/2) =
      Set.Icc (-(T/2)) (T/2) ×ˢ Set.Icc (-(T/2)) (T/2) := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, ← closedBall_prod_same,
      Real.closedBall_eq_Icc, zero_sub, zero_add]
  have hfac : g = fun y => (Complex.exp (-Complex.I * (((2 * Real.pi / T * A : ℝ) * y.1 : ℝ) : ℂ))) *
      Complex.exp (-Complex.I * (((2 * Real.pi / T * B : ℝ) * y.2 : ℝ) : ℂ)) := by
    funext y
    simp only [g, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hball, hfac, Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ => Complex.exp (-Complex.I * (((2 * Real.pi / T * A : ℝ) * x : ℝ) : ℂ)))
    (fun x : ℝ => Complex.exp (-Complex.I * (((2 * Real.pi / T * B : ℝ) * x : ℝ) : ℂ)))]
  rcases hAB with hA | hB
  · rw [oneD_char_integral_eq_zero T hT A hA, zero_mul]
  · rw [oneD_char_integral_eq_zero T hT B hB, mul_zero]

/-- With an even number of legs the total signed momentum of antiperiodic modes lies in the
dual lattice `(2 Real.pi / T) ℤ²`. -/
private theorem retainedTotalMomentum_mem_dual {f : ℕ} (T : ℝ) (n : Fin f → ℤ × ℤ)
    (ε : Fin f → Bool) (hf : Even f) :
    ∃ A B : ℤ, (∑ i, packet7C3RetainedPhaseSign (ε i) • referenceDensityShellMomentum T (n i)) =
      ((2 * Real.pi / T * A : ℝ), (2 * Real.pi / T * B : ℝ)) := by
  classical
  obtain ⟨g, hg⟩ := hf
  let e (i : Fin f) : ℤ := if ε i then 1 else -1
  have he (i : Fin f) : packet7C3RetainedPhaseSign (ε i) = (e i : ℝ) := by
    unfold packet7C3RetainedPhaseSign e; split_ifs <;> simp
  have hs : ∑ i, e i = 2 * (Finset.univ.filter fun i => ε i = true).card - f := by
    have : ∀ i, e i = 2 * (if ε i = true then 1 else 0) - 1 := by
      intro i; unfold e; split_ifs <;> simp_all
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨∑ i, e i * (n i).1 + ((Finset.univ.filter fun i => ε i = true).card - g),
    ∑ i, e i * (n i).2 + ((Finset.univ.filter fun i => ε i = true).card - g), ?_⟩
  have hsum : (∑ i, (e i : ℝ)) = 2 * ((Finset.univ.filter fun i => ε i = true).card : ℝ) - f := by
    exact_mod_cast hs
  have hf' : (f : ℝ) = 2 * g := by rw [hg]; push_cast; ring
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, he, referenceDensityShellMomentum,
      referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate]
    push_cast
    rw [show (∑ i, (e i : ℝ) * (2 * Real.pi / T * ((n i).1 + 1 / 2))) =
      2 * Real.pi / T * (∑ i, (e i : ℝ) * (n i).1 + (∑ i, (e i : ℝ)) / 2) by
        rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring]
    rw [hsum, hf']; ring
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, he, referenceDensityShellMomentum,
      referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate]
    push_cast
    rw [show (∑ i, (e i : ℝ) * (2 * Real.pi / T * ((n i).2 + 1 / 2))) =
      2 * Real.pi / T * (∑ i, (e i : ℝ) * (n i).2 + (∑ i, (e i : ℝ)) / 2) by
        rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring]
    rw [hsum, hf']; ring

/-- A retained Fourier test with nonzero total signed momentum has zero Haar-restored pairing
(an even number of antiperiodic legs gives a character of the torus). -/
theorem planeRetainedPhase_restored_eq_zero_of_ne
    {f : ℕ} (T : ℝ) [Fact (0 < T)] (hT : 0 < T)
    (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool) (hf : Even f)
    (hne : (∑ i, packet7C3RetainedPhaseSign (ε i) • referenceDensityShellMomentum T (n i)) ≠ 0)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    (∫ᵛ x, packet7C3RetainedFourierPhase T n ε x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) = 0 := by
  obtain ⟨A, B, hAB⟩ := retainedTotalMomentum_mem_dual T n ε hf
  have hAB' : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    rw [hAB, h.1, h.2]
    simp
  have hchar (y : ℝ × ℝ) : (∏ i, Complex.exp (referenceDensityTorusRawFourierPhase T (n i)
      (packet7C3RetainedPhaseSign (ε i) • y))) =
      Complex.exp (-Complex.I * (((2 * Real.pi / T * A : ℝ) * y.1 +
        (2 * Real.pi / T * B : ℝ) * y.2 : ℝ) : ℂ)) := by
    have h₁ := congrArg Prod.fst hAB
    have h₂ := congrArg Prod.snd hAB
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    rw [← Complex.exp_sum]
    congr 1
    simp only [referenceDensityTorusRawFourierPhase, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_add_distrib]
    congr 2
    have e1 : (∑ x, (referenceDensityShellMomentum T (n x)).1 *
        (packet7C3RetainedPhaseSign (ε x) * y.1)) =
        (∑ x, packet7C3RetainedPhaseSign (ε x) * (referenceDensityShellMomentum T (n x)).1) * y.1 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : (∑ x, (referenceDensityShellMomentum T (n x)).2 *
        (packet7C3RetainedPhaseSign (ε x) * y.2)) =
        (∑ x, packet7C3RetainedPhaseSign (ε x) * (referenceDensityShellMomentum T (n x)).2) * y.2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, h₁, h₂]
  rw [planeRetainedPhase_restored_eq_char_mul T hT n ε μ]
  simp_rw [hchar]
  rw [torusCellCharacter_integral_eq_zero T hT A B hAB', zero_mul]

private theorem retainedCoordinate_eq_zero_of_card_ne {d l : ℕ} (hl : 2*d = l)
    (u : Finset (Fin l)) {k : ℕ} (v : Fin k → Fin l → ℂ) (hk : u.card ≠ k) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
      (ExteriorAlgebra.ιMulti ℂ k v) = 0 := by
  subst l
  exact coord_ιMulti_eq_zero_of_card_ne v hk

/-- The coordinates of a word of degree `f` vanish off degree `f`. -/
theorem planeRow_coord_eq_zero_of_card_ne
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim c L))) (hf : u.card ≠ f) :
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a β dirs μ) = 0 := by
  have hlen : 2 * (2 * irDim c L) = 4 * irDim c L := by omega
  rw [nativeOrdinaryPairedJetWord_coord]
  have h0 : ∀ y : (Fin f ⊕ Fin 0) → ℝ × ℝ, (basis (irDim c L)).coord u
      (ExteriorAlgebra.ιMulti ℂ f (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
        ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l)))) = 0 := fun y =>
    retainedCoordinate_eq_zero_of_card_ne hlen u _ hf
  simp [h0]

private theorem nativeOrdinaryOccurrenceJet_apply_of_not_phi
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (x : ℝ × ℝ)
    (s : Fin (4 * irDim c L)) (hs : ∀ (i : Fin (irDim c L)) (p : Bool), phiIdx i p ≠ s) :
    nativeOrdinaryOccurrenceJet c L T a β dirs x s = 0 := by
  unfold nativeOrdinaryOccurrenceJet
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg (hs _ _).symm]
  simp

/-- A word whose coordinate support contains a generator outside the `φ` block has vanishing
coordinate: the position probes only involve `φ` generators. -/
theorem planeRow_coord_eq_zero_of_not_phi
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim c L))) (hf : u.card = f)
    (hs : ∃ s ∈ u, ∀ (i : Fin (irDim c L)) (p : Bool), phiIdx i p ≠ s) :
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a β dirs μ) = 0 := by
  classical
  subst hf
  obtain ⟨s, hsu, hs⟩ := hs
  have hlen : 2 * (2 * irDim c L) = 4 * irDim c L := by omega
  rw [nativeOrdinaryPairedJetWord_coord]
  have h0 : ∀ y : (Fin u.card ⊕ Fin 0) → ℝ × ℝ, (basis (irDim c L)).coord u
      (ExteriorAlgebra.ιMulti ℂ u.card (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
        ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l)))) = 0 := by
    intro y
    rw [show TwoBlock.basis (irDim c L) =
      Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L))) from rfl,
      retainedCoordinate_eq_det hlen]
    obtain ⟨j, hj⟩ : ∃ j, u.orderEmbOfFin rfl j = s := by
      have : s ∈ Set.range (u.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hsu
      exact this
    exact Matrix.det_eq_zero_of_column_eq_zero j fun r => by
      simp only [Matrix.of_apply, hj]
      exact nativeOrdinaryOccurrenceJet_apply_of_not_phi c L T a _ _ _ s hs
  simp [h0]

/-- A retained coordinate of a derivative-labelled position row, when the Haar restoration
multiplies every permuted retained test by the constant `κ`: the coordinate is the signed
permutation sum of the plane Fourier pairings of the coefficient measure, with the
derivative phases attached. -/
theorem planeRow_coord_eq_fourierSum_of_restoration
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : Finset (Fin (4*irDim c L))) (hf : u.card = f)
    (i : Fin f → Fin (irDim c L)) (p : Fin f → Bool)
    (hu : ∀ k, u.orderEmbOfFin hf k = phiIdx (i k) (p k)) (κ : ℂ)
    (hκ : ∀ π : Equiv.Perm (Fin f),
      (∫ᵛ x, packet7C3RetainedFourierPhase T
          (fun k => ((irEquiv c L).symm (i (π k))).1.val) (fun k => !(p (π k))) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) =
        κ * ∫ᵛ x, packet7C3RetainedFourierPhase T
          (fun k => ((irEquiv c L).symm (i (π k))).1.val) (fun k => !(p (π k))) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) :
    let m k := (irEquiv c L).symm (i k)
    let labels k := (decide ((m k).2 = 1), !(p k))
    let dv k := (dirs k).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a β dirs μ) =
      (a⁻¹ * ((T : ℂ)^2)⁻¹)^f * κ * (∏ k, if p k then (1 : ℂ) else -1) *
        ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
          (if β = labels ∘ π then
            planeJetPhaseFactor T (fun k => (m (π k)).1.val) (fun k => !(p (π k))) dv *
              ∫ᵛ x, packet7C3RetainedFourierPhase T (fun k => (m (π k)).1.val)
                (fun k => !(p (π k))) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
          else 0) := by
  classical
  subst hf
  intro m labels dv
  let B := ContinuousLinearMap.mul ℝ ℂ
  let E := (a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (∏ k, if p k then (1 : ℂ) else -1)
  let F (π : Equiv.Perm (Fin u.card)) := packet7C3RetainedFourierPhase T
    (fun k => (m (π k)).1.val) (fun k => !(p (π k)))
  let J (π : Equiv.Perm (Fin u.card)) :=
    planeJetPhaseFactor T (fun k => (m (π k)).1.val) (fun k => !(p (π k))) dv
  have finitePinned := ‹IsFiniteMeasure μ.variation›
  let R := referenceUV_restoreCoefficient T μ
  have finiteRestored : IsFiniteMeasure R.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le _ _)
  let Q (π : Equiv.Perm (Fin u.card)) x :=
    (π.sign : ℂ) * (if β = labels ∘ π then J π * F π x else 0)
  have hQ (π : Equiv.Perm (Fin u.card)) : R.Integrable (Q π) := by
    by_cases h : β = labels ∘ π
    · simpa only [Q, ite_eq_left h, mul_comm (J π)] using
        ((retainedPhase_integrable' T _ _ R).const_mul (J π)).const_mul (π.sign : ℂ)
    · simp [Q, h]
  have hfun : (fun y : (Fin u.card ⊕ Fin 0) → ℝ × ℝ => (basis (irDim c L)).coord u
      (ExteriorAlgebra.ιMulti ℂ u.card (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
        ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l))))) =
      fun y => E * ∑ π, Q π y :=
    funext fun y => planeJetTest_eq_fourierSum c L T a u i p hu β dv y
  rw [nativeOrdinaryPairedJetWord_coord, hfun]
  rw [referenceUV_pair_const_mul _ _
    (VectorMeasure.Integrable.fun_finsetSum _ (fun π _ => hQ π)),
    VectorMeasure.integral_finsetSum _ (fun π _ => hQ π)]
  have hπ (π : Equiv.Perm (Fin u.card)) :
      (∫ᵛ x, Q π x ∂[B; R]) = κ * ((π.sign : ℂ) *
        (if β = labels ∘ π then J π * ∫ᵛ x, F π x ∂[B; μ] else 0)) := by
    by_cases h : β = labels ∘ π
    · simp only [Q, h, ite_true]
      rw [referenceUV_pair_const_mul _ _
        ((retainedPhase_integrable' T _ _ R).const_mul (J π)),
        referenceUV_pair_const_mul _ _ (retainedPhase_integrable' T _ _ R)]
      rw [show (∫ᵛ x, F π x ∂[B; R]) = κ * ∫ᵛ x, F π x ∂[B; μ] from hκ π]
      ring
    · simp [Q, h]
  rw [Finset.sum_congr rfl fun π _ => hπ π, ← Finset.mul_sum]
  simp only [E]
  ring

/-- A conserved retained coordinate of a derivative-labelled position row: the Haar restoration
contributes one torus area. -/
theorem planeRow_coord_eq_fourierSum
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℂ) {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : Finset (Fin (4*irDim c L))) (hf : u.card = f)
    (i : Fin f → Fin (irDim c L)) (p : Fin f → Bool)
    (hu : ∀ k, u.orderEmbOfFin hf k = phiIdx (i k) (p k))
    (hz : (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
      referenceDensityShellMomentum T ((irEquiv c L).symm (i k)).1.val) = 0) :
    let m k := (irEquiv c L).symm (i k)
    let labels k := (decide ((m k).2 = 1), !(p k))
    let dv k := (dirs k).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a β dirs μ) =
      (a⁻¹ * ((T : ℂ)^2)⁻¹)^f * (T : ℂ)^2 * (∏ k, if p k then (1 : ℂ) else -1) *
        ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
          (if β = labels ∘ π then
            planeJetPhaseFactor T (fun k => (m (π k)).1.val) (fun k => !(p (π k))) dv *
              ∫ᵛ x, packet7C3RetainedFourierPhase T (fun k => (m (π k)).1.val)
                (fun k => !(p (π k))) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
          else 0) := by
  refine planeRow_coord_eq_fourierSum_of_restoration c L T a β dirs μ u hf i p hu ((T : ℂ)^2) ?_
  intro π
  have hz' := (Equiv.sum_comp π (fun k =>
    packet7C3RetainedPhaseSign (!(p k)) •
      referenceDensityShellMomentum T ((irEquiv c L).symm (i k)).1.val)).trans hz
  exact packet7C3RetainedFourierPhase_restored_eq_area_mul_pinned T hT _ _ hz' μ

/-- A non-conserved retained coordinate of a position row of even degree vanishes. -/
theorem planeRow_coord_eq_zero_of_ne
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℂ) {f : ℕ} (hfe : Even f)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : Finset (Fin (4*irDim c L))) (hf : u.card = f)
    (i : Fin f → Fin (irDim c L)) (p : Fin f → Bool)
    (hu : ∀ k, u.orderEmbOfFin hf k = phiIdx (i k) (p k))
    (hne : (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
      referenceDensityShellMomentum T ((irEquiv c L).symm (i k)).1.val) ≠ 0) :
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a β dirs μ) = 0 := by
  have h := planeRow_coord_eq_fourierSum_of_restoration c L T a β dirs μ u hf i p hu 0 (by
    intro π
    have hne' : (∑ k, packet7C3RetainedPhaseSign (!(p (π k))) •
        referenceDensityShellMomentum T ((irEquiv c L).symm (i (π k))).1.val) ≠ 0 := by
      rwa [Equiv.sum_comp π (fun k => packet7C3RetainedPhaseSign (!(p k)) •
        referenceDensityShellMomentum T ((irEquiv c L).symm (i k)).1.val)]
    rw [planeRetainedPhase_restored_eq_zero_of_ne T hT _ _ hfe hne' μ, zero_mul])
  simpa using h

end TiltedIsing.Impl.Reference.Packet7R1
