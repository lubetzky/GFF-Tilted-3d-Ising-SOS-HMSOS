-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistoryPointwise
public import TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import TiltedIsing.Impl.Reference.SelectedCenteredPairImages
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.RG.ReferencePlanarHistoryLift
import TiltedIsing.Impl.RG.ReferencePlanarCoherentTreeMeasure
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Tactic

/-! # Signed Haar pinning of the ordinary kinetic stencil -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeOrdinaryKineticHistory_test_laws
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool) :
    let T := (packet7InitialRadius D/2)*L
    let F := nativeOrdinaryKineticHistoryTest D g L j S H pick χ ψ β
    Continuous F ∧
      (∀ y (q : ∀ i, Fin (f i) → ℤ × ℤ), F (fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (q i l)
        | .inr l => Fin.elim0 l) = (∏ i, ∏ l, referenceDensityTorusImageSign (q i l)) * F y) ∧
      (∀ y (z : ℝ × ℝ), F (fun i l => y i l+z) = F y) := by
  classical
  intro T F
  let c := packet7InitialRadius D
  let s := c/2
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  have hT₂ : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let pos (y : Y) k := y (pick k).1 (.inl (pick k).2)
  let K (y : Y) := Matrix.of fun p q : Fin m => ∑ l,
    packet7C3RetainedPositionProbe c L T a (χ p,true) (pos y (.inl p)) (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T a (ψ q,false) (pos y (.inr (.inl q))) (phiIdx l true)
  let O (y : Y) := nativeKineticTestTwo c L (ExteriorAlgebra.ιMulti ℂ 2 (fun l =>
    packet7C3RetainedPositionProbe c L T a (β l) (pos y (.inr (.inr l)))))
  let Dlt (y : Y) := pos y (.inr (.inr 1)) - pos y (.inr (.inr 0))
  let Good := (β 0 = (true,true) ∧ β 1 = (true,false)) ∨
    (β 0 = (true,false) ∧ β 1 = (true,true))
  let J (K : Matrix (Fin m) (Fin m) ℂ) :=
    (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S (fun k => (pick (.inl k)).1) (fun k => (pick (.inr (.inl k))).1) K p H).det) *
      contractionCovarianceProduct K H
  have hFO (y : Y) : F y = O y * J (K y) := rfl
  have hO (y : Y) : (T : ℂ)^2 * O y =
      if Good then (Q.sqrtDisc : ℂ) * nativeKineticPhaseTwo T (Dlt y) else 0 := by
    simpa only [c, s, Q, a, T, O, Good, Dlt, Complex.ofReal_inv] using
      nativeKineticTestTwo_retainedPair_area D hL hMode β (fun l => pos y (.inr (.inr l)))
  have hpos (k : Fin m ⊕ (Fin m ⊕ Fin 2)) : Continuous (fun y : Y => pos y k) :=
    (continuous_apply _).comp (continuous_apply _)
  have hDlt : Continuous Dlt := (hpos (.inr (.inr 1))).sub (hpos (.inr (.inr 0)))
  have hRate : Continuous (nativeKineticPhaseTwo T) := by
    unfold nativeKineticPhaseTwo twoPointFourierPhase dot
    fun_prop
  have hOcont : Continuous O := by
    let R (y : Y) := if Good then (Q.sqrtDisc : ℂ) * nativeKineticPhaseTwo T (Dlt y) else 0
    have hr : Continuous R := by
      by_cases h : Good
      · simpa only [R, ite_eq_left h, Function.comp_apply] using (hRate.comp hDlt).const_mul (Q.sqrtDisc : ℂ)
      · simpa only [R, ite_eq_right h] using (continuous_const : Continuous (fun _ : Y => (0 : ℂ)))
    refine (hr.const_mul ((T : ℂ)^2)⁻¹).congr fun y => ?_
    rw [← show (T : ℂ)^2 * O y = R y from hO y, ← mul_assoc,
      inv_mul_cancel₀ hT₂, one_mul]
  have hK (p q : Fin m) : Continuous (fun y => K y p q) := by
    simp only [K, Matrix.of_apply]
    apply continuous_finsetSum
    intro l _
    exact (((continuous_apply (phiIdx l false)).comp
      ((retainedPositionProbe_continuous c L T a _).comp
        ((continuous_apply _).comp (continuous_apply _)))).mul continuous_const).mul
      ((continuous_apply (phiIdx l true)).comp
        ((retainedPositionProbe_continuous c L T a _).comp
          ((continuous_apply _).comp (continuous_apply _))))
  have hF : Continuous F := by
    change Continuous (fun y : Y => O y * J (K y))
    apply hOcont.mul
    unfold J
    refine Continuous.mul ?_ (referenceUV_continuous_covarianceProduct K hK H)
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      (((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
        (continuous_forestEdgeParameters _ _ S)).comp continuous_snd)).mul
        ((hK _ _).comp continuous_fst)
  have images (y : Y) (q : ∀ i, Fin (f i) → ℤ × ℤ) :
      F (fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (q i l)
        | .inr l => Fin.elim0 l) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (q i l)) * F y := by
    let shift k := q (pick k).1 (pick k).2
    let σ (k : Σ i, Fin (f i)) := referenceDensityTorusImageSign (q k.1 k.2)
    have hσ :
        ((∏ i, referenceDensityTorusImageSign (shift (.inl i))) *
          ∏ i, referenceDensityTorusImageSign (shift (.inr (.inl i)))) *
          (∏ i, referenceDensityTorusImageSign (shift (.inr (.inr i)))) =
          ∏ i, ∏ l, referenceDensityTorusImageSign (q i l) := by
      calc
        _ = ∏ k : Fin m ⊕ (Fin m ⊕ Fin 2), σ (pick k) := by
          simp only [Fintype.prod_sum_type, σ, shift, mul_assoc]
        _ = ∏ k : Σ i, Fin (f i), σ k := Fintype.prod_equiv pick _ _ (fun _ => rfl)
        _ = _ := Fintype.prod_sigma' (fun i l => referenceDensityTorusImageSign (q i l))
    have h := nativeCenteredPairHistory_apply_add_images D g 1 L hL j 0 0 S H
      (fun p => (pick (.inl p)).1) (fun p => (pick (.inr (.inl p))).1) χ ψ
      (fun p => pos y (.inl p)) (fun p => pos y (.inr (.inl p))) β
      (fun l => pos y (.inr (.inr l))) (fun l => shift (.inl l)) (fun l => shift (.inr (.inl l)))
      (fun l => shift (.inr (.inr l))) (nativeKineticTestTwo c L)
    simp only [zero_mul, add_zero, mul_one] at h
    rw [hσ] at h
    exact h
  have hTrans (y : Y) (z : ℝ × ℝ) : F (fun i l => y i l+z) = F y := by
    let y' : Y := fun i l => y i l+z
    have hd : Dlt y' = Dlt y := by simp [Dlt, pos, y']
    have hO' : O y' = O y := by
      apply mul_left_cancel₀ hT₂
      rw [hO y', hO y, hd]
    have hK' : K y' = K y := by
      ext p q
      let B := Q.shellMultiplier c j (nativeStepRatio D g j) (if χ p then 1 else -1)
      let A (y : Y) := if χ p = ψ q then
        -(Q.sqrtDisc : ℂ) / (s : ℂ) * torusProbeKernel c L B
          (s⁻¹ • (pos y (.inr (.inl q)) - pos y (.inl p))) else 0
      have hK_eq (y : Y) : K y p q = A y := by
        simpa only [zero_mul, add_zero, mul_one, K, Matrix.of_apply, A, B, c, s, Q, a, T] using
          nativeCenteredRetainedProbe_contract D g 1 hL j 0 0 (χ p) (ψ q)
            (pos y (.inl p)) (pos y (.inr (.inl q)))
      rw [hK_eq y', hK_eq y]
      simp [A, pos, y']
    change F y' = F y
    rw [hFO y', hFO y, hO', hK']
  exact ⟨hF, images, hTrans⟩

/-- Remove the free Haar translation from the signed kinetic history
without altering any of its restored coefficient measures. -/
theorem nativeOrdinaryKineticHistory_pair_eq_pinned
    {n m : ℕ} {f : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool) (root : Fin (n+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := (packet7InitialRadius D/2)*L
    let F := nativeOrdinaryKineticHistoryTest D g L j S H pick χ ψ β
    let I := {i : Fin (n+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (n+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, F y ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      ∫ᵛ y, (∫ z, (T : ℂ)^2 * F (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T))))
        ∂[M; referenceUV_coefficientProduct U] := by
  classical
  intro T F I Z M
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  have hT : 0 < T := Fact.out
  obtain ⟨hF, images, hTrans⟩ :=
    nativeOrdinaryKineticHistory_test_laws D g L hL j hMode S hS H pick χ ψ β
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Y) (T/2)).bddAbove_image hF.norm.continuousOn
  have hBound (y : Y) : ‖F y‖ ≤ B := by
    let y₀ (i : Fin (n+1)) (l : Fin (f i) ⊕ Fin 0) :=
      referenceUV_squareCellLift T (referenceUV_toSquareTorus T (y i l))
    let q (i : Fin (n+1)) (l : Fin (f i)) :=
      referenceUV_liftImageIndex T (y i (.inl l)) (y₀ i (.inl l))
    have hLift : y₀ = fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (q i l)
        | .inr l => Fin.elim0 l := by
      funext i l
      cases l with
      | inl l =>
        exact referenceUV_add_image_of_quotient_eq T _ _ (referenceUV_squareCellLift_quotient T _)
      | inr l => exact Fin.elim0 l
    have he : ‖F y₀‖ = ‖F y‖ := by
      have himage := images y q
      change F (fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (q i l)
        | .inr l => Fin.elim0 l) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (q i l)) * F y at himage
      rw [hLift, himage, norm_mul, norm_prod]
      have hsign (p : ℤ × ℤ) : ‖referenceDensityTorusImageSign p‖ = 1 := by
        unfold referenceDensityTorusImageSign
        split_ifs <;> simp
      simp only [norm_prod, hsign, Finset.prod_const_one, one_mul]
    rw [← he]
    refine hB ⟨y₀, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      referenceUV_squareCellLift_mem_closedBall T (referenceUV_toSquareTorus T (y i l))
  exact centeredHistory_pair_eq_pinned hEven T hT root U F hF.measurable B hBound images hTrans

/-- In the pinned ordinary kinetic test every selected line can be put in its
central square simultaneously. The central region uses the actual
offset of each selected black–white contraction, and the residual
matrix is evaluated on those same coherent translates. -/
theorem nativeOrdinaryKineticHistory_pinnedIntegral_eq_central
    {n m : ℕ} {f : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (H : JetKernelOneStepWickHistories (fun p => (pick (.inl p)).1)
      (fun q => (pick (.inr (.inl q))).1))
    (root : Fin (n+1)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let T := (packet7InitialRadius D/2)*L
    let G := ReferenceUVSquareTorus T
    let S := H.1.val
    let A := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
    let C := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (n+1) // i ≠ root}
    let p := renormalizedAnchorParent A C root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let a (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (i : I) := y (b i).1 (.inl (b i).2) - y (a i).1 (.inl (a i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (z : I → G) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
    let P (z : I → ℝ × ℝ) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
    let edge (z : I → ℝ × ℝ) (i : I) :=
      if fwd i then z i + (off i - P z (p i)) else P z (p i) + (off i - z i)
    let central := {z : I → ℝ × ℝ | ∀ i, ‖edge z i‖ ≤ T/2}
    let F (z : Fin (n+1) → ℝ × ℝ) :=
      (T : ℂ)^2 * nativeOrdinaryKineticHistoryTest D g L j S H.2.val pick χ ψ β
        (fun i l => y i l + z i)
    (∫ z : I → G, F (fun i => referenceUV_squareCellLift T (Z z i))
      ∂Measure.pi (fun _ : I => (volume : Measure G))) =
      ∫ z : I → ℝ × ℝ in central, F (P z) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  classical
  intro T G S A C I p k b a off fwd Z P edge central F
  let rank (i : Fin (n+1)) := A.dist i root
  have hr (i : Fin (n+1)) (hi : i ≠ root) : rank root < rank i := by
    simp only [rank, SimpleGraph.dist_self]
    exact C.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases A C root
  let lift (z : I → G) (i : I) := referencePlanar_coherentTreeLift T root rank p hp fwd (Z z) off i.val
  let μ := Measure.pi (fun _ : I => (volume : Measure G))
  let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  have hμ : MeasurePreserving lift μ (ν.restrict central) := by
    convert referencePlanar_measurePreserving_coherentTreeLift T root 0 rank hr p hp off fwd using 2
    ext z
    simp [edge, P, central, referenceUV_squareCellLift_zero, Set.mem_pi,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩
  have hP : Measurable P := Measurable.of_eval fun v => by
    by_cases hv : v ≠ root
    · simpa only [P, dite_eq_left hv] using (measurable_pi_apply (⟨v, hv⟩ : I))
    · simp only [P, dite_eq_right hv]
      exact measurable_const
  obtain ⟨hcont, himages, _⟩ :=
    nativeOrdinaryKineticHistory_test_laws D g L hL j hMode S H.1.property H.2.val pick χ ψ β
  have hF : Measurable F :=
    (hcont.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun _ => measurable_const.add
        (measurable_pi_apply i))).const_mul _
  have hLift (z : I → G) (i : Fin (n+1)) :
      P (lift z) i = referencePlanar_coherentTreeLift T root rank p hp fwd (Z z) off i := by
    by_cases hi : i = root
    · subst i
      simp [P, Z, referencePlanar_coherentTreeLift_root, referenceUV_squareCellLift_zero]
    · simp only [P, dite_eq_left hi, lift]
  have hsame (z : I → G) : F (P (lift z)) =
      F (fun i => referenceUV_squareCellLift T (Z z i)) := by
    let u (i : Fin (n+1)) := referenceUV_squareCellLift T (Z z i)
    let v := P (lift z)
    let k (i : Fin (n+1)) := referenceUV_liftImageIndex T (u i) (v i)
    have hq (i : Fin (n+1)) : referenceUV_toSquareTorus T (v i) =
        referenceUV_toSquareTorus T (u i) := by
      dsimp only [v, u]
      rw [hLift, referencePlanar_coherentTreeLift_quotient, referenceUV_squareCellLift_quotient]
    have hv (i : Fin (n+1)) : v i = u i + referenceUV_imageDisplacement T (k i) :=
      referenceUV_add_image_of_quotient_eq T _ _ (hq i)
    have hy : (fun i l => y i l + v i) = fun i l => match l with
        | .inl l => (y i (.inl l) + u i) + referenceUV_imageDisplacement T (k i)
        | .inr l => Fin.elim0 l := by
      funext i l
      cases l with
      | inl l => simp only [hv, add_assoc]
      | inr l => exact Fin.elim0 l
    have he := himages
      (fun i l => y i l + u i) (fun i _ => k i)
    rw [Finset.prod_eq_one (fun i _ => even_image_product (hEven i) (k i)), one_mul] at he
    change F v = F u
    unfold F
    rw [hy]
    exact congrArg ((T : ℂ)^2 * ·) he
  calc
    _ = ∫ z, F (P (lift z)) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun z => (hsame z).symm)
    _ = _ := by
      have hf := integral_map (μ := μ) hμ.measurable.aemeasurable (hF.comp hP).aestronglyMeasurable
      rw [hμ.map_eq] at hf
      exact hf.symm

end TiltedIsing.Impl.Reference.Packet7R1
