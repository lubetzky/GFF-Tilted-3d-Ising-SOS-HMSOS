-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootPlacement
import TiltedIsing.Impl.Reference.LabelledPeriodSigns
import TiltedIsing.Impl.Reference.PlaneVectorFubini

/-! # Haar pairing on the fully contracted scalar -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The scaled scalar root of a tuple is bounded by the absolute integral
over the specified ordinary slots, with the original coefficient factors
and kernel variations. The incoming direction slots stay localized. -/
theorem stagedSelectedVertices_scalar_le_of_HaarMass_withCovariance
    (w : Window) (cov : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) {r p : ℕ}
    (tt : Fin r → StagedTerm w) (o : Fin p ↪ Fin r) (c : ℂ) (K : ℝ≥0∞) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let V :=
      nativeOrdinaryPlacedJetWord (packet7InitialRadius w.D) w.L T (stagedFieldUnit w)
        (fun i => (tt i).β) (fun i => (tt i).rdirs) (fun _ _ => none)
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim (packet7InitialRadius w.D) w.L))
    let F (y : ∀ i, Pos (tt i).f 0) := scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal cov) (fun i => V i (y i))))
    let ord (i : Fin r) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (∀ (y : ∀ i, Pos (tt i).f 0), (∫⁻ a : Fin p → ReferenceUVSquareTorus T,
      ‖F (fun i l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o a i))‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤ K) →
    ‖c * stagedCumulantTestWithCovariance w cov ∅ r
      (fun i => if ord i then (tt i).ordinaryValue else (tt i).value)‖ₑ ≤
      ‖c * ((r.factorial : ℂ)⁻¹)‖ₑ * (K * ∏ i, ‖(tt i).coeff‖ₑ * (tt i).kernel.variation Set.univ) := by
  classical
  intro T V F ord hMass
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let Ŵ (y : ∀ i, Pos (tt i).f 0) (i : Fin r) :=
    stagedWedge w (tt i).β (tt i).rdirs (y i ∘ Sum.inl)
  let X (y : ∀ i, Pos (tt i).f 0) (i : Fin r) : PreparedCoords w :=
    fun U => (basis _).coord U (Ŵ y i)
  let D := stagedCumulantTestWithCovariance w cov ∅ r
  have hShell (y) (i) : packet9ShellOfCoordinates (X y i) = Ŵ y i := by
    apply (basis _).repr.injective
    apply Finsupp.ext
    intro U
    exact stagedShell_coord w (X y i) U
  have hTest (y) : D (X y) = ((r.factorial : ℂ)⁻¹) * F y := by
    rw [show D = stagedCumulantTestWithCovariance w cov ∅ r from rfl, stagedCumulantTestWithCovariance_apply]
    simp only [hShell]
    exact congrArg (((r.factorial : ℂ)⁻¹) * ·)
      (stagedWedge_scalarCumulant_eq_emptyPlacement w cov tt y)
  have hF (y) : F y = (r.factorial : ℂ) * D (X y) := by
    rw [hTest, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero r), one_mul]
  let U := Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))
  let b := Pi.basisFun ℂ U
  obtain ⟨C, hCX⟩ : ∃ C : Fin r → U → ℝ, ∀ i S,
      Measurable (fun y => X y i S) ∧ ∀ y, ‖X y i S‖ ≤ C i S := by
    choose hm C hC using fun (i : Fin r) (S : U) =>
      stagedWedge_coord_measurable_bounded w (tt i).β (tt i).rdirs S
    exact ⟨C, fun i S => ⟨(hm i S).comp (measurable_pi_apply i), fun y => hC i S _⟩⟩
  have hSum (y) : D (X y) = ∑ a : Fin r → U,
      (∏ i, X y i (a i)) * D (fun i => b (a i)) := by
    have he (i) : (∑ S, X y i S • b S) = X y i := by
      simpa only [b, Pi.basisFun_repr] using b.sum_repr (X y i)
    calc
      _ = D (fun i => ∑ S, X y i S • b S) := congrArg D (funext he).symm
      _ = _ := by
        rw [D.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl
  have hMeas : Measurable F := by
    have hEq : F = fun y => (r.factorial : ℂ) * ∑ a : Fin r → U,
        (∏ i, X y i (a i)) * D (fun i => b (a i)) := funext fun y => by rw [hF, hSum]
    rw [hEq]
    exact measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      (Finset.measurable_prod _ fun i _ => (hCX i (a i)).1).mul measurable_const)
  let B := (r.factorial : ℝ) *
    ∑ a : Fin r → U, (∏ i, max 0 (C i (a i))) * ‖D (fun i => b (a i))‖
  have hBound (y) : ‖F y‖ ≤ B := by
    rw [hF, hSum, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_mul, norm_prod]
    gcongr with i
    exact ((hCX i (a i)).2 y).trans (le_max_right _ _)
  have hImage (y) (k : ∀ i, Fin (tt i).f ⊕ Fin 0 → ℤ × ℤ) :
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, referenceUV_liftSign (k i)) * F y := by
    have he (i) : Ŵ (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) i =
        referenceUV_liftSign (k i) • Ŵ y i := by
      have hT : 0 < stagedTorus w := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
      simp only [Ŵ, stagedWedge, stagedJet, Function.comp_apply, T,
        nativeOrdinaryOccurrenceJet_add_image _ _ _ hT,
        AlternatingMap.map_smul_univ, referenceUV_liftSign]
    have hX : X (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        fun i => referenceUV_liftSign (k i) • X y i := by
      funext i S
      simp only [X, he, map_smul, Pi.smul_apply]
    rw [hF, hF, hX, MultilinearMap.map_smul_univ, smul_eq_mul]
    ring
  have hPair := stagedVertexMeasure_scalar_le_of_ordinaryShifts w tt o F hMeas B hBound hImage K hMass
  let μ := referenceUV_coefficientProduct (stagedVertexMeasure tt ord)
  letI : ∀ i, IsFiniteMeasure (stagedVertexMeasure tt ord i).variation :=
    stagedVertexMeasure_finite tt ord
  letI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  have hInt : μ.Integrable F := Integrable.of_bound hMeas.aestronglyMeasurable B (.of_forall hBound)
  rw [stagedCumulantTestWithCovariance_selectedVertices_scalar_eq_emptyPlacement]
  change ‖c * ((∏ i, (tt i).coeff) * ∫ᵛ y, ((r.factorial : ℂ)⁻¹) * F y
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ])‖ₑ ≤ _
  rw [vectorIntegral_const_mul μ _ _ hMeas hInt]
  have hProd : ‖∏ i, (tt i).coeff‖ₑ = ∏ i, ‖(tt i).coeff‖ₑ := by
    simp only [← ofReal_norm, norm_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _
  simp only [enorm_mul, hProd, Finset.prod_mul_distrib]
  calc
    _ = (‖c‖ₑ * ‖((r.factorial : ℂ)⁻¹)‖ₑ) * ((∏ i, ‖(tt i).coeff‖ₑ) *
      ‖∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ) := by ac_rfl
    _ ≤ _ := by
      have h := mul_le_mul' (le_refl (∏ i, ‖(tt i).coeff‖ₑ)) hPair
      exact mul_le_mul' le_rfl (h.trans_eq (by ac_rfl))

/-- The scaled scalar root of a tuple is bounded by the absolute integral
over the specified ordinary slots, with the original coefficient factors
and kernel variations. The incoming direction slots stay localized. -/
theorem stagedSelectedVertices_scalar_le_of_HaarMass
    (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin r → StagedTerm w) (o : Fin p ↪ Fin r) (c : ℂ) (K : ℝ≥0∞) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let V :=
      nativeOrdinaryPlacedJetWord (packet7InitialRadius w.D) w.L T (stagedFieldUnit w)
        (fun i => (tt i).β) (fun i => (tt i).rdirs) (fun _ _ => none)
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim (packet7InitialRadius w.D) w.L))
    let F (y : ∀ i, Pos (tt i).f 0) := scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedStepCov w g j)) (fun i => V i (y i))))
    let ord (i : Fin r) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (∀ (y : ∀ i, Pos (tt i).f 0), (∫⁻ a : Fin p → ReferenceUVSquareTorus T,
      ‖F (fun i l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o a i))‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤ K) →
    ‖c * stagedCumulantTest w g j ∅ r
      (fun i => if ord i then (tt i).ordinaryValue else (tt i).value)‖ₑ ≤
      ‖c * ((r.factorial : ℂ)⁻¹)‖ₑ * (K * ∏ i, ‖(tt i).coeff‖ₑ * (tt i).kernel.variation Set.univ) :=
  stagedSelectedVertices_scalar_le_of_HaarMass_withCovariance w (stagedStepCov w g j) tt o c K

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
