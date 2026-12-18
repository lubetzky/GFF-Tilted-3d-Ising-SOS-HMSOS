-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowPartition
import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # Nonvanishing from the finite-window rooted activity bound -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarWindowSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem vacuumPlanarInput_support_nonempty (P : TorusFirstTreesPlanarInput) :
    P.support.Nonempty := by
  cases P with
  | inl P =>
    obtain ⟨e,he⟩ := P.nonempty
    refine ⟨e.1, ?_⟩
    change e.1 ∈ rgPlanarPatternSupportFinset P
    rw [← Finset.mem_coe, rgPlanarPatternSupportFinset_coe]
    exact ⟨e,he,Or.inl rfl⟩
  | inr e => exact ⟨e.val.1, by simp [TorusFirstTreesPlanarInput.support]⟩

/-- Root the original finite-window logarithmic series at a triangle
of its first endpoint. This gives absolute convergence over the
connected orders, with one volume factor. -/
theorem vacuumPlanarWindow_logOrders_mass_of_activity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (window : Finset HexVertex) (A : Finset TorusFirstTreesPlanarInput)
    (hA : ∀ P ∈ A, P.support ⊆ window)
    {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1)
    (amp : TorusFirstTreesPlanarInput → ℂ)
    (hamp : ∀ P ∈ A, ‖amp P‖ ≤ ∑ c, (if P.isRight then a else 1) *
      vacuumPlanarSplitCoefficient Q K.weights c P) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let act P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun i l => f (site i - site l)
    let X := ∑ P ∈ A, vacuumPlanarWindowInput loc amp P
    let c := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X)
    (∑' k, ENNReal.ofReal ‖c (k+1)‖) ≤ ∑ x ∈ window,
      firstTreePatternSeries TorusFirstTreesPlanarInput.support act (vacuumPlanarAbsorbedLine f) x := by
  classical
  intro f act C X c
  let term (k : ℕ) (P : Fin (k+1) → TorusFirstTreesPlanarInput) :=
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act (vacuumPlanarAbsorbedLine f) P /
      ((k+1).factorial : ℝ≥0∞)
  have hterm (k : ℕ) (P : Fin (k+1) → A) :
      ENNReal.ofReal ‖((k+1).factorial : ℂ)⁻¹ *
        firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
          (fun i => vacuumPlanarWindowInput loc amp (P i).val)‖ ≤ term k (Subtype.val ∘ P) := by
    let p := Subtype.val ∘ P
    let word := vacuumBarePlanarWords p
    let label := firstTreeInputSlotLabel word
    have hmem i : label i ∈ window := by
      let slot := firstTreeInputSlotEnum word i
      apply hA (p slot.1) (P slot.1).property
      apply (vacuumPlanar_bareWords_mem_iff_support p slot.1 (label i)).mp
      exact List.get_mem _ _
    have hC : C.submatrix (loc ∘ label) (loc ∘ label) =
        (fun i l => f (torusFirstStepModeCoordinates (label i).1 -
          torusFirstStepModeCoordinates (label l).1)) := by
      ext i l
      exact congrArg f (congrArg₂ Sub.sub (hsite _ (hmem i)) (hsite _ (hmem l)))
    change ENNReal.ofReal ‖((k+1).factorial : ℂ)⁻¹ *
      firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
        (fun v => vacuumPlanarWindowInput loc amp (p v))‖ ≤ term k p
    rw [vacuumPlanarWindow_cumulant_eq_histories C loc amp p]
    rw [show C.submatrix (loc ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords p))
      (loc ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords p)) = _ from hC,
      ← mul_assoc, ← tsum_mul_left]
    apply le_trans _ (vacuumPlanar_windowTupleHistoryMass_le_of_localMass Q S O j K hK u W B hGram
      L M m a hm ha hdet hlocal hmass p (amp ∘ p) (fun v => hamp (p v) (P v).property))
    rw [tsum_fintype, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  calc
    _ ≤ ∑' k : ℕ, ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
        if (p 0).support ⊆ window then
          firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act
            (vacuumPlanarAbsorbedLine f) p / (k.factorial : ℝ≥0∞) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [show c (k+1) = _ from vacuumPlanarWindow_logOrder_eq_cumulants C loc amp A]
      let F (P : Fin (k+1) → A) := ((k+1).factorial : ℂ)⁻¹ *
        firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
          (fun i => vacuumPlanarWindowInput loc amp (P i).val)
      let g (p : Fin (k+1) → TorusFirstTreesPlanarInput) :=
        if (p 0).support ⊆ window then firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support
          act (vacuumPlanarAbsorbedLine f) p / (k.factorial : ℝ≥0∞) else 0
      have hinj : Function.Injective (fun P : Fin (k+1) → A => (Subtype.val ∘ P)) := by
        intro P P' h
        funext i
        exact Subtype.ext (congrFun h i)
      calc
        ENNReal.ofReal ‖∑ P, F P‖ ≤ ∑ P, ENNReal.ofReal ‖F P‖ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
        _ ≤ ∑ P, g (Subtype.val ∘ P) := by
          apply Finset.sum_le_sum
          intro P _
          rw [show g (Subtype.val ∘ P) = _ from ite_eq_left (hA _ (P 0).property)]
          apply (hterm k P).trans
          exact ENNReal.div_le_div_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)) _
        _ ≤ ∑' p, g p := by
          have heq : (∑' P : Fin (k+1) → A, g (Subtype.val ∘ P)) =
              ∑ P : Fin (k+1) → A, g (Subtype.val ∘ P) := tsum_fintype _
          exact heq.symm.le.trans (ENNReal.tsum_comp_le_tsum_of_injective hinj g)
    _ ≤ _ := firstTreePatternTupleWeight_window_le _ _ _ window vacuumPlanarInput_support_nonempty

/-- The unnormalized Gaussian exponential moment in a window is the
exponential of its scalar connected orders. The normalization of the
Gaussian gives the constant term one, even for singular covariance. -/
theorem vacuumPlanarWindow_moment_eq_exp_of_logOrderMass
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (X : Algebra n) :
    let f := gaussianCovarianceFunctional C
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries f X)
    (∑' k, ENNReal.ofReal ‖c (k+1)‖) ≠ ⊤ →
    f (NormedSpace.exp X) = Complex.exp (∑' k, c k) := by
  intro f c hmass
  have htail : Summable (fun k => ‖c (k+1)‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hmass
  have hs : Summable (fun k => ‖c k‖) := (summable_nat_add_iff 1).mp htail
  have hone : f 1 = 1 := by
    rw [show f = gaussianCovarianceFunctional C from rfl, gaussianCovarianceFunctional,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, gaussianExpectationLinearMap_apply,
      gaussianExpectation_one]
  rw [Complex.exp_eq_exp_ℂ]
  exact (firstSourceFunctional_exp_log_of_summable f.toContinuousLinearMap hone X hs).symm

end TiltedIsing.Impl.RG.Packet3

