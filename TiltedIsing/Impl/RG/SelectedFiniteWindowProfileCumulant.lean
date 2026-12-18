-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.ReferenceUVContractionProduct

/-! # Joint signed integral of the finite-window source-tested vertices -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Independent restored vertices can be source-tested before or after
forming their signed cumulant. Each vertex carries its own source test,
so this applies to both allocations of the ordered marks. The covariance
is the one used by the actual prepared finite window. -/
theorem packet8_finiteWindow_profileCumulant_eq_integral
    (w : Window) (g : ℝ) (j : ℕ) {k : ℕ} {f m : Fin k → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (G : ∀ i, ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) → ℂ)
    (hG : ∀ i, Measurable (G i)) (B : Fin k → ℝ) (hB : ∀ i y, ‖G i y‖ ≤ B i)
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (P.shellCovariance c w.L j (zAt w g j))
    let W i (y : (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ (f i)
        (fun l => nativeOrdinaryOccurrenceJet c w.L T a (β i l) (dirs i l) (y (.inl l)))
    let μ i := referenceUV_restoreCoefficient T (U i)
    let V i := ∑ u : Finset (Fin (4 * irDim c w.L)),
      (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis _ u
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (V i))))) =
      ∫ᵛ y, (∏ i, G i (y i)) *
        read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (W i (y i))))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] := by
  classical
  intro c P T a C W μ V
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let allFinite (i : Fin k) : IsFiniteMeasure (μ i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let b := basis (irDim c w.L)
  let F := centeredCumulantTest (n := k) C read
  let W' i y := G i y • W i y
  have hInt (i : Fin k) (u : Finset (Fin (4 * irDim c w.L))) :
      (μ i).Integrable (fun y => b.coord u (W' i y)) := by
    obtain ⟨hm, K, hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a
      (b.coord u) (β i) (dirs i)
    have hTest : Measurable (fun y => b.coord u (W i y)) :=
      hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin (f i) ⊕ Fin (m i)))
    change (μ i).Integrable (fun y => b.coord u (G i y • W i y))
    simp only [map_smul, smul_eq_mul]
    refine Integrable.of_bound ((hG i).mul hTest).aestronglyMeasurable
      (max 0 (B i) * max 0 K) (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul ((hB i y).trans (le_max_right _ _))
      ((hK (y ∘ Sum.inl)).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
  have h := referenceUV_coefficientProduct_pair_multilinear μ b F W' hInt
  simpa only [W', F.map_smul_univ, smul_eq_mul, map_smul, F, b, centeredCumulantTest_apply, V] using h.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
