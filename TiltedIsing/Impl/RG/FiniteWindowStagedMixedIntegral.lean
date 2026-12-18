-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing

/-! # Product integration for a plain direction and restored ordinary vertices -/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Slot zero keeps its original kernel. Each ordinary slot is integrated against
its Haar restoration at the period of the prepared window. -/
def stagedMixedVertexMeasure {w : Window} {r : ℕ} (t₀ : StagedTerm w)
    (τ : Fin r → StagedTerm w) (i : Fin (r + 1)) : VM (((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) i).f) 0 := by
  letI : Fact (0 < stagedTorus w) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  exact Fin.cases t₀.kernel (fun k => referenceUV_restoreCoefficient (stagedTorus w) (τ k).kernel) i

/-- The plain root measure and each restored ordinary measure have finite variation. -/
theorem stagedMixedVertexMeasure_finite {w : Window} {r : ℕ} (t₀ : StagedTerm w)
    (τ : Fin r → StagedTerm w) (i : Fin (r + 1)) :
    IsFiniteMeasure (stagedMixedVertexMeasure t₀ τ i).variation := by
  let : Fact (0 < stagedTorus w) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · change IsFiniteMeasure t₀.kernel.variation
    exact t₀.finite_variation
  · change IsFiniteMeasure (referenceUV_restoreCoefficient (stagedTorus w) (τ k).kernel).variation
    let : IsFiniteMeasure (τ k).kernel.variation := (τ k).finite_variation
    exact isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le (stagedTorus w) (τ k).kernel)

/-- A coordinate of the mixed cumulant at slot zero is a joint signed integral
of the pointwise cumulant. The logarithmic normalization remains inside the
staged multilinear form, and the coefficients of the input words factor out. -/
theorem stagedCumulantTest_mixed_cons_eq_integral (w : Window) (g : ℝ) (j : ℕ)
    {r : ℕ} (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    let tt : Fin (r + 1) → StagedTerm w := Fin.cons t₀ τ
    let v (i : Fin (r + 1)) (x : Pos (tt i).f 0) : PreparedCoords w :=
      fun U => (basis _).coord U (stagedWedge w (tt i).β (tt i).rdirs (x ∘ Sum.inl))
    stagedCumulantTest w g j S (r + 1)
      (Fin.cons t₀.value (fun k => (τ k).ordinaryValue)) =
      (∏ i, (tt i).coeff) * ∫ᵛ x, stagedCumulantTest w g j S (r + 1) (fun i => v i (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ τ)] := by
  classical
  intro tt v
  let μ := stagedMixedVertexMeasure t₀ τ
  let hFinite (i : Fin (r + 1)) : IsFiniteMeasure (μ i).variation :=
    stagedMixedVertexMeasure_finite t₀ τ i
  let b := Pi.basisFun ℂ (Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
  have hb (a : PreparedCoords w) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
      b.coord U a = a U := Pi.basisFun_repr ℂ _ a U
  have hInt (i : Fin (r + 1)) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
      (μ i).Integrable (fun x => b.coord U (v i x)) := by
    obtain ⟨hm, B, hB⟩ := stagedWedge_coord_measurable_bounded w (tt i).β (tt i).rdirs U
    simp only [hb]
    exact Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  let a (i : Fin (r + 1)) : PreparedCoords w := fun U =>
    ∫ᵛ x, v i x U ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]
  have hPair := referenceUV_coefficientProduct_pair_multilinear μ b
    (stagedCumulantTest w g j S (r + 1)) v hInt
  simp only [hb] at hPair
  have hSum (i : Fin (r + 1)) :
      (∑ U, (∫ᵛ x, v i x U ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b U) = a i := by
    change (∑ U, a i U • b U) = a i
    simpa only [b, Pi.basisFun_repr] using b.sum_repr (a i)
  simp only [hSum] at hPair
  have ha : (Fin.cons t₀.value (fun k => (τ k).ordinaryValue) : Fin (r + 1) → PreparedCoords w) =
      fun i => (tt i).coeff • a i := by
    funext i U
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, StagedTerm.ordinaryValue,
        TwoRun.finiteWindowTransferWord_coord, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        a, μ, stagedMixedVertexMeasure]
      rfl
  rw [ha, MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  exact hPair.symm

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
