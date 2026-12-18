-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing

/-! # Product integration of several plain directions and restored ordinary vertices -/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- A marked direction keeps its original kernel. An ordinary vertex is
Haar restored on the period of the prepared window. -/
def stagedVertexMeasure {w : Window} {r : ℕ} (tt : Fin r → StagedTerm w)
    (ordinary : Fin r → Bool) (i : Fin r) : VM (tt i).f 0 := by
  letI : Fact (0 < stagedTorus w) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  exact if ordinary i then referenceUV_restoreCoefficient (stagedTorus w) (tt i).kernel
    else (tt i).kernel

/-- Each direction or ordinary input has finite variation on its own carrier. -/
theorem stagedVertexMeasure_finite {w : Window} {r : ℕ} (tt : Fin r → StagedTerm w)
    (ordinary : Fin r → Bool) (i : Fin r) :
    IsFiniteMeasure (stagedVertexMeasure tt ordinary i).variation := by
  let : Fact (0 < stagedTorus w) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure (tt i).kernel.variation := (tt i).finite_variation
  unfold stagedVertexMeasure
  cases h : ordinary i with
  | false => simpa only [h, Bool.false_eq_true, ite_false] using (tt i).finite_variation
  | true =>
    simp only [h, ite_true]
    exact isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le (stagedTorus w) (tt i).kernel)

/-- A multilinear coordinate test on ordinary and localized slots is the
signed integral of the pointwise test against their product measure. -/
theorem stagedMultilinearTest_selectedVertices_eq_integral (w : Window)
    {r : ℕ} (tt : Fin r → StagedTerm w) (ordinary : Fin r → Bool)
    (test : MultilinearMap ℂ (fun _ : Fin r => PreparedCoords w) ℂ) :
    let v (i : Fin r) (x : Pos (tt i).f 0) : PreparedCoords w :=
      fun U => (basis _).coord U (stagedWedge w (tt i).β (tt i).rdirs (x ∘ Sum.inl))
    test
      (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value) =
      (∏ i, (tt i).coeff) * ∫ᵛ x, test (fun i => v i (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedVertexMeasure tt ordinary)] := by
  classical
  intro v
  let μ := stagedVertexMeasure tt ordinary
  let hFinite (i : Fin r) : IsFiniteMeasure (μ i).variation :=
    stagedVertexMeasure_finite tt ordinary i
  let b := Pi.basisFun ℂ (Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
  have hb (a : PreparedCoords w) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
      b.coord U a = a U := Pi.basisFun_repr ℂ _ a U
  have hInt (i : Fin r) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
      (μ i).Integrable (fun x => b.coord U (v i x)) := by
    obtain ⟨hm, B, hB⟩ := stagedWedge_coord_measurable_bounded w (tt i).β (tt i).rdirs U
    simp only [hb]
    exact Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  let a (i : Fin r) : PreparedCoords w := fun U =>
    ∫ᵛ x, v i x U ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]
  have hPair := referenceUV_coefficientProduct_pair_multilinear μ b
    test v hInt
  simp only [hb] at hPair
  have hSum (i : Fin r) :
      (∑ U, (∫ᵛ x, v i x U ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b U) = a i := by
    change (∑ U, a i U • b U) = a i
    simpa only [b, Pi.basisFun_repr] using b.sum_repr (a i)
  simp only [hSum] at hPair
  have ha : (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value) =
      fun i => (tt i).coeff • a i := by
    funext i U
    cases h : ordinary i with
    | false =>
      simp only [h, Bool.false_eq_true, ite_false, StagedTerm.value, Pi.smul_apply,
        smul_eq_mul, a, μ, stagedVertexMeasure]
      rfl
    | true =>
      simp only [h, ite_true, Pi.smul_apply, smul_eq_mul, StagedTerm.ordinaryValue,
        TwoRun.finiteWindowTransferWord_coord, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        a, μ, stagedVertexMeasure]
      rfl
  rw [ha, MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  exact hPair.symm

/-- A coordinate of the mixed cumulant with the prescribed ordinary slots is a joint signed integral
of the pointwise cumulant. The logarithmic normalization remains inside the
staged multilinear form, and the coefficients of the input words factor out. -/
theorem stagedCumulantTest_selectedVertices_eq_integral (w : Window) (g : ℝ) (j : ℕ)
    {r : ℕ} (tt : Fin r → StagedTerm w) (ordinary : Fin r → Bool)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    let v (i : Fin r) (x : Pos (tt i).f 0) : PreparedCoords w :=
      fun U => (basis _).coord U (stagedWedge w (tt i).β (tt i).rdirs (x ∘ Sum.inl))
    stagedCumulantTest w g j S r
      (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value) =
      (∏ i, (tt i).coeff) * ∫ᵛ x, stagedCumulantTest w g j S r (fun i => v i (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedVertexMeasure tt ordinary)] :=
  stagedMultilinearTest_selectedVertices_eq_integral w tt ordinary (stagedCumulantTest w g j S r)

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
