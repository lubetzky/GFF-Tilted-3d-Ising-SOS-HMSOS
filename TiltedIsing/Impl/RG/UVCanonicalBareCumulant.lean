-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeBareVertex
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import Mathlib.Tactic

/-! # Common integrated bare input of the two UV readouts -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open Grassmann

/-- Reindex the canonical finite Taylor cumulant to the integrated bare
spatial vertices of the pinned measures. The source labels retain their
order and their positive Fourier test. -/
theorem packet9UV_canonicalCumulant_eq_bareSpatialCumulant
    {r m d : ℕ} (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (M : ℕ)
    (v : ReferenceUVSquareTorus T → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin m → Bool) (n : Fin m → ℤ × ℤ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode T hT M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode T hT M))) ℂ)
    (B : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode T hT M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let V (i : Fin (m+r)) :=
      if hi : i.val < r then referenceDensityTorusInteraction T hT M 1
        (referenceUV_potentialFourier T v)
      else
        let j : Fin m := ⟨i.val-r, by omega⟩
        ∫ z : ReferenceUVSquareTorus T, referenceUV_densityPhase T (-n j) z •
          referenceUV_densityOnTorus T hT M (χ j) z
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let X (i : Fin (r+m)) := ∫ z, referenceUV_bareSpatialVertex T hT M v χ
      (fun a => referenceUV_sourceFourierTest T (n a)) i z
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r m i => cell)
    gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution B (V i)) =
      gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution B (X i)) := by
  intro V cell X
  let e : Fin (m+r) ≃ Fin (r+m) := finCongr (Nat.add_comm m r)
  have he : V = X ∘ e := by
    funext i
    by_cases h : i.val < r
    · let j : Fin r := ⟨i.val, h⟩
      have hj : e i = finSumFinEquiv (Sum.inl j) := by
        apply Fin.ext
        rfl
      simp only [Function.comp_apply, hj, V, dite_eq_left h]
      exact (packet9UV_canonicalVertex_eq_bareSpatialIntegral T hT M v hv hev χ n
        (Sum.inl j)).symm
    · let j : Fin m := ⟨i.val-r, by omega⟩
      have hj : e i = finSumFinEquiv (Sum.inr j) := by
        apply Fin.ext
        change i.val = r + (i.val-r)
        omega
      simp only [Function.comp_apply, hj, V, dite_eq_right h]
      exact (packet9UV_canonicalVertex_eq_bareSpatialIntegral T hT M v hv hev χ n
        (Sum.inr j)).symm
  have hX : ∀ i, GrassmannEven (X i) := fun i =>
    (referenceUV_bareSpatialVertex_integrable_even T hT M v hv χ
      (fun a => referenceUV_sourceFourierTest T (n a))
      (fun a => referenceUV_sourceFourierTest_continuous T (n a)) i).2
  rw [he]
  exact referenceUV_gaussianCovarianceJointCumulant_equiv C
    (fun i => referenceUV_externalSubstitution B (X i))
    (fun i j => ((hX i).commute (X j)).map (referenceUV_externalSubstitution B)) e

end TiltedIsing.Impl.RG.Weak51
