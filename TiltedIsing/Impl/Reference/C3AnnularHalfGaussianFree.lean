-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularScalarSeries
public import TiltedIsing.Impl.Reference.C3AnnularFourSourceCutoff
import all TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
import TiltedIsing.Impl.Reference.NativeUVInputC3TopCompactBudgets
import Mathlib.Tactic

/-! # Free half-smoothed terms at the original interaction width -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The free upper-band coefficient is independent of the interaction
width. The cutoff profile and the period stay fixed. -/
theorem nativeUVC3TopCoefficient_zeroOrder_eq_of_width
    {q f : ℕ} (L w w' : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (hw' : 0 < w')
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L w hL hw top h M 0 χ α j =
      nativeUVC3TopCoefficient L w' hL hw' top h M 0 χ α j := by
  let a := nativeUVTorusPotential L w hL hw
  let b := nativeUVTorusPotential L w' hL hw'
  have hP (i : Fin (2*0+q)) : referenceUV_barePinnedMeasure (r := 0) L a i =
      referenceUV_barePinnedMeasure (r := 0) L b i := by
    simp only [referenceUV_barePinnedMeasure, Fintype.prod_empty]
  have hA (c : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections 0 q f}) (i : Fin f ⊕ Fin q) :
      referenceUV_bareSelectedCoefficient L a c s i =
        referenceUV_bareSelectedCoefficient L b c s i := by
    unfold referenceUV_bareSelectedCoefficient
    dsimp only
    rw [hP]
  unfold nativeUVC3TopCoefficient
  change referenceUV_symmetrizeCoefficient (nativeUVC3TopOrderedCoefficient (r := 0) L hL a top h M) χ α j =
    referenceUV_symmetrizeCoefficient (nativeUVC3TopOrderedCoefficient (r := 0) L hL b top h M) χ α j
  apply congrArg (fun F => referenceUV_symmetrizeCoefficient F χ α j)
  funext c β i
  unfold nativeUVC3TopOrderedCoefficient
  apply congrArg (fun W : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ =>
    ((↑(Nat.factorial 0) : ℂ) * ↑q.factorial)⁻¹ • W)
  apply Finset.sum_congr rfl
  intro x _
  let read (A : ReferenceUVSelectedCoefficient (ReferenceUVBarePositions 0 q)
      (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (0+q))) :=
    (A.measure.withDensity (fun y => (TiltedIsing.Impl.Grassmann.monomialBasis A.probeSize).coord A.monomial
      (gaussianCovarianceJointCumulant
        (nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
          (A.blackPosition y) (A.whitePosition y))
        (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes y)))))
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor i ∘ A.positions)
  exact congrArg read (hA c x i)

/-- The free full and half smoothing masses have the same compact-width
caps. In the half-smoothed mass the underlying band still has the
original interaction width. -/
theorem nativeUVC3TopTwoSourceFree_halfVariance_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∃ B > 0, ∃ B' > 0,
      ∀ (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : w ∈ K), 1 ≤ L →
      ∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
      ∀ (hv : Continuous (nativeUVTorusPotential L w hL (hpos hw)))
        (hu : Continuous (nativeUVTorusPotential L (w / Real.sqrt 2) hL (div_pos (hpos hw) (by positivity)))),
        let v := nativeUVTorusPotential L w hL (hpos hw)
        let u := nativeUVTorusPotential L (w / Real.sqrt 2) hL (div_pos (hpos hw) (by positivity))
        let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
        let H := nativeUVC3TopSmoothedScalarMass L κ u hu
        let V := nativeUVC3TopTwoSourceDifferenceOrderMass L w hL (hpos hw)
        ∀ A, (A = Y ∨ A = H) →
          V A top ⟨1, by norm_num⟩ h M h 0 ≤ ENNReal.ofReal B * referenceUV_uvNormScale (h : ℤ) ∧
          V A top top' h M M' 0 ≤ ENNReal.ofReal B' * referenceUV_uvNormScale (M : ℤ) := by
  let f (w : ℝ) := w / Real.sqrt 2
  let J := K ∪ f '' K
  have hJ : IsCompact J := hK.union (hK.image (continuous_id.div_const _))
  have hp : J ⊆ Ioi 0 := by
    intro w hw
    rcases hw with hw | ⟨w₀, hw₀, rfl⟩
    · exact hpos hw
    · exact div_pos (hpos hw₀) (by positivity)
  obtain ⟨κ, hκ, _, _, B, hB, B', hB', _, _, _, _, hfree⟩ := nativeUVC3Top_spatialBudgets_on_compact J hJ hp
  refine ⟨κ,hκ,B,hB,B',hB',?_⟩
  intro L w _ hL hw hside top top' h M M' hh hh' hv hu v u Y H V A hA
  rcases hA with rfl | rfl
  · exact hfree w (Or.inl hw) L hL hside top top' h M M' hh hh' hv
  · have hw' : f w ∈ J := Or.inr (Set.mem_image_of_mem f hw)
    have he (t t' : NativeUVC3TopDilation) (m m' : ℕ) :
        V H t t' h m m' 0 =
          nativeUVC3TopSmoothedScalarDifferenceOrderMass L (f w) hL (hp hw') hu t t' h m m' κ 0 := by
      unfold V nativeUVC3TopTwoSourceDifferenceOrderMass nativeUVC3TopSmoothedScalarDifferenceOrderMass
      apply Finset.sum_congr rfl
      intro c _
      dsimp only
      rw [nativeUVC3TopCoefficient_zeroOrder_eq_of_width L w (f w) hL (hpos hw) (hp hw') t h m,
        nativeUVC3TopCoefficient_zeroOrder_eq_of_width L w (f w) hL (hpos hw) (hp hw') t' h m']
    rw [he, he]
    exact hfree (f w) hw' L hL hside top top' h M M' hh hh' hu

end TiltedIsing.Impl.Reference
