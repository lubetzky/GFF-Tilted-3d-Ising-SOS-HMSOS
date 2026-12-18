-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryExpansion
import TiltedIsing.Impl.RG.ReferencePlanarProductCellUnfolding

/-! # Exact unfolding of the rooted history translation integral -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A fixed rooted history unfolds to its planar translation integral once
the mixed integrand is integrable. Every selected line is planar in the
result. The residual entries still use the original torus shell. -/
theorem nativeUVC3MixedHistory_integral_of_integrable
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (S : Finset (ForestPair (Fin (b+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (hH : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex H)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (hM : h ≤ M)
    (root : Fin (b+1)) (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (out : (Fin n ⊕ Fin 0) → ℝ × ℝ) :
    let I := {i : Fin (b+1) // i ≠ root}
    let extend (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let A z i := x i + extend z (a.blackVertex i)
    let B z i := y i + extend z (a.whiteVertex i)
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0
    let O z i := out i + extend z (own i)
    let R z := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ (A z) (B z)
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-u)) χ ψ (A z) (B z)
    let G z := nativeUVC3TestedMixedHistory a S H L j F (O z) (P z) (R z)
    let T z := nativeUVC3TestedMixedHistory a S H L j F (O z) (R z) (R z)
    Integrable G →
    (∫ z : I → ReferenceUVSquareTorus L, T (fun i => referenceUV_squareCellLift L (z i))
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))) =
      ∫ z, G z := by
  classical
  intro I ex A B own O R P G T hG
  let f (z : I → ReferenceUVSquareTorus L) (i : I) := referenceUV_squareCellLift L (z i)
  let cell := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hpres : MeasurePreserving f
      (Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L))))
      ((volume : Measure (I → ℝ × ℝ)).restrict cell) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun _ => referenceUV_squareCellLift_preserving L)
  have hf : MeasurableEmbedding f := by
    let g (z : I → ℝ × ℝ) (i : I) := referenceUV_toSquareTorus L (z i)
    have hg : Measurable g := Measurable.of_eval fun i =>
      (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i)
    have hleft : Function.LeftInverse g f := fun z => funext fun i =>
      referenceUV_squareCellLift_quotient L (z i)
    have hrange : Set.range f = {z | f (g z) = z} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact congrArg f (hleft x)
      · intro hz
        exact ⟨g z, hz⟩
    exact MeasurableEmbedding.of_measurable_inverse hpres.measurable
      (hrange ▸ measurableSet_eq_fun (hpres.measurable.comp hg) measurable_id) hg hleft
  change (∫ z, T (f z) ∂_) = _
  rw [hpres.integral_comp hf T]
  let Z := {γ : Fin (b+1) → ℤ × ℤ // γ root = 0}
  let e : (I → ℤ × ℤ) ≃ Z :=
    { toFun := fun z => ⟨fun i => if hi : i ≠ root then z ⟨i, hi⟩ else 0, by simp⟩
      invFun := fun γ i => γ.val i.val
      left_inv := by intro z; funext i; simp [i.property]
      right_inv := by
        intro γ
        apply Subtype.ext
        funext i
        by_cases hi : i = root
        · subst i; simp [γ.property]
        · simp [hi] }
  have hex (z : I → ℝ × ℝ) (k : I → ℤ × ℤ) (i : Fin (b+1)) :
      ex (z + fun l => referenceUV_imageDisplacement L (k l)) i =
        ex z i + referenceUV_imageDisplacement L ((e k).val i) := by
    by_cases hi : i = root
    · subst i
      simp [ex, e, referenceUV_imageDisplacement, show (0,0) = (0 : ℝ × ℝ) from rfl]
    · simp [ex, e, hi]
  refine Eq.trans ?_ (referencePlanar_integral_productCell_imageSum L hL G hG)
  apply setIntegral_congr_fun
  · exact MeasurableSet.univ_pi (fun _ => Metric.isClosed_closedBall.measurableSet)
  intro z _
  have hpts := (nativeUVC3MixedHistory_imageExpansion a ha hn S hS H hH L hL M h hM root
    χ ψ (A z) (B z) j F (O z)).2
  refine hpts.symm.trans ?_
  rw [← e.tsum_eq]
  apply tsum_congr
  intro k
  simp only [G, O, P, R, A, B, own, hex, add_assoc]
  congr 1
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact Fin.elim0 i

end TiltedIsing.Impl.Reference
