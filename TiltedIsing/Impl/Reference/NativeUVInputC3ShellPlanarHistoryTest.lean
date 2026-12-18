-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryExpansion
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarLineIntegrable

/-! # The planar native history with a fixed signed output chart -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Test one planar native BBF history, with the retained output evaluated
on the fixed signed chart and both contracted kernels on the plane. -/
@[expose] noncomputable def nativeUVC3ShellPlanarHistoryTest
    {b q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (b+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) : ℂ :=
  let p (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
  let x (i : Fin q) := p (Fin.castAdd n (Fin.castAdd q i))
  let y (i : Fin q) := p (Fin.castAdd n (Fin.natAdd q i))
  let out : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i : Fin n => p (Fin.natAdd (q+q) i)) Fin.elim0
  let P := referenceUV_bandOccurrenceCovariance (fun ω u =>
    shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-u)) χ ψ x y
  let s := (a.wickSign * (contractionHistorySign H : ℂ)) *
    (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)
  s * nativeUVC3TestedMixedHistory a S H L j F out P P

/-- A measurable retained test gives a measurable fully planar history. -/
theorem nativeUVC3ShellPlanarHistoryTest_measurable
    {b q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (b+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees) (hF : Measurable F) :
    Measurable (nativeUVC3ShellPlanarHistoryTest a e u S H L h χ ψ f g pick j F) := by
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let p (x : X) (k : Fin (q+q+n)) := x (pick k).1 (.inl (pick k).2)
  let o (x : X) : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun i : Fin n => p x (Fin.natAdd (q+q) i)) Fin.elim0
  let C (x : X) := referenceUV_bandOccurrenceCovariance (fun ω u =>
    shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-u)) χ ψ
      (fun i => p x (Fin.castAdd n (Fin.castAdd q i))) (fun i => p x (Fin.castAdd n (Fin.natAdd q i)))
  have he (x : X) : nativeUVC3ShellPlanarHistoryTest a e u S H L h χ ψ f g pick j F x =
      (referenceUV_liftSign (referenceUV_wrapImages L j (o x)) * F (referenceUV_wrapReanchor L j (o x))) *
        referenceUV_markedDensity a id id e (C x) u S H := by
    simp only [nativeUVC3ShellPlanarHistoryTest, referenceUV_markedDensity, nativeUVC3TestedMixedHistory,
      Matrix.submatrix_id_id, map_smul, smul_eq_mul, C, o, p]
    ring
  rw [show nativeUVC3ShellPlanarHistoryTest a e u S H L h χ ψ f g pick j F =
    fun x => (referenceUV_liftSign (referenceUV_wrapImages L j (o x)) * F (referenceUV_wrapReanchor L j (o x))) *
      referenceUV_markedDensity a id id e (C x) u S H from funext he]
  have hp (k : Fin (q+q+n)) : Continuous (fun x : X => p x k) :=
    (continuous_apply _).comp (continuous_apply _)
  have ho : Measurable o := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact (hp _).measurable
    | inr i => exact Fin.elim0 i
  have hC (i l : Fin q) : Continuous (fun x => C x i l) := by
    simp only [C, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
    split
    · exact (nativeUVC3PlanarLine_continuous_integrable h (χ i)).1.neg.comp ((hp _).sub (hp _))
    · exact continuous_const
  exact (((measurable_of_countable referenceUV_liftSign).comp
    ((referenceUV_wrapImages_measurable L j).comp ho)).mul
    (hF.comp ((referenceUV_wrapReanchor_measurable L j).comp ho))).mul
    (referenceUV_markedDensity_continuous a e u C hC S hS H).measurable

end TiltedIsing.Impl.Reference
