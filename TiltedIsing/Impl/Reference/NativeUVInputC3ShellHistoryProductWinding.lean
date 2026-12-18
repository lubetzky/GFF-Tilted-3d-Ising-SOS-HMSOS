-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryRootedWinding
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryWindingMass
import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryLimit
import all TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.RG.FirstTreesCumulant
import TiltedIsing.Impl.RG.TruncatedExpectationNode

/-! # Integrating the weighted native residual error over the signed children -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

set_option backward.isDefEq.respectTransparency false in
private theorem rootedHistory_integrable_measurable
    {b q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M h : ℕ)
    (root : Fin (b+1)) (χ ψ : Fin q → Bool)
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hFb : ∀ x, ‖F x‖ ≤ K)
    (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation] :
    let S := H.1.val
    let hist := H.2.val
    let I := {i : Fin (b+1) // i ≠ root}
    let ZT (z : I → ReferenceUVSquareTorus L) (i : Fin (b+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let ZP (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let T (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      ∫ z, nativeUVC3ShellHistoryTest a e u S hist L hL M (h+1 : ℕ) χ ψ
        f g pick Fin.elim0 j F (fun i l => v i l + ZT z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))
    let P (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      ∫ z : I → ℝ × ℝ, nativeUVC3ShellPlanarHistoryTest a e u S hist L (h+1 : ℕ) χ ψ
        f g pick j F (fun i l => v i l + ZP z i)
    (referenceUV_coefficientProduct ν).Integrable T ∧ Measurable P := by
  intro S hist I ZT ZP T P
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let Y := I → ReferenceUVSquareTorus L
  let Q := referenceUV_coefficientProduct ν
  haveI : IsFiniteMeasure Q.variation := referenceUV_coefficientProduct_finite ν
  have hZT (i : Fin (b+1)) : Measurable (fun z : Y => ZT z i) := by
    apply (referenceUV_squareCellLift_measurable L).comp
    by_cases hi : i ≠ root
    · simpa only [ZT, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : I))
    · simpa only [ZT, dite_eq_right hi] using
        (measurable_const (a := (0 : ReferenceUVSquareTorus L)))
  have hZP (i : Fin (b+1)) : Measurable (fun z : I → ℝ × ℝ => ZP z i) := by
    unfold ZP
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hshift {V : Type} [MeasurableSpace V] (Z : V → Fin (b+1) → ℝ × ℝ)
      (hZ : ∀ i, Measurable (fun z => Z z i)) :
      Measurable (fun p : X × V => fun i l => p.1 i l + Z p.2 i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun l => by
      have hp : Measurable (fun x : X => x i l) := (measurable_pi_apply l).comp (measurable_pi_apply i)
      exact (hp.comp measurable_fst).add ((hZ i).comp measurable_snd)
  let GT := nativeUVC3ShellHistoryTest a e u S hist L hL M
    (h+1 : ℕ) χ ψ f g pick Fin.elim0 j F
  let GP := nativeUVC3ShellPlanarHistoryTest a e u S hist L (h+1 : ℕ) χ ψ f g pick j F
  obtain ⟨hTm, Ct, hCt⟩ := nativeUVC3ShellHistoryTest_measurable_bounded a e u S hist L hL M
    (h+1 : ℕ) χ ψ f g pick Fin.elim0 j F H.1.property hF K hFb
  let ET (p : X × Y) := GT (fun i l => p.1 i l + ZT p.2 i)
  let EP (p : X × (I → ℝ × ℝ)) := GP (fun i l => p.1 i l + ZP p.2 i)
  let η := Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))
  have hET : Measurable ET := hTm.comp (hshift (V := Y) ZT hZT)
  have hCT (p : X × Y) : ‖ET p‖ ≤ Ct := hCt _
  have hT : Q.Integrable T := by
    change Q.Integrable (fun x => ∫ z, ET (x,z) ∂η)
    exact bounded_history_integrable Q (η := η) ET Ct hET hCT
  have hp : Measurable GP := nativeUVC3ShellPlanarHistoryTest_measurable a e u S hist L (h+1 : ℕ) χ ψ
    f g pick j F H.1.property hF
  let shiftP (p : X × (I → ℝ × ℝ)) := fun i l => p.1 i l + ZP p.2 i
  have hp₀ : Measurable shiftP := hshift ZP hZP
  have hEP : Measurable EP := by
    change Measurable (GP ∘ shiftP)
    exact hp.comp hp₀
  have hP : Measurable P := by
    change Measurable (fun x => ∫ z, EP (x,z) ∂volume)
    exact hEP.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  exact ⟨hT, hP⟩

set_option backward.isDefEq.respectTransparency false in
/-- The weighted winding bound survives pairing the actual native and
planar rooted histories against a common signed product of plane children. -/
theorem nativeUVC3ShellHistoryProduct_winding_le :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧
    ∀ {b q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n)),
    (∀ v, Even (a.words v).length) → Even n →
    ∀ (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ (M h : ℕ), h+1 ≤ M → ∀ (root : Fin (b+1)) (χ ψ : Fin q → Bool)
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)),
    (∀ k, a.owner k = (pick k).1) → (∀ i, 0 < f i + g i) →
    ∀ (κ : ℝ), 0 ≤ κ → κ ≤ δ →
    ∀ (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ), Measurable F →
    ∀ K : ℝ, 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight L κ x) →
    ∀ (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation],
      let mass (i : Fin (b+1)) := ∫⁻ x, referencePlanar_steinerWeight (κ+c/2) x ∂(ν i).variation
      (∀ i, mass i < ⊤) →
      let S := H.1.val
      let hist := H.2.val
      let I := {i : Fin (b+1) // i ≠ root}
      let ZT (z : I → ReferenceUVSquareTorus L) (i : Fin (b+1)) :=
        referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
      let ZP (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
      let mul := ContinuousLinearMap.mul ℝ ℂ
      let T (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
        ∫ z, nativeUVC3ShellHistoryTest a e u S hist L hL M (h+1 : ℕ) χ ψ
          f g pick Fin.elim0 j F (fun i l => v i l + ZT z i)
          ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))
      let P (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
        ∫ z : I → ℝ × ℝ, nativeUVC3ShellPlanarHistoryTest a e u S hist L (h+1 : ℕ) χ ψ
          f g pick j F (fun i l => v i l + ZP z i)
      ‖(∫ᵛ v, T v ∂[mul; referenceUV_coefficientProduct ν]) -
        (∫ᵛ v, P v ∂[mul; referenceUV_coefficientProduct ν])‖ₑ ≤
        ENNReal.ofReal (‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ *
          (K*B * (10800 * (2 : ℝ)^(h+1))^(q-S.toList.length) * Real.exp (-c*√(L/4)))) *
        ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length * ∏ i, mass i := by
  classical
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, HW⟩ := nativeUVC3ShellHistoryRooted_winding_le
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, ?_⟩
  intro b q n d a ha hn e u H L _ hL hside M h hM root χ ψ f g pick howner hf κ hκ hκδ j F hF
    K hK hFwt ν _ mass hmass S hist I ZT ZP mul T P
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  letI : Nonempty (Fin n ⊕ Fin 0) := ⟨j⟩
  letI (i : Fin (b+1)) : Nonempty (Fin (f i) ⊕ Fin (g i)) := ⟨finSumFinEquiv.symm ⟨0, hf i⟩⟩
  obtain ⟨K₀, hK₀, hKbd⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin n ⊕ Fin 0) L κ
  have hFb (x) : ‖F x‖ ≤ K*K₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hK]
    exact (hFwt x).trans (mul_le_mul' le_rfl (hKbd x))
  obtain ⟨hT, hP⟩ := rootedHistory_integrable_measurable a e u H L hL M h root χ ψ
    f g pick j F hF (K*K₀) hFb ν
  let W (i : Fin (b+1)) (v : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) := referencePlanar_steinerWeight (κ+c/2) v
  let D := ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length
  let cap := ENNReal.ofReal (‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ *
    (K*B * (10800 * (2 : ℝ)^(h+1))^(q-S.toList.length) * Real.exp (-c*√(L/4)))) * D
  have hcap : cap ≠ ⊤ := by unfold cap D; finiteness
  have hpoint (v : X) : (1 : ℝ≥0∞) * ‖T v - P v‖ₑ ≤ cap * ∏ i, W i (v i) := by
    rw [one_mul]
    exact HW a ha hn e u H L hL hside M h hM root χ ψ f g pick howner hf κ hκ hκδ j F hF K hK hFwt v
  simpa only [one_mul] using
    (integrate_history_error ν T P hP W (fun i => referencePlanar_steinerWeight_measurable _)
      hmass 1 cap one_ne_zero ENNReal.one_ne_top hcap hT hpoint).2

end TiltedIsing.Impl.Reference
