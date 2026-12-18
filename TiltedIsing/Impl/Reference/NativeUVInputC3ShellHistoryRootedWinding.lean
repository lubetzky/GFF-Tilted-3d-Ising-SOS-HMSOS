-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryUnfold
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellPlanarHistoryShift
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
/-- The native and planar rooted tests differ only in the residual matrix
after the selected lines have been unfolded on their common plane inputs. -/
theorem nativeUVC3ShellHistoryRooted_winding_le :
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
    ∀ (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ),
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
      ‖T v - P v‖ₑ ≤
        ENNReal.ofReal (‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ *
          (K*B * (10800 * (2 : ℝ)^(h+1))^(q-S.toList.length) * Real.exp (-c*√(L/4)))) *
        ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length * ∏ i, referencePlanar_steinerWeight (κ+c/2) (v i) := by
  classical
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, HW⟩ := nativeUVC3MixedHistory_residualDifference_weightedMass
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, ?_⟩
  intro b q n d a ha hn e u H L _ hL hside M h hM root χ ψ f g pick howner hf κ hκ hκδ j F hF
    K hK hFwt v S hist I ZT ZP T P
  let s : ℂ := (a.wickSign * (contractionHistorySign hist : ℂ)) *
    (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)
  letI : Nonempty (Fin n ⊕ Fin 0) := ⟨j⟩
  obtain ⟨K₀, hK₀, hKbd⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin n ⊕ Fin 0) L κ
  have hFb (x) : ‖F x‖ ≤ K*K₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hK]
    exact (hFwt x).trans (mul_le_mul' le_rfl (hKbd x))
  let W (i : Fin (b+1)) (v : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) := referencePlanar_steinerWeight (κ+c/2) v
  let E := ENNReal.ofReal (K*B * (10800 * (2 : ℝ)^(h+1))^(q-S.toList.length) * Real.exp (-c*√(L/4)))
  let D := ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length
  let cap := ‖s‖ₑ * E * D
  let pos (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
  let p z k := pos k + ZP z (a.owner k)
  let x z (i : Fin q) := p z (Fin.castAdd n (Fin.castAdd q i))
  let y z (i : Fin q) := p z (Fin.castAdd n (Fin.natAdd q i))
  let o z : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i : Fin n => p z (Fin.natAdd (q+q) i)) Fin.elim0
  let R z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (x z) (y z)
  let Kp z := referenceUV_bandOccurrenceCovariance (fun ω u =>
    shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (x z) (y z)
  let pt z := nativeUVC3TestedMixedHistory a S hist L j F (o z) (Kp z) (R z)
  let pp z := nativeUVC3TestedMixedHistory a S hist L j F (o z) (Kp z) (Kp z)
  have hT' : T v = s * ∫ z, pt z := by
    have HE := nativeUVC3ShellHistoryTest_rooted_unfold a ha hn e u H L hL hside M h hM root χ ψ
      f g pick howner j F hF (K*K₀) hFb v
    dsimp only at HE
    have ho (z : I → ℝ × ℝ) :
        (Sum.elim (fun i : Fin n => pos (Fin.natAdd (q+q) i) + ZP z (a.owner (Fin.natAdd (q+q) i)))
          Fin.elim0 : (Fin n ⊕ Fin 0) → ℝ × ℝ) =
        fun i => (Sum.elim (fun i : Fin n => pos (Fin.natAdd (q+q) i)) Fin.elim0) i +
          ZP z ((Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0) i) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
    simpa only [T, ZT, pt, o, p, pos, x, y, Kp, R, ZP, s,
      GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex, ho] using HE
  have hP' : P v = s * ∫ z, pp z := by
    unfold P
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    exact nativeUVC3ShellPlanarHistoryTest_shift a e u S hist L (h+1 : ℕ) χ ψ
      f g pick howner j F v (ZP z)
  let x₀ (i : Fin q) := pos (Fin.castAdd n (Fin.castAdd q i))
  let y₀ (i : Fin q) := pos (Fin.castAdd n (Fin.natAdd q i))
  let o₀ : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i : Fin n => pos (Fin.natAdd (q+q) i)) Fin.elim0
  have ho (z : I → ℝ × ℝ) (i : Fin n ⊕ Fin 0) : o z i = o₀ i +
      ZP z ((Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0) i) := by
    cases i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  have hO (z : I → ℝ × ℝ) : o z = fun i => o₀ i +
      ZP z ((Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0) i) := funext (ho z)
  have ht : Integrable pt := by
    have H₀ := nativeUVC3MixedHistory_integrable_of_bounded a H L hL hside M h hM root χ ψ
      x₀ y₀ j F hF (K*K₀) hFb o₀
    change Integrable (fun z : I → ℝ × ℝ => nativeUVC3TestedMixedHistory a S hist L j F
      (fun i => o₀ i + ZP z ((Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0) i))
      (Kp z) (R z)) at H₀
    simp_rw [← hO] at H₀
    exact H₀
  have hp : Integrable pp := by
    have H₀ := nativeUVC3PlanarMixedHistory_integrable_of_bounded a H L h root χ ψ
      x₀ y₀ j F hF (K*K₀) hFb o₀
    change Integrable (fun z : I → ℝ × ℝ => nativeUVC3TestedMixedHistory a S hist L j F
      (fun i => o₀ i + ZP z ((Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0) i))
      (Kp z) (Kp z)) at H₀
    simp_rw [← hO] at H₀
    exact H₀
  have HM := HW a H L hL hside M h hM root χ ψ f g pick howner hf v κ hκ hκδ j F K hK hFwt
  change (∫⁻ z, ‖pp z - pt z‖ₑ) ≤ E * (∏ i, W i (v i)) * D at HM
  have hpoint : ‖T v - P v‖ₑ ≤ cap * ∏ i, W i (v i) := by
    rw [hT', hP', ← mul_sub, ← integral_sub ht hp, enorm_mul]
    refine (mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)).trans ?_
    have he (z) : ‖pt z - pp z‖ₑ = ‖pp z - pt z‖ₑ := enorm_sub_rev _ _
    simp_rw [he]
    exact (mul_le_mul' le_rfl HM).trans_eq (by unfold cap; ac_rfl)
  have hs : ‖s‖ₑ = ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ₑ := by
    unfold s
    simp only [enorm_mul]
    have hw : ‖a.wickSign‖ₑ = 1 := by
      obtain ⟨σ, hσ⟩ := a.wickSign_is_unit_sign
      rw [← ofReal_norm, hσ, firstTree_unitSign_norm, ENNReal.ofReal_one]
    have hh : ‖(contractionHistorySign hist : ℂ)‖ₑ = 1 := by
      rw [← ofReal_norm, firstTree_unitSign_norm, ENNReal.ofReal_one]
    simp only [hw, hh, one_mul]
  unfold cap E D at hpoint
  rw [hs, ← ofReal_norm (x := (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)),
    ← ENNReal.ofReal_mul (norm_nonneg _)] at hpoint
  exact hpoint

end TiltedIsing.Impl.Reference
