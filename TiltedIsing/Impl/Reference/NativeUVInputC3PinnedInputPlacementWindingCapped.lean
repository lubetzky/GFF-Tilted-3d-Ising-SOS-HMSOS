-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryExpansion
public import TiltedIsing.Impl.Reference.NativeUVInputC3NativePlacementPlaneLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryProductWinding
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryRootedWinding
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryUnfold
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellPlanarHistoryShift
import TiltedIsing.Impl.RG.FirstTreesCumulant
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestWindingReserve
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarHistoryLineMass
import TiltedIsing.Impl.Reference.NativeUVInputC3ResidualWindingLength
import all TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import all TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparison
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryProductWinding

/-! # Native placement winding with a prescribed cap on the spatial reserve -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The only difference after exact line unfolding is the residual
determinant. The weighted absolute integral gains a stretched exponential
uniformly in the cutoff, with an incoming Steiner reserve on every child. -/
private theorem nativeUVC3MixedHistory_residualDifference_weightedMass_of_rate_cap (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
    ∀ {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ (M h : ℕ), h+1 ≤ M → ∀ (root : Fin (b+1)) (χ ψ : Fin q → Bool)
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)),
    (∀ k, a.owner k = (pick k).1) → (∀ i, 0 < f i + g i) →
    ∀ (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (κ : ℝ), 0 ≤ κ → κ ≤ δ →
    ∀ (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (K : ℝ), 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight L κ x) →
      let S := H.1.val
      let hist := H.2.val
      let I := {i : Fin (b+1) // i ≠ root}
      let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
      let pos (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
      let p z k := pos k + ex z (a.owner k)
      let x z (i : Fin q) := p z (Fin.castAdd n (Fin.castAdd q i))
      let y z (i : Fin q) := p z (Fin.castAdd n (Fin.natAdd q i))
      let o z : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i : Fin n => p z (Fin.natAdd (q+q) i)) Fin.elim0
      let R z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (x z) (y z)
      let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (x z) (y z)
      (∫⁻ z : I → ℝ × ℝ, ‖nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (P z) -
            nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (R z)‖ₑ) ≤
        ENNReal.ofReal (K*B * (10800 * (2 : ℝ)^(h+1))^(q-S.toList.length) * Real.exp (-c*√(L/4))) *
        (∏ i, ENNReal.ofReal (referenceUV_steinerWeight (κ+c/2) (Finset.univ.image (v i)))) *
        ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length := by
  classical
  obtain ⟨κ₀, C, hκ₀, hC, HC⟩ := nativeUVC3PlanarHistoryLines_weightedMass
  obtain ⟨B, c, hB, hc, hc₀, HB⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le_length (min κ₀ cmax) (lt_min hκ₀ hcmax)
  refine ⟨κ₀/2, B, C, c, half_pos hκ₀, hB, hC, hc, hc₀.trans (min_le_right _ _), ?_⟩
  have hck : c ≤ κ₀ := hc₀.trans (min_le_left _ _)
  intro b q n a H L _ hL hside M h hM root χ ψ f g pick howner hf v κ hκ hκδ j F K hK hF
    S hist I ex pos p x y o R P
  let ib := jetKernelOneStepHistoryBlackEmbedding hist
  let iw := jetKernelOneStepHistoryWhiteEmbedding hist
  let d z (l : Fin S.toList.length) := x z (ib l) - y z (iw l)
  let blocks z (i : Fin (b+1)) := √(Metric.diam (Set.range (fun k => p z ((a.words i).get k))))
  let len z := (∑ i, blocks z i) + ∑ l, √‖d z l‖
  let Ψ z := referenceUV_liftSign (referenceUV_wrapImages L j (o z)) * F (referenceUV_wrapReanchor L j (o z))
  let Γ := 10800 * (2 : ℝ)^(h+1)
  let J (D : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
    ∫ t in Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex D t hist).det
  let E := Real.exp (-c*√(L/4))
  let A := K*B * Γ^(q-S.toList.length) * E
  let W (i : Fin (b+1)) := referenceUV_steinerWeight (κ+c/2) (Finset.univ.image (v i))
  let line (i l : Fin q) (w : ℝ × ℝ) :=
    if χ i = ψ l then ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+c/2) w 0 *
      ‖shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) (χ i)) (-w)‖) else 0
  let U (z : I → ℝ × ℝ) := ∏ l : Fin S.toList.length, line (ib l) (iw l) (d z l)
  have hpoint (z : I → ℝ × ℝ) :
      ‖nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (P z) -
          nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (R z)‖ₑ ≤
        ENNReal.ofReal A * (∏ i, ENNReal.ofReal (W i)) * U z := by
    have hw := referencePlanar_historyTest_weight_absorb a H root f g pick howner v hf (ex z)
      L κ c hκ hc.le j F K hK hF
    change ‖Ψ z‖ * Real.exp (c*len z) ≤ (K * ∏ i, W i) *
      ∏ l, referenceUV_steinerEdgeWeight (κ+c/2) (d z l) 0 at hw
    have hr := HB L hL hside h M hM a H (p z) χ ψ
    have he : R z = nativeUVC3OccurrenceCovarianceOn L hL h ((h+1 : ℕ) : ℤ) M χ ψ (x z) (y z) := by
      unfold R
      rw [nativeUVC3ShellOccurrenceCovariance_eq_pullback, nativeUVC3OccurrenceCovarianceOn_eq_pullback,
        show ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) by omega]
    have hr' : ‖J (P z) - J (R z)‖ ≤ Γ^(q-S.toList.length) * (B * E * Real.exp (c*len z)) := by
      rw [he]
      simpa only [d, len, blocks, ← dist_eq_norm] using hr
    let t := contractionCovarianceProduct (P z) hist
    let V := ∏ l : Fin S.toList.length, referenceUV_steinerEdgeWeight (κ+c/2) (d z l) (0 : ℝ × ℝ)
    have hV : 0 ≤ V := by unfold V referenceUV_steinerEdgeWeight; positivity
    have hline : U z = ENNReal.ofReal (V * ‖t‖) := by
      unfold U V t
      rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod, ← Finset.prod_mul_distrib,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity)]
      refine Finset.prod_congr rfl fun l _ => ?_
      change line (ib l) (iw l) (d z l) =
        ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+c/2) (d z l) 0 * ‖P z (ib l) (iw l)‖)
      unfold line
      simp only [P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply, d]
      split_ifs <;> simp
    unfold nativeUVC3TestedMixedHistory
    change ‖Ψ z * (t * J (P z)) - Ψ z * (t * J (R z))‖ₑ ≤ _
    rw [← mul_sub, ← mul_sub, ← ofReal_norm, norm_mul (Ψ z), norm_mul t, hline,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold W referenceUV_steinerWeight; positivity),
      ← ENNReal.ofReal_mul (by unfold A; positivity), ← ENNReal.ofReal_mul (by unfold A W referenceUV_steinerWeight; positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖Ψ z‖ * (‖t‖ * (Γ^(q-S.toList.length) * (B * E * Real.exp (c*len z)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' (norm_nonneg _)) (norm_nonneg _)
      _ = (‖Ψ z‖ * Real.exp (c*len z)) * (‖t‖ * Γ^(q-S.toList.length) * (B*E)) := by ring
      _ ≤ ((K * ∏ i, W i) * V) * (‖t‖ * Γ^(q-S.toList.length) * (B*E)) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by unfold A; ring
  have hm : Measurable U := by
    have he (i : Fin (b+1)) : Measurable (fun z : I → ℝ × ℝ => ex z i) := by
      unfold ex
      split
      · exact measurable_pi_apply _
      · exact measurable_const
    unfold U
    apply Finset.measurable_prod
    intro l _
    have hl : Measurable (line (ib l) (iw l)) := by
      unfold line
      split
      · have hcont : Continuous (fun z : ℝ × ℝ => referenceUV_steinerEdgeWeight (κ+c/2) z 0) := by
          unfold referenceUV_steinerEdgeWeight
          fun_prop
        exact (hcont.mul (nativeUVC3PlanarLine_continuous_integrable (h+1 : ℕ) _).1.norm).measurable.ennreal_ofReal
      · exact measurable_const
    exact hl.comp ((measurable_const.add (he _)).sub (measurable_const.add (he _)))
  have hmass : (∫⁻ z, U z) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length := by
    exact HC a H h root χ ψ (fun i => pos (Fin.castAdd n (Fin.castAdd q i)))
      (fun i => pos (Fin.castAdd n (Fin.natAdd q i))) (κ+c/2) (by linarith)
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ hm]
  exact mul_le_mul' le_rfl hmass

set_option backward.isDefEq.respectTransparency false in
/-- The native and planar rooted tests differ only in the residual matrix
after the selected lines have been unfolded on their common plane inputs. -/
private theorem nativeUVC3ShellHistoryRooted_winding_le_of_rate_cap (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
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
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, HW⟩ := nativeUVC3MixedHistory_residualDifference_weightedMass_of_rate_cap cmax hcmax
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, ?_⟩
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

set_option backward.isDefEq.respectTransparency false in
/-- The weighted winding bound survives pairing the actual native and
planar rooted histories against a common signed product of plane children. -/
private theorem nativeUVC3ShellHistoryProduct_winding_le_of_rate_cap (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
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
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, HW⟩ := nativeUVC3ShellHistoryRooted_winding_le_of_rate_cap cmax hcmax
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, ?_⟩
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

set_option backward.isDefEq.respectTransparency false in
/-- At a balanced placement the signed same-input difference is bounded
by the sum of its native residual history masses. -/
theorem nativeUVC3PinnedInputPlacement_pair_sub_plane_le_of_rate_cap (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
    ∀ {r d f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ (M h : ℕ), h+1 ≤ M → ∀ (δ' : ℝ), 0 ≤ δ' → δ' ≤ δ →
    ∀ (f' q' : Fin (r+1) → ℕ), (∀ i, 0 < f' i + q' i) →
    ∀ (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)),
    (∀ i, ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0) →
    ∀ (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin 0 ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin 0),
    (∀ i, Even (f' i)) →
    ∀ (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ), Measurable F → ∀ K : ℝ, 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight L δ' x) →
    ∀ root : Fin (r+1),
      let role := referenceUV_torusPlacedRole β κ
      let m := firstTreeRoleCount role .fastBlack
      let n := firstTreeRoleCount role .external
      let σ := firstTreeBalancedRoleEnum role hc
      let pick := σ.trans (jetKernelOneStepInputEnum f').symm
      let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
      let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
      let W i := referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
      let mass i := ∫⁻ x, referencePlanar_steinerWeight (δ'+c/2) x ∂(μ i).variation
      (∀ i, mass i < ⊤) →
      ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
      let V := nativeUVC3PinnedInputPlacement L hL M h (h+1 : ℕ) β κ e t E u W
      ‖((L : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_wrappedCoefficientReanchor L j V]) -
        nativeUVC3PlanarPlacementReadout f' q' β κ E u hc L (h+1 : ℕ) j F root p μ‖ₑ ≤
        ∑ S ∈ wickSpanningTrees, ∑ _H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ENNReal.ofReal (‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖ *
            (K*B * (10800 * (2 : ℝ)^(h+1))^(m-S.toList.length) * Real.exp (-c*√(L/4)))) *
          ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length * ∏ i, mass i := by
  classical
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, HW⟩ := nativeUVC3ShellHistoryProduct_winding_le_of_rate_cap cmax hcmax
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, ?_⟩
  intro r d f L _ hL hside M h hM δ' hδ' hδ₁ f' q' hf μ _ j₀ hμ β κ e t E u j heven hb
    F hF K hK hWeighted root role m n σ pick a E' W mass hmass p hp V
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  obtain ⟨K₀, hK₀, hFinite⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin f ⊕ Fin 0) L δ'
  have hFb (x) : ‖F x‖ ≤ K * K₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hK]
    exact (hWeighted x).trans (mul_le_mul' le_rfl (hFinite x))
  let p' := p.sumCongr (Equiv.refl (Fin 0))
  let F' (x : (Fin n ⊕ Fin 0) → ℝ × ℝ) := F (x ∘ p'.symm)
  let I := {i : Fin (r+1) // i ≠ root}
  let ZT (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1)) :=
    referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
  let ZP (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
  let b (i : Fin m) := pick (Fin.castAdd n (Fin.castAdd m i))
  let w (i : Fin m) := pick (Fin.castAdd n (Fin.natAdd m i))
  let χ (i : Fin m) := (β (b i).1 (b i).2).1
  let ψ (i : Fin m) := (β (w i).1 (w i).2).1
  let TT (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    ∫ᵛ x, (∫ z, nativeUVC3ShellHistoryTest a E' u S H L hL M (h+1 : ℕ) χ ψ
      f' q' pick Fin.elim0 (p'.symm j) F' (fun i k => x i k + ZT z i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ]
  let PP (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    ∫ᵛ x, (∫ z, nativeUVC3ShellPlanarHistoryTest a E' u S H L (h+1 : ℕ) χ ψ
      f' q' pick (p'.symm j) F' (fun i k => x i k + ZP z i))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ]
  have hPair := nativeUVC3PinnedInputPlacement_pair_eq_area_mul_histories
    L hL M (h+1 : ℕ) f' q' μ j₀ hμ β κ e t E u j heven hb F hF (K*K₀) hFb root p hp
  have ht : (t : Fin 0 → Σ i, Fin (q' i)) = Fin.elim0 := Subsingleton.elim _ _
  have hstep : ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) := by omega
  have heq : (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor L j V]) =
      (L : ℂ)^2 * ∑ S ∈ wickSpanningTrees,
        ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, TT S H := by
    simpa only [hstep, ht, TT, ZT, F', V] using hPair
  have heq' : nativeUVC3PlanarPlacementReadout f' q' β κ E u hb L (h+1 : ℕ) j F root p μ =
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        PP S H := rfl
  rw [heq, heq', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul,
    ← Finset.sum_sub_distrib]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun H hH => ?_)
  let H' : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex := ⟨⟨S, hS⟩, ⟨H, hH⟩⟩
  have hF'm : Measurable F' := hF.comp (Measurable.of_eval fun i => measurable_pi_apply (p'.symm i))
  have hF'w (x : (Fin n ⊕ Fin 0) → ℝ × ℝ) : ‖F' x‖ₑ ≤ ENNReal.ofReal K *
      referenceUV_torusSteinerWeight L δ' x := by
    have hh := hWeighted (x ∘ p'.symm)
    rwa [torusSteinerWeight_reindex] at hh
  have hwords (i : Fin (r+1)) : Even (a.words i).length :=
    firstTreeOccurrenceRelabel_even _ _ (fun i => by
      simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using heven i) i
  have hn : Even n := referencePlanar_placedHistory_external_even β κ hb heven
  have hcmp := HW a hwords hn E' u H' L hL hside M h hM root χ ψ f' q' pick
    (fun _ => rfl) hf δ' hδ' hδ₁ (p'.symm j) F' hF'm K hK hF'w μ hmass
  exact hcmp

end TiltedIsing.Impl.Reference
