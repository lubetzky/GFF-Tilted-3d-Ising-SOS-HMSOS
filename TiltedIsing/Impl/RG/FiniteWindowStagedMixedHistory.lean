-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedLine
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootFramePair
import all TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedHaarPin
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.Reference.LabelledPeriodSigns

/-! # A signed mixed history in the root frame -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The signed test of a single mixed history equals the test of its
root-frame placed row. The retained test carries the individual field image signs. -/
theorem stagedMixedHistory_pair_eq_rootFrame_of_retainedImages
    (w : Window) (g : ℝ) (j r q n : ℕ)
    (t₀ : StagedTerm w) (ts : Fin r → StagedTerm w)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin ((Fin.cons t₀ ts : Fin (r+1) → StagedTerm w) i).f)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (χ ψ : Fin q → Bool) (anchor : Fin n ⊕ Fin 0)
    (τ : Pos n 0 → ℂ) (hτ : Measurable τ) (B : ℝ) (hB : ∀ x, ‖τ x‖ ≤ B)
    (hImage : ∀ (y : Pos n 0) (k : Fin n ⊕ Fin 0 → ℤ × ℤ),
      τ (fun l => y l + referenceUV_imageDisplacement (stagedTorus w) (k l)) =
        referenceUV_liftSign k * τ y) :
    let tt : Fin (r + 1) → StagedTerm w := Fin.cons t₀ ts
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let Y := ∀ i, Pos (tt i).f 0
    let dirs (i : Fin (r + 1)) := (tt i).dirs
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let Γ := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let cov (y : Y) := Γ.covariance χ ψ
      (fun i => y (b i).1 (.inl (b i).2)) (fun i => y (e i).1 (.inl (e i).2))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let out (l : Fin n) := pick (.inr (.inr l))
    let x (y : Y) : Pos n 0 := Sum.elim (fun l => y (out l).1 (.inl (out l).2)) Fin.elim0
    let U (i : Fin (r + 1)) := (tt i).kernel
    (∫ᵛ y, τ (x y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ ts)]) =
      ∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativePositionPlacedHistoryRow (stagedRootFrameGeometry Γ) A pick H 0 χ ψ dirs
          Fin.elim0 anchor U 1] := by
  classical
  intro tt T Y dirs b e Γ cov out x U
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let z := zAt w g j
  let p (y : Y) := ((fun i => y (b i).1 (Sum.inl (b i).2)),
    (fun i => y (e i).1 (Sum.inl (e i).2)))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let δ (i : Fin q) := dirs (e i).1 (e i).2
  obtain ⟨hCov, K, hK, hMem⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L z j χ ψ d δ
  have hp : Continuous p :=
    (continuous_pi fun i => (continuous_apply (Sum.inl (b i).2)).comp
      (continuous_apply (b i).1)).prodMk
      (continuous_pi fun i => (continuous_apply (Sum.inl (e i).2)).comp
        (continuous_apply (e i).1))
  have hx : Measurable x := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact (measurable_pi_apply _).comp (measurable_pi_apply (out l).1)
    | inr l => exact l.elim0
  let F (y : Y) := τ (x y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
  have hd := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hb (y : Y) : ‖nativePositionHistoryDensity A (cov y) H.1.val H.2.val‖ ≤ B' :=
    hB' _ (hMem (p y))
  have hF : Measurable F := (hτ.comp hx).mul (hd.comp (hCov.comp hp)).measurable
  have hBound (y : Y) : ‖F y‖ ≤ max 0 B * max 0 B' := by
    simp only [F, norm_mul]
    exact mul_le_mul ((hB _).trans (le_max_right _ _)) ((hb y).trans (le_max_right _ _))
      (norm_nonneg _) (le_max_left _ _)
  have hImages : ∀ y (k : ∀ i, Fin (tt i).f ⊕ Fin 0 → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, referenceUV_liftSign (k i)) * F y := by
    intro y k
    let y' (i) (l) := y i l + referenceUV_imageDisplacement T (k i l)
    let a (i : Fin q) := referenceDensityTorusImageSign (k (b i).1 (.inl (b i).2))
    let a' (i : Fin q) := referenceDensityTorusImageSign (k (e i).1 (.inl (e i).2))
    let k' (l : Fin n ⊕ Fin 0) := Sum.elim (fun l => k (out l).1 (.inl (out l).2))
      Fin.elim0 l
    have hout : x y' = fun l => x y l + referenceUV_imageDisplacement T (k' l) := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact l.elim0
    have hC (i l) : cov y' i l = a i * cov y i l * a' l := by
      change torusCovarianceAtRatio w.D z j w.L χ ψ (p y').1 (p y').2 d δ i l =
        a i * torusCovarianceAtRatio w.D z j w.L χ ψ (p y).1 (p y).2 d δ i l * a' l
      simp only [torusCovarianceAtRatio, Matrix.of_apply, p, y', T, a, a']
      have hT' : 0 < packet7InitialRadius w.D / 2 * w.L := hT
      simp only [nativeOrdinaryOccurrenceJet_add_image _ _ _ hT',
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hProd : (∏ i, a i) * ((∏ i, a' i) * referenceUV_liftSign k') =
        ∏ i, referenceUV_liftSign (k i) := by
      let v (p : Σ i, Fin (tt i).f) := referenceDensityTorusImageSign (k p.1 (.inl p.2))
      have h := (pick.prod_comp v).trans (Fintype.prod_sigma' fun i l => v ⟨i,l⟩)
      simpa only [a, a', b, e, v, k', out, referenceUV_liftSign, Fintype.prod_sum_type,
        Sum.elim_inl] using h
    change F y' = _
    unfold F
    have hTest := hImage (x y) k'
    change τ (fun l => x y l + referenceUV_imageDisplacement T (k' l)) = _ at hTest
    rw [hout, hTest, ← hProd,
      retainedHistoryDensity_mul_endpointFactors A H.1.val H.2.val _ _ a a' hC]
    ring
  have hVertexImages (y : Y) (k : Fin (r+1) → ℤ × ℤ) :
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i)) = F y := by
    rw [hImages y (fun i _ => k i)]
    rw [Finset.prod_eq_one (fun i _ => by
      simp only [referenceUV_liftSign, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      obtain ⟨l, hl⟩ := (tt i).even_f
      rw [hl, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]), one_mul]
  let : ∀ i, IsFiniteMeasure (U i).variation := fun i => (tt i).finite_variation
  have hPair := (stagedRootFramePlacedHistory_pair_eq_iteratedIntegral w g j A pick H 0 χ ψ
    dirs Fin.elim0 anchor U 1 τ hτ B hB).2
  rw [stagedMixedVertexMeasure_pair_eq_pinned w t₀ ts F hF _ hBound hImages, hPair]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with y
  let placed (t : Fin H.1.val.toList.length → ℝ × ℝ) :=
    nativePositionHistoryPlacement A pick H 0 y t
  have hLine := stagedMixedHaar_integral_eq_lineCoordinates_of_vertexImages
    T A pick H F hF hVertexImages y
  refine hLine.trans ?_
  change (∫ t, F (placed t) ∂Γ.translations H.1.val.toList.length) = _
  apply integral_congr_ae
  filter_upwards with t
  simp only [one_mul]
  change τ (x (placed t)) * _ = τ (Sum.elim
    (fun i => placed t (out i).1 (.inl (out i).2))
    (fun i : Fin 0 => placed t (i.elim0 : Σ _ : Fin (r + 1), Fin 0).1 (.inr (i.elim0 : Σ _ : Fin (r + 1), Fin 0).2))) * _
  have hOut : x (placed t) = Sum.elim
      (fun i => placed t (out i).1 (.inl (out i).2))
      (fun i : Fin 0 => placed t (i.elim0 : Σ _ : Fin (r + 1), Fin 0).1 (.inr (i.elim0 : Σ _ : Fin (r + 1), Fin 0).2)) := by
    funext l
    cases l with
    | inl l => rfl
    | inr l => exact l.elim0
  rw [hOut]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
