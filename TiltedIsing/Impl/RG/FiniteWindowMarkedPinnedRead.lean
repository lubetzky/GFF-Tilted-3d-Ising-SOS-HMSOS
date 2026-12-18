-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import all TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import TiltedIsing.Impl.Reference.PositionHistoryContactLimit

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Reanchoring a list of scalar source slots preserves all its ordered relative torus
coordinates. This applies to each slot even when several source labels occupy one position. -/
theorem packet9MarkedRelativeTorus_wrapReanchor {m : ℕ} (anchor : Fin m)
    (T : ℝ) [Fact (0 < T)] (x : Pos 0 m) (i : Fin m) :
    let y := referenceUV_wrapReanchor T (.inr anchor) x
    referenceUV_toSquareTorus T (y (.inr i) - y (.inr anchor)) =
      referenceUV_toSquareTorus T (x (.inr i) - x (.inr anchor)) := by
  intro y
  exact congrFun (relativeTorusPositions_wrapReanchor T (.inr anchor)
    (.inr anchor) x) (.inr i)

/-- A test of the relative torus coordinates of any ordered source list can be read
before the lift and pushforward of an arbitrary scalar history. -/
theorem packet9MarkedPinnedScalar_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : ℕ} (anchor : Fin m)
    (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (ν : Measure Y) [SigmaFinite ν]
    (x : X × Y → Pos 0 m) (hx : Measurable x)
    (d : X × Y → ℂ) (hd : Measurable d) (hdI : Integrable d (μ.variation.prod ν))
    (τ : Pos 0 m → ℂ) (hτ : Measurable τ) (C : ℝ) (hC : ∀ y, ‖τ y‖ ≤ C)
    (hInvariant : ∀ y, τ (referenceUV_wrapReanchor (packet7InitialRadius D / 2 * L)
      (.inr anchor) y) = τ y) :
    let G := selectedTorusGeometryAtRatio D z j L
    let row := pinnedHistoryPushforward μ ν (fun p => G.phase (.inr anchor) (x p) * d p)
      (fun p => G.reanchor (.inr anchor) (x p))
    (∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
      ∫ p, τ (x p) * (d p * ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro G row
  let T := packet7InitialRadius D / 2 * L
  let keep (p : X × Y) := G.reanchor (.inr anchor) (x p)
  have hphase (p : X × Y) : G.phase (.inr anchor) (x p) = 1 := by
    change referenceUV_liftSign (referenceUV_wrapImages T (.inr anchor) (x p)) = 1
    simp [referenceUV_liftSign]
  have hkeep : Measurable keep := by
    change Measurable (referenceUV_wrapReanchor T (.inr anchor : Fin 0 ⊕ Fin m) ∘ x)
    exact (referenceUV_wrapReanchor_measurable T (.inr anchor)).comp hx
  have hTi : Integrable (fun p => τ (keep p) * d p) (μ.variation.prod ν) :=
    hdI.bdd_mul (hτ.comp hkeep).aestronglyMeasurable (Eventually.of_forall fun p => hC (keep p))
  have hr : row = pinnedHistoryPushforward μ ν d keep := by
    dsimp only [row]
    simp_rw [hphase, one_mul]
    rfl
  rw [hr, pinnedHistoryPushforward_integral_eq μ ν d hd hdI keep hkeep τ hτ hTi]
  exact integral_congr_ae (Eventually.of_forall fun p =>
    congrArg (fun c => c * (d p * ComplexMeasure.rnDeriv μ μ.variation p.1)) (hInvariant (x p)))

/-- The restored profile product factors through the relative torus coordinates,
so the scalar history's signed test survives reanchoring. -/
theorem packet9MarkedPeriodTest_wrapReanchor
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (χ : Fin m → Bool)
    (L : ℝ) (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (x : Pos 0 m) :
    packet9MarkedPeriodTest D anchor J χ L
      (referenceUV_wrapReanchor (packet7InitialRadius D / 2 * L) (.inr anchor) x) =
        packet9MarkedPeriodTest D anchor J χ L x := by
  simp only [packet9MarkedPeriodTest, dif_pos hL]
  apply integral_congr_ae
  filter_upwards with z
  apply Finset.prod_congr rfl
  intro i _
  rw [packet9MarkedRelativeTorus_wrapReanchor anchor _ x i]

private theorem markedConnectedScalar_integral
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] {q m : ℕ} (anchor : Fin m)
    (w : Window) (g : ℝ) (j : ℕ)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (A : GaussianOccurrenceFamily V (q+q+0)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → Bool)
    (d e : Fin q → List (Fin 2)) (factor : ℂ)
    (black white : X × (Fin S.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hb : Measurable black) (he : Measurable white)
    (x : X × (Fin S.toList.length → ℝ × ℝ) → Pos 0 m)
    (hx : Measurable x)
    (τ : Pos 0 m → ℂ) (hτ : Measurable τ) (C : ℝ) (hC : ∀ y, ‖τ y‖ ≤ C)
    (hInvariant : letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
      ∀ y, τ (referenceUV_wrapReanchor (packet7InitialRadius w.D / 2 * w.L)
        (.inr anchor) y) = τ y) :
    let s := packet7InitialRadius w.D / 2
    letI : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations S.toList.length
    let ρ p := factor * nativePositionHistoryDensity A
      (G.covariance χ ψ (black p) (white p) d e) S H
    (∫ᵛ y, τ y
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativePositionConnectedHistoryRow G A S H χ ψ d e (.inr anchor) black white x μ factor]) =
      ∫ p, τ (x p) *
        (ρ p * ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro s G ν ρ
  let : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure ν := finiteWindowTranslations_finite w g j _
  let cov (y : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := G.covariance χ ψ y.1 y.2 d e
  have hbox : Continuous cov ∧ ∃ K, IsCompact K ∧ ∀ x, cov x ∈ K :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L (zAt w g j) j χ ψ d e
  obtain ⟨hCov,K,hK,hIn⟩ := hbox
  let F (M : Matrix (Fin q) (Fin q) ℂ) := factor * nativePositionHistoryDensity A M S H
  have hF : Continuous F := (continuous_nativePositionHistoryDensity A S hS H).const_mul factor
  let xy (p : X × (Fin S.toList.length → ℝ × ℝ)) := cov (black p, white p)
  have hxy : Measurable xy := hCov.measurable.comp (hb.prodMk he)
  have hρ : Measurable ρ := hF.measurable.comp hxy
  have hρI : Integrable ρ (μ.variation.prod ν) :=
    finiteWindowHistoryDensity_integrable _ xy hxy F hF K hK (fun p => hIn (black p, white p))
  exact packet9MarkedPinnedScalar_integral anchor w.D w.L (zAt w g j) j μ ν x hx ρ hρ hρI
    τ hτ C hC hInvariant

/-- The actual finite-window history reads as its signed BBF integral on placed positions,
with the test preserving every source ordinal through reanchoring. -/
theorem packet9MarkedPlacedScalar_integral
    {r q m : ℕ} {f src : Fin (r+1) → ℕ} (anchor : Fin m)
    (w : Window) (g : ℝ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (τ : Pos 0 m → ℂ) (hτ : Measurable τ) (C : ℝ) (hC : ∀ y, ‖τ y‖ ≤ C)
    (hInvariant : letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
      ∀ y, τ (referenceUV_wrapReanchor (packet7InitialRadius w.D / 2 * w.L)
        (.inr anchor) y) = τ y) :
    let s := packet7InitialRadius w.D / 2
    letI : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations H.1.val.toList.length
    let μ := referenceUV_coefficientProduct U
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let z (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let M (p : Y × X) := G.covariance χ ψ (fun i => z p (b i).1 (.inl (b i).2))
      (fun i => z p (e i).1 (.inl (e i).2))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let x (p : Y × X) (l : Fin m) := z p (keep l).1 (.inr (keep l).2)
    let V := nativePositionPlacedHistoryRow G A pick H root χ ψ dirs keep (.inr anchor) U factor
    (∫ᵛ y, τ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
      ∫ p, τ (Sum.elim Fin.elim0 (x p)) *
        ((factor * nativePositionHistoryDensity A (M p) H.1.val H.2.val) *
          ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro s G ν μ Y X z b e M x V
  let : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hz : Measurable z := nativePositionHistoryPlacement_measurable A pick H root
  have hm (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun p => z p i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hz)
  let black (p : Y × X) (i : Fin q) := z p (b i).1 (.inl (b i).2)
  let white (p : Y × X) (i : Fin q) := z p (e i).1 (.inl (e i).2)
  let retained (p : Y × X) : Pos 0 m := Sum.elim Fin.elim0 (x p)
  have hb : Measurable black := Measurable.of_eval fun i => hm (b i).1 (.inl (b i).2)
  have he : Measurable white := Measurable.of_eval fun i => hm (e i).1 (.inl (e i).2)
  have hr : Measurable retained := Measurable.of_eval fun i => by
    rcases i with i | i
    · exact Fin.elim0 i
    · exact hm (keep i).1 (.inr (keep i).2)
  have hS : H.1.val ∈ wickSpanningTrees := H.1.property
  have h := markedConnectedScalar_integral anchor w g j μ A H.1.val hS H.2.val
    χ ψ (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2) factor
    black white hb he retained hr τ hτ C hC hInvariant
  have hRow : nativePositionConnectedHistoryRow G A H.1.val H.2.val χ ψ
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
      (.inr anchor) black white retained μ factor = V := by
    have hRet (p : Y × X) :
        Sum.elim (fun i : Fin 0 => z p (pick (.inr (.inr i))).1
          (.inl (pick (.inr (.inr i))).2)) (x p) = retained p := by
      funext i
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    have hfun := funext hRet
    unfold V nativePositionPlacedHistoryRow
    dsimp only
    rw [← hfun]
  dsimp only at h
  rw [hRow] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
