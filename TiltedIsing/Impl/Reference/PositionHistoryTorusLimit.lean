-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionHistoryContactLimit
public import TiltedIsing.Impl.Reference.LabelledTorusDomination
public import TiltedIsing.Impl.Reference.PositionWrapEventually
public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.Reference.SquareChartPlacementLimit
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Period limit of one placed history row tested with the wrap sign

For one placed history of an ordinary tuple, the torus row at period `L`,
tested with the sign of the positive wrap set of any output slot, converges to
the total mass of the plane row. The proof is dominated convergence on the
product of the incoming coefficient variation with the full plane of tree
displacements: the torus density is dominated, uniformly in `L` once `rL ≥ 1`,
by the factor, the residual Gram bound and the product over the tree lines of
the `L`-independent line envelopes of
`selectedOrdinaryLabelledPlacement_torusDomination`; at a fixed point the
covariance converges, the wrap reanchor and the lift sign are eventually
planar, and the point is eventually in the positive wrap set. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

theorem packet7InitialRadius_half_pos (D : AdaptedInfraredCutoffData) :
    0 < packet7InitialRadius D / 2 :=
  half_pos (div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D)))

/-- The torus history density pays the tree lines and the residual Gram
factor, at every positive period. -/
theorem norm_nativePositionTorusHistoryDensity_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q n : ℕ} (A : GaussianOccurrenceFamily V (q+q+n))
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) :
    ‖nativePositionHistoryDensity A
        (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e) S H‖ ≤
      ‖contractionCovarianceProduct
          (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e) H‖ *
        (((384/Real.pi^2)*((2 : ℝ)^j)⁻¹)^(q-S.toList.length) *
          (2*((2 : ℝ)^j)⁻¹)^((∑ i, (d (contractionResidualBlack H i)).length) +
            (∑ i, (e (contractionResidualWhite H i)).length))) := by
  let C := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hres : ‖∫ t in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤
      ((384/Real.pi^2)*((2 : ℝ)^j)⁻¹)^(q-S.toList.length) *
        (2*((2 : ℝ)^j)⁻¹)^((∑ i, (d (contractionResidualBlack H i)).length) +
          (∑ i, (e (contractionResidualWhite H i)).length)) := by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Eventually.of_forall fun t =>
        norm_nativeOrdinaryLabelled_residualDet_le D g j hL hz χ ψ u v d e S
          A.blackVertex A.whiteVertex t H)
    simpa [C, I, Real.volume_Icc_pi, Measure.real] using h
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold nativePositionHistoryDensity
  rw [norm_mul, norm_mul, norm_mul, hsign, firstTree_unitSign_norm, one_mul, one_mul]
  exact mul_le_mul_of_nonneg_left hres (norm_nonneg _)

theorem one_le_referenceUV_steinerEdgeWeight_zero {G : Type*} [PseudoMetricSpace G] (a b : G) :
    1 ≤ referenceUV_steinerEdgeWeight 0 a b := by
  unfold referenceUV_steinerEdgeWeight
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  nlinarith [dist_nonneg (x := a) (y := b)]

/-- The torus covariance is measurable in all endpoint positions. -/
theorem measurable_nativeOrdinaryLabelledPlacementCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) :
    Measurable (fun p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ p.1 p.2 d e) := by
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro l
  exact (continuous_nativeOrdinaryLabelledPlacementCovariance D g j hL χ ψ d e h l).measurable

/-- The positive reals with the filter of large values. -/
theorem comap_val_atTop_neBot :
    (Filter.comap (Subtype.val : {L : ℝ // 0 < L} → ℝ) atTop).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
  exact ⟨⟨max a 1, by positivity⟩, ha _ (le_max_left _ _)⟩

/-- **`L`-uniform domination of one torus history density.** For a history of
derivative order at most four on each tree line, and placements whose tree
line displacements are the translation variables, the torus history density
is dominated, at every period with `rL ≥ 1` and on the torus ball of
translations, by one function integrable on the product of any finite measure
with the full plane of translations. -/
theorem selectedOrdinaryHistoryDensity_torusDomination
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ} (A : GaussianOccurrenceFamily V (q+q+k))
    (Sf : Finset (ForestPair V)) (H : ContractionHistory q Sf.toList.length)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (hde : ∀ h, (d (jetKernelOneStepHistoryBlackEmbedding H h)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H h)).length ≤ 4)
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (u v : Y × (Fin Sf.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hDisp : ∀ p h, v p (jetKernelOneStepHistoryWhiteEmbedding H h) -
      u p (jetKernelOneStepHistoryBlackEmbedding H h) = p.2 h) :
    let D := packet7C3SelectedChart P i
    ∃ G : Y × (Fin Sf.toList.length → ℝ × ℝ) → ℝ, (∀ p, 0 ≤ G p) ∧
      Integrable G (ν.prod (Measure.pi fun _ => volume)) ∧
      ∀ L : ℝ, 0 < L → 1 ≤ ((2 : ℝ)^j)⁻¹ * L → ∀ p,
        (∀ h, p.2 h ∈ Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2)) →
        ‖nativePositionHistoryDensity A
          (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u p) (v p) d e) Sf H‖ ≤ G p := by
  intro D
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  let n := Sf.toList.length
  let Bk := jetKernelOneStepHistoryBlackEmbedding H
  let Wk := jetKernelOneStepHistoryWhiteEmbedding H
  obtain ⟨B, κ₀, hB, hκ₀, Hdom⟩ := selectedOrdinaryLabelledPlacement_torusDomination P
  have hGex (h : Fin n) := Hdom i g j hz _ (hde h)
  choose G hGc hG0 hGint hGdom using hGex
  have hGi (h : Fin n) : Integrable (G h) volume := by
    refine ⟨(hGc h).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hG0 h))]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B * R^((d (Bk h)).length +
      (e (Wk h)).length) / R))
    refine le_trans (lintegral_mono fun x => ?_) (hGint h 0 le_rfl hκ₀.le)
    calc
      ENNReal.ofReal (G h x) = 1 * ENNReal.ofReal (G h x) := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_referenceUV_steinerEdgeWeight_zero _ _)
  let Res : ℝ := ((384/Real.pi^2)*R)^(q-n) *
    (2*R)^((∑ h, (d (contractionResidualBlack H h)).length) +
      (∑ h, (e (contractionResidualWhite H h)).length))
  have hRes : 0 ≤ Res := by positivity
  refine ⟨fun p => Res * ∏ h, G h (p.2 h), fun p =>
    mul_nonneg hRes (Finset.prod_nonneg fun h _ => hG0 h _),
    (integrable_const Res).mul_prod (Integrable.fintype_prod fun h => hGi h), ?_⟩
  intro L hL hRL p hp
  have hdens := norm_nativePositionTorusHistoryDensity_le D g j hL hz A χ ψ (u p) (v p) d e Sf H
  have hprod : ‖contractionCovarianceProduct
      (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u p) (v p) d e) H‖ ≤
      ∏ h, G h (p.2 h) := by
    rw [jetKernelOneStep_history_covariance_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun h _ => ?_
    have hmem : v p (Wk h) - u p (Bk h) ∈
        Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2) := by
      rw [hDisp]
      exact hp h
    have := hGdom h hRL χ ψ (u p) (v p) d e (Bk h) (Wk h) rfl hmem
    rwa [hDisp] at this
  calc
    _ ≤ _ := hdens
    _ ≤ (∏ h, G h (p.2 h)) * Res := by gcongr
    _ = _ := mul_comm _ _

open scoped Classical in
/-- **Period limit of one placed history row, tested with the wrap sign.**
For one placed ordinary history on the selected chart (unit-norm-ratio disc),
the torus row at period `L`, tested with the sign of the positive wrap set of
any output slot `k₀`, converges as `L → ∞` to the total mass of the plane
row. -/
theorem selectedPositionPlacedHistory_signTest_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor k₀ : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ) :
    let D := packet7C3SelectedChart P i
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
        ∫ᵛ x, (referenceUV_positiveWrap (packet7InitialRadius D / 2 * L.1) k₀).piecewise
            (fun _ => (1 : ℂ)) (fun _ => -1) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow
            (nativePositionShellGeometryT D g j L.1) A pick H root χ ψ dirs keepSource anchor
              U factor])
      (Filter.comap Subtype.val atTop)
      (𝓝 (∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow
          (nativePositionShellGeometryP D g j) A pick H root χ ψ dirs keepSource anchor
            U factor])) := by
  intro D
  let ι := {L : ℝ // 0 < L}
  let l : Filter ι := Filter.comap Subtype.val atTop
  have : l.NeBot := comap_val_atTop_neBot
  let σ := packet7InitialRadius D / 2
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by positivity
  have hF (L : ι) : Fact (0 < σ * L.1) := ⟨mul_pos hσ L.2⟩
  have hTat : Tendsto (fun L : ι => σ * L.1) l atTop :=
    (tendsto_const_mul_atTop_of_pos hσ).2 tendsto_comap
  -- the history data
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let n := H.1.val.toList.length
  let X := Fin n → ℝ × ℝ
  let shifted (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (k : Σ i, Fin (f i)) := shifted p k.1 (.inl k.2)
  let bl (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
  let wh (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
  let ret (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun h => pos p (pick (.inr (.inr h))))
      (fun l => shifted p (keepSource l).1 (.inr (keepSource l).2))
  let dI (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
  let eI (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
  let dens (C : Matrix (Fin q) (Fin q) ℂ) := nativePositionHistoryDensity A C H.1.val H.2.val
  let μ := referenceUV_coefficientProduct U
  have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let mX : Measure X := Measure.pi fun _ => volume
  let S (L : ι) : Set X := Set.univ.pi fun _ => Metric.closedBall (0 : ℝ × ℝ) (σ * L.1 / 2)
  let CL (L : ι) (p : Y × X) :=
    nativeOrdinaryLabelledPlacementCovariance D g j L.1 χ ψ (bl p) (wh p) dI eI
  let CP (p : Y × X) := nativeSquarePlanarPlacementCovariance D g j χ ψ (bl p) (wh p) dI eI
  let DL (L : ι) (p : Y × X) : ℂ :=
    haveI := hF L
    referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p)) *
      (factor * dens (CL L p))
  let kL (L : ι) (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    haveI := hF L
    referenceUV_wrapReanchor (σ * L.1) anchor (ret p)
  let TL (L : ι) (z : (Fin t ⊕ Fin m) → ℝ × ℝ) : ℂ :=
    haveI := hF L
    (referenceUV_positiveWrap (σ * L.1) k₀).piecewise (fun _ => (1 : ℂ)) (fun _ => -1) z
  let D₀ (p : Y × X) : ℂ := 1 * (factor * dens (CP p))
  let keep₀ (p : Y × X) := referenceUV_reanchor anchor (ret p)
  -- measurability
  have hPlaced : Measurable (fun p : Y × X => shifted p) :=
    nativePositionHistoryPlacement_measurable A pick H root
  have hPos (k : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p k) :=
    (measurable_pi_apply (.inl k.2 : Fin (f k.1) ⊕ Fin (src k.1))).comp
      ((measurable_pi_apply k.1).comp hPlaced)
  have hRet : Measurable ret := by
    apply Measurable.of_eval
    intro o
    cases o with
    | inl o => exact hPos (pick (.inr (.inr o)))
    | inr o =>
        let a := keepSource o
        exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
          ((measurable_pi_apply a.1).comp hPlaced)
  have hBl : Measurable bl := Measurable.of_eval fun h => hPos (pick (.inl h))
  have hWh : Measurable wh := Measurable.of_eval fun h => hPos (pick (.inr (.inl h)))
  have hBBF : Measurable dens :=
    (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable
  have hBW : Measurable (fun p : Y × X => (bl p, wh p)) := hBl.prodMk hWh
  have hCL (L : ι) : Measurable (CL L) := by
    have h := (measurable_nativeOrdinaryLabelledPlacementCovariance D g j L.2 χ ψ dI eI).comp hBW
    exact h
  have hCP : Measurable CP := by
    have h := (measurable_nativePositionPlaneCovariance D g j hz χ ψ dI eI).comp hBW
    exact h
  have hDL (L : ι) : Measurable (DL L) := by
    have := hF L
    exact ((measurable_of_countable (fun a : (Fin t ⊕ Fin m) → ℤ × ℤ => referenceUV_liftSign a)).comp
      ((referenceUV_wrapImages_measurable (σ * L.1) anchor).comp hRet)).mul
        (measurable_const.mul (hBBF.comp (hCL L)))
  have hkL (L : ι) : Measurable (kL L) := by
    have := hF L
    exact (referenceUV_wrapReanchor_measurable (σ * L.1) anchor).comp hRet
  have hTL (L : ι) : Measurable (TL L) := by
    have := hF L
    exact Measurable.piecewise (referenceUV_positiveWrap_measurable (σ * L.1) k₀)
      measurable_const measurable_const
  have hD₀ : Measurable D₀ := measurable_const.mul (measurable_const.mul (hBBF.comp hCP))
  have hk₀ : Measurable keep₀ := (referenceUV_reanchor_measurable anchor).comp hRet
  -- the displacement of each tree line is its translation variable
  have hDisp (p : Y × X) (h : Fin n) : wh p (jetKernelOneStepHistoryWhiteEmbedding H.2.val h) -
      bl p (jetKernelOneStepHistoryBlackEmbedding H.2.val h) = p.2 h := by
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have : Fact ((0 : ℝ) < 1 * 1) := ⟨by norm_num⟩
    exact (nativeLabelledPlacementChart_retainedSources (T := 1) 1 0 le_rfl A pick hb hw H root
      p.1 keepSource anchor).1 p.2 h
  have hn (h : Fin n) : (dI (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
      (eI (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length ≤ 4 := by
    exact (Nat.add_le_add (hDirs _ _) (hDirs _ _)).trans (le_refl 4)
  obtain ⟨G, hG0, hGi, hGdom⟩ := selectedOrdinaryHistoryDensity_torusDomination P i g j hz A
    H.1.val H.2.val χ ψ dI eI hn μ.variation bl wh hDisp
  let Gd (p : Y × X) : ℝ := ‖factor‖ * G p
  have hGd0 (p : Y × X) : 0 ≤ Gd p := mul_nonneg (norm_nonneg _) (hG0 p)
  have hGdi : Integrable Gd (μ.variation.prod mX) := hGi.const_mul _
  have hDLbound (L : ι) (hL : 1 ≤ R * L.1) (p : Y × X) (hp : p.2 ∈ S L) :
      ‖DL L p‖ ≤ Gd p := by
    have := hF L
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))‖ = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one
        (referenceUV_wrapImages (σ * L.1) anchor (ret p)) with h1 | h1 <;> simp [h1]
    change ‖_ * (factor * dens (CL L p))‖ ≤ _
    rw [norm_mul, hsign, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hGdom L.1 L.2 hL p fun h => hp h (Set.mem_univ _))
      (norm_nonneg _)
  -- pointwise behaviour at a fixed point
  have hpt (p : Y × X) : (∀ᶠ L in l, p.2 ∈ S L) ∧ (∀ᶠ L in l, TL L (kL L p) = 1) ∧
      Tendsto (fun L => DL L p) l (𝓝 (D₀ p)) := by
    have hW1 := hTat.eventually (referenceUV_wrap_eventually_planar anchor (ret p))
    have hW2 := hTat.eventually (referenceUV_wrap_eventually_planar k₀ (keep₀ p))
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hTat.eventually_ge_atTop (2 * ∑ h, ‖p.2 h‖)] with L hL
      intro h _
      rw [Metric.mem_closedBall, dist_zero_right]
      have := Finset.single_le_sum (f := fun h => ‖p.2 h‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ h)
      linarith
    · filter_upwards [hW1, hW2] with L h1 h2
      have := hF L
      have e1 := (h1 (hF L)).1
      have e2 := (h2 (hF L)).2.2.2
      change (referenceUV_positiveWrap (σ * L.1) k₀).piecewise (fun _ => (1 : ℂ)) (fun _ => -1)
        (referenceUV_wrapReanchor (σ * L.1) anchor (ret p)) = 1
      rw [e1]
      exact Set.piecewise_eq_of_mem _ _ _ e2
    · have hsgn : ∀ᶠ L in l, (haveI := hF L;
          referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))) = 1 := by
        filter_upwards [hW1] with L h1
        exact (h1 (hF L)).2.2.1
      have hcov : Tendsto (fun L : ι => CL L p) l (𝓝 (CP p)) :=
        (tendsto_nativeSquarePlacementCovariance D g j hz χ ψ (bl p) (wh p) dI eI).comp
          tendsto_comap
      have hden : Tendsto (fun L : ι => factor * dens (CL L p)) l
          (𝓝 (factor * dens (CP p))) :=
        tendsto_const_nhds.mul
          (((continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).tendsto
            (CP p)).comp hcov)
      refine (hden.const_mul 1).congr' ?_
      filter_upwards [hsgn] with L hL
      change 1 * _ = (haveI := hF L;
        referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))) * _
      rw [hL]
  -- dominated convergence
  have hR1 : ∀ᶠ L in l, 1 ≤ R * L.1 :=
    ((tendsto_const_mul_atTop_of_pos hR).2 tendsto_comap).eventually_ge_atTop 1
  have hTLn (L : ι) (z : (Fin t ⊕ Fin m) → ℝ × ℝ) : ‖TL L z‖ ≤ 1 := by
    have := hF L
    change ‖(referenceUV_positiveWrap (σ * L.1) k₀).piecewise (fun _ => (1 : ℂ)) (fun _ => -1) z‖ ≤ 1
    by_cases hz : z ∈ referenceUV_positiveWrap (σ * L.1) k₀
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]; simp
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]; simp
  have hbound : ∀ᶠ L in l, ∀ p, p.2 ∈ S L → ‖TL L (kL L p) * DL L p‖ ≤ Gd p := by
    filter_upwards [hR1] with L hL p hp
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖DL L p‖ := mul_le_mul_of_nonneg_right (hTLn L _) (norm_nonneg _)
      _ ≤ Gd p := by rw [one_mul]; exact hDLbound L hL p hp
  have hS (L : ι) : MeasurableSet (S L) :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hDLi : ∀ᶠ L in l, Integrable (DL L) (μ.variation.prod (mX.restrict (S L))) := by
    filter_upwards [hR1] with L hL
    have hres : μ.variation.prod (mX.restrict (S L)) =
        (μ.variation.prod mX).restrict (Set.univ ×ˢ S L) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hres]
    refine (hGdi.restrict (s := Set.univ ×ˢ S L)).mono' (hDL L).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (hS L))] with p hp
    exact hDLbound L hL p hp.2
  have hD₀b (p : Y × X) : ‖D₀ p‖ ≤ Gd p := by
    obtain ⟨hin, -, hlim⟩ := hpt p
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [hin, hR1] with L hL h1
    exact hDLbound L h1 p hL
  have hD₀i : Integrable D₀ (μ.variation.prod mX) :=
    hGdi.mono' hD₀.aestronglyMeasurable (ae_of_all _ hD₀b)
  have key := tendsto_pinnedHistoryPushforward_integral μ mX S DL kL TL D₀ keep₀ (fun _ => 1)
    (by filter_upwards [hDLi] with L hL; exact ⟨hS L, hDL L, hL, hkL L, hTL L⟩)
    hD₀ hD₀i hk₀ measurable_const Gd hGd0 hGdi hbound
    (ae_of_all _ fun p => by
      obtain ⟨hin, hT1, hlim⟩ := hpt p
      refine ⟨hin, ?_⟩
      have := hlim.const_mul 1
      refine this.congr' ?_
      filter_upwards [hT1] with L hL
      rw [hL])
  refine key.congr' (Eventually.of_forall fun L => ?_)
  have := hF L
  have hrow : nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L.1) A pick H
      root χ ψ dirs keepSource anchor U factor =
      pinnedHistoryPushforward μ (mX.restrict (S L)) (DL L) (kL L) := by
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    change pinnedHistoryPushforward μ (Measure.pi fun _ => (volume : Measure (ℝ × ℝ)).restrict
      (Metric.closedBall 0 (σ * L.1 / 2))) _ _ = _
    rw [← Measure.restrict_pi_pi]
    rfl
  change _ = ∫ᵛ x, TL L x ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow
    (nativePositionShellGeometryT D g j L.1) A pick H root χ ψ dirs keepSource anchor U factor]
  rw [hrow]

end TiltedIsing.Impl.Reference.Packet7R1
