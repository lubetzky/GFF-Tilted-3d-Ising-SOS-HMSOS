-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryMoment
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.RG.SelectedMovingRatioWickEntry
import all TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass
import TiltedIsing.Impl.Reference.PlanePrescribedHistoryMass
import TiltedIsing.Impl.Reference.PlanePrescribedLineMass
import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Signed slope limit of an auxiliary history at a fixed ratio -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem affineDisplacement_norm_le {I : Type*} [Fintype I] [Nonempty I]
  {R : ℝ} (hR : 0 < R) (k₀ k₁ : I) (axis : Fin 2) (a₀ a₁ : ℂ)
  (x : I → ℝ × ℝ) (u : ℝ × ℝ)
    (hu : ‖u‖ ≤ ‖x k₁ - x k₀‖) :
    ‖a₀ + a₁ * (nativePositionQuadraticComponent u axis : ℂ)‖ ≤
      (‖a₀‖ + ‖a₁‖ * R⁻¹) * (referencePlanar_steinerWeight 0 (R • x)).toReal := by
  let W := (referencePlanar_steinerWeight 0 (R • x)).toReal
  have hw : 1 ≤ W := by
    have h := referencePlanar_steinerWeight_one_le 0 le_rfl (R • x)
    exact ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hu' := (norm_nativePositionQuadraticComponent_le u axis).trans
    (hu.trans (norm_sub_le_inv_mul_steinerWeight_zero hR x k₀ k₁))
  calc
    _ ≤ ‖a₀‖ + ‖a₁‖ * ‖(nativePositionQuadraticComponent u axis : ℂ)‖ := by
      rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖a₀‖ * W + ‖a₁‖ * (R⁻¹ * W) :=
      add_le_add (le_mul_of_one_le_right (norm_nonneg _) hw)
        (mul_le_mul_of_nonneg_left hu' (norm_nonneg _))
    _ = _ := by dsimp [W]; ring

open scoped Classical in
private theorem affineWrapTest_norm_le {t m : ℕ} (T : ℝ) [Fact (0 < T)]
    {R : ℝ} (hR : 0 < R) (anchor k₀ k₁ : Fin t ⊕ Fin m) (axis : Fin 2) (a₀ a₁ : ℂ)
    (x : (Fin t ⊕ Fin m) → ℝ × ℝ) :
    let g (y : (Fin t ⊕ Fin m) → ℝ × ℝ) :=
      a₀ + a₁ * (nativePositionQuadraticComponent (referenceUV_wrapReanchor T k₀ y k₁) axis : ℂ)
    let A := g ∘ referenceUV_wrapReanchor T k₀
    ‖(referenceUV_positiveWrap T k₀).piecewise A (-A) (referenceUV_wrapReanchor T anchor x)‖ ≤
      (‖a₀‖ + ‖a₁‖ * R⁻¹) * (referencePlanar_steinerWeight 0 (R • x)).toReal := by
  classical
  intro g A
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let y := referenceUV_wrapReanchor T anchor x
  have h : ‖(referenceUV_positiveWrap T k₀).piecewise A (-A) y‖ = ‖A y‖ := by
    by_cases hy : y ∈ referenceUV_positiveWrap T k₀
    · exact congrArg norm (Set.piecewise_eq_of_mem _ _ _ hy)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.neg_apply, norm_neg]
  change ‖(referenceUV_positiveWrap T k₀).piecewise A (-A) y‖ ≤ _
  rw [h]
  dsimp only [A, Function.comp_apply, g, y]
  simp only [referenceUV_wrapReanchor_wrapReanchor]
  have hu : ‖referenceUV_wrapReanchor T k₀ x k₁‖ ≤ ‖x k₁ - x k₀‖ :=
    norm_referenceUV_wrapReanchor_apply_le T k₀ x k₁
  exact affineDisplacement_norm_le hR k₀ k₁ axis a₀ a₁ x _ hu

open scoped Classical in
/-- With the incoming ratio frozen, the signed wrapped affine test of
one placed history tends to its planar test. The constant and linear
choices give the mass and slope needed by the kinetic contact. -/
theorem selectedPositionPlacedHistory_affineTest_tendsto_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
    (hz : ‖z‖ < 1/4)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor k₀ k₁ : Fin t ⊕ Fin m) (axis : Fin 2) (a₀ a₁ : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hWin : ∀ i, (∫⁻ y, referencePlanar_steinerWeight 0 (((2 : ℝ)^j)⁻¹ • y) ∂(U i).variation) < ⊤) :
    let D := packet7C3SelectedChart P i
    (nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z) A pick H root χ ψ dirs
        keepSource anchor U factor).Integrable
      (fun x => a₀ + a₁ * (nativePositionQuadraticComponent (x k₁ - x k₀) axis : ℂ)) ∧
    (∀ᶠ L : {L : ℝ // 0 < L} in Filter.comap Subtype.val atTop,
      haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
        ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
      IsFiniteMeasure (nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L.1)
        A pick H root χ ψ dirs keepSource anchor U factor).variation) ∧
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
        let gL : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ := fun x =>
          a₀ + a₁ * (nativePositionQuadraticComponent
            (referenceUV_wrapReanchor (packet7InitialRadius D / 2 * L.1) k₀ x k₁) axis : ℂ)
        ∫ᵛ x, (referenceUV_positiveWrap (packet7InitialRadius D / 2 * L.1) k₀).piecewise
            (gL ∘ referenceUV_wrapReanchor (packet7InitialRadius D / 2 * L.1) k₀)
            (-(gL ∘ referenceUV_wrapReanchor (packet7InitialRadius D / 2 * L.1) k₀)) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow
            (selectedTorusGeometryAtRatio D z j L.1) A pick H root χ ψ dirs keepSource anchor
              U factor])
      (Filter.comap Subtype.val atTop)
      (𝓝 (∫ᵛ x, a₀ + a₁ * (nativePositionQuadraticComponent (x k₁ - x k₀) axis : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow
          (nativePositionShellGeometryPAtRatio D j z) A pick H root χ ψ dirs keepSource anchor
            U factor])) := by
  intro D
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by positivity
  let T₀ : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ := fun x =>
    a₀ + a₁ * (nativePositionQuadraticComponent (x k₁ - x k₀) axis : ℂ)
  let C := ‖a₀‖ + ‖a₁‖ * R⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  have hT₀ : Measurable T₀ :=
    measurable_const.add ((measurable_slopeComponent k₀ k₁ axis).const_mul a₁)
  have hT₀b (x : (Fin t ⊕ Fin m) → ℝ × ℝ) :
      ‖T₀ x‖ ≤ C * (referencePlanar_steinerWeight 0 (R • x)).toReal :=
    affineDisplacement_norm_le hR k₀ k₁ axis a₀ a₁ x (x k₁ - x k₀) le_rfl
  refine ⟨?_, ?_⟩
  · -- integrability of the plane slope test
    have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
      simp only [nativeStepRatio, gmt20NativePotential_zero_coupling, scalarRatio_zero_potential]
      norm_num
    obtain ⟨κp, hκp, hPl⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient P
    obtain ⟨_, _, hmass⟩ := hPl i 0 j z hFree hz.le 0 le_rfl hκp.le A pick hb hw H root χ ψ dirs
      hDirs hSlots keepSource anchor U factor hWin
    change (∫⁻ y, referencePlanar_steinerWeight 0 (R • y)
      ∂(nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z) A pick H root
        χ ψ dirs keepSource anchor U factor).variation) < ⊤ at hmass
    refine ⟨hT₀.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_ :
      _ ≤ ∫⁻ z, ENNReal.ofReal C * referencePlanar_steinerWeight 0 (R • z) ∂_) ?_
    · rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (hT₀b z)).trans_eq ?_
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal]
      exact ENNReal.ofReal_ne_top
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass
  let ι := {L : ℝ // 0 < L}
  let l : Filter ι := Filter.comap Subtype.val atTop
  have : l.NeBot := comap_val_atTop_neBot
  let σ := packet7InitialRadius D / 2
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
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
    torusCovarianceAtRatio D z j L.1 χ ψ (bl p) (wh p) dI eI
  let CP (p : Y × X) := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (bl p) (wh p) dI eI
  let DL (L : ι) (p : Y × X) : ℂ :=
    haveI := hF L
    referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p)) *
      (factor * dens (CL L p))
  let kL (L : ι) (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    haveI := hF L
    referenceUV_wrapReanchor (σ * L.1) anchor (ret p)
  let gL (L : ι) (x : (Fin t ⊕ Fin m) → ℝ × ℝ) : ℂ :=
    haveI := hF L
    a₀ + a₁ * (nativePositionQuadraticComponent (referenceUV_wrapReanchor (σ * L.1) k₀ x k₁) axis : ℂ)
  let TL (L : ι) (z : (Fin t ⊕ Fin m) → ℝ × ℝ) : ℂ :=
    haveI := hF L
    (referenceUV_positiveWrap (σ * L.1) k₀).piecewise
      (gL L ∘ referenceUV_wrapReanchor (σ * L.1) k₀)
      (-(gL L ∘ referenceUV_wrapReanchor (σ * L.1) k₀)) z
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
    have h := (measurable_torusCovarianceAtRatio D z j L.2 χ ψ dI eI).comp hBW
    exact h
  have hCP : Measurable CP := by
    have h := (measurable_nativeSquarePlanarPlacementCovarianceAtRatio D j (hz.trans (by norm_num)) χ ψ dI eI).comp hBW
    exact h
  have hDL (L : ι) : Measurable (DL L) := by
    have := hF L
    exact ((measurable_of_countable (fun a : (Fin t ⊕ Fin m) → ℤ × ℤ => referenceUV_liftSign a)).comp
      ((referenceUV_wrapImages_measurable (σ * L.1) anchor).comp hRet)).mul
        (measurable_const.mul (hBBF.comp (hCL L)))
  have hkL (L : ι) : Measurable (kL L) := by
    have := hF L
    exact (referenceUV_wrapReanchor_measurable (σ * L.1) anchor).comp hRet
  have hgL (L : ι) : Measurable (gL L) := by
    have := hF L
    have hd : Measurable fun x : (Fin t ⊕ Fin m) → ℝ × ℝ =>
        referenceUV_wrapReanchor (σ * L.1) k₀ x k₁ :=
      (measurable_pi_apply k₁).comp (referenceUV_wrapReanchor_measurable (σ * L.1) k₀)
    apply measurable_const.add
    apply Measurable.const_mul
    change Measurable fun x => (nativePositionQuadraticComponent
      (referenceUV_wrapReanchor (σ * L.1) k₀ x k₁) axis : ℂ)
    unfold nativePositionQuadraticComponent
    fin_cases axis
    · exact Complex.measurable_ofReal.comp (measurable_fst.comp hd)
    · exact Complex.measurable_ofReal.comp (measurable_snd.comp hd)
  have hTL (L : ι) : Measurable (TL L) := by
    have := hF L
    have h1 := (hgL L).comp (referenceUV_wrapReanchor_measurable (σ * L.1) k₀)
    exact Measurable.piecewise (referenceUV_positiveWrap_measurable (σ * L.1) k₀) h1 h1.neg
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
  obtain ⟨G, hG0, hGi, hGm, hGdom⟩ := selectedHistoryDensity_torusDomination_moment_atRatio P i j A H.1.val H.2.val χ ψ dI eI hn bl wh hDisp
  -- the incoming weight
  let Wy (y : Y) : ℝ := ∏ i, (referencePlanar_steinerWeight 0 (R • y i)).toReal
  have hWy0 (y : Y) : 0 ≤ Wy y := Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hWyi : Integrable Wy μ.variation := by
    have hWi (i : Fin (r+1)) : Integrable
        (fun y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ =>
          (referencePlanar_steinerWeight 0 (R • y)).toReal) (U i).variation := by
      have := hSlots i
      exact integrable_toReal_of_lintegral_ne_top
        ((referencePlanar_steinerWeight_measurable 0).comp
          (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)).aemeasurable
        (hWin i).ne
    exact (Integrable.fintype_prod_dep (f := fun i (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) =>
      (referencePlanar_steinerWeight 0 (R • y)).toReal) hWi).mono_measure
        (referenceUV_coefficientProduct_variation_le U)
  let Ex (x : X) : ℝ := (∏ h, referenceUV_steinerEdgeWeight 0 (R • x h) (0 : ℝ × ℝ)) * G x
  have hEx0 (x : X) : 0 ≤ Ex x :=
    mul_nonneg (Finset.prod_nonneg fun _ _ =>
      zero_le_one.trans (one_le_referenceUV_steinerEdgeWeight_zero _ _)) (hG0 x)
  let Gs (p : Y × X) : ℝ := (‖factor‖ * C) * (Wy p.1 * Ex p.2)
  have hGs0 (p : Y × X) : 0 ≤ Gs p :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hC)
      (mul_nonneg (hWy0 _) (hEx0 _))
  have hGsi : Integrable Gs (μ.variation.prod mX) := (hWyi.mul_prod hGm).const_mul _
  let Gd (p : Y × X) : ℝ := ‖factor‖ * (1 * G p.2)
  have hGdi : Integrable Gd (μ.variation.prod mX) :=
    ((integrable_const (1 : ℝ)).mul_prod hGi).const_mul _
  have hDLbound (L : ι) (hL : 1 ≤ R * L.1) (p : Y × X) (hp : p.2 ∈ S L) :
      ‖DL L p‖ ≤ Gd p := by
    have := hF L
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))‖ = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one
        (referenceUV_wrapImages (σ * L.1) anchor (ret p)) with h1 | h1 <;> simp [h1]
    change ‖_ * (factor * dens (CL L p))‖ ≤ _
    rw [norm_mul, hsign, one_mul, norm_mul]
    change _ ≤ ‖factor‖ * (1 * G p.2)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (hGdom L.1 L.2 hL z (hz.le.trans (by norm_num)) p fun h => hp h (Set.mem_univ _))
      (norm_nonneg _)
  -- the test is paid by the planar weight of the incoming blocks and the tree lines
  have hTLb (L : ι) (p : Y × X) : ‖TL L (kL L p)‖ ≤
      C * (Wy p.1 * ∏ h, referenceUV_steinerEdgeWeight 0 (R • p.2 h) (0 : ℝ × ℝ)) := by
    have := hF L
    have hAff := affineWrapTest_norm_le (σ * L.1) hR anchor k₀ k₁ axis a₀ a₁ (ret p)
    change ‖TL L (kL L p)‖ ≤ C * (referencePlanar_steinerWeight 0 (R • ret p)).toReal at hAff
    refine hAff.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hg := (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor
      R 0 hR le_rfl hSlots p.1 p.2).2
    have hne : (∏ i, referencePlanar_steinerWeight 0 (R • p.1 i)) *
        ∏ h : Fin n, ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 (R • p.2 h) 0) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
        (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    refine (ENNReal.toReal_mono hne hg).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun h _ => ENNReal.toReal_ofReal ?_
    exact zero_le_one.trans (one_le_referenceUV_steinerEdgeWeight_zero _ _)
  -- pointwise behaviour at a fixed point
  have hpt (p : Y × X) : (∀ᶠ L in l, p.2 ∈ S L) ∧
      Tendsto (fun L => TL L (kL L p) * DL L p) l (𝓝 (T₀ (keep₀ p) * D₀ p)) := by
    have hW1 := hTat.eventually (referenceUV_wrap_eventually_planar anchor (ret p))
    have hW2 := hTat.eventually (referenceUV_wrap_eventually_planar k₀ (keep₀ p))
    refine ⟨?_, ?_⟩
    · filter_upwards [hTat.eventually_ge_atTop (2 * ∑ h, ‖p.2 h‖)] with L hL
      intro h _
      rw [Metric.mem_closedBall, dist_zero_right]
      have := Finset.single_le_sum (f := fun h => ‖p.2 h‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ h)
      linarith
    · have hT : ∀ᶠ L in l, TL L (kL L p) = T₀ (keep₀ p) := by
        filter_upwards [hW1, hW2] with L h1 h2
        have := hF L
        obtain ⟨e1, -, -, -⟩ := h1 (hF L)
        obtain ⟨e2, -, -, e3⟩ := h2 (hF L)
        change (referenceUV_positiveWrap (σ * L.1) k₀).piecewise
          (gL L ∘ referenceUV_wrapReanchor (σ * L.1) k₀)
          (-(gL L ∘ referenceUV_wrapReanchor (σ * L.1) k₀))
          (referenceUV_wrapReanchor (σ * L.1) anchor (ret p)) = T₀ (keep₀ p)
        rw [e1, Set.piecewise_eq_of_mem _ _ _ e3]
        change a₀ + a₁ * (nativePositionQuadraticComponent (referenceUV_wrapReanchor (σ * L.1) k₀
          (referenceUV_wrapReanchor (σ * L.1) k₀ (keep₀ p)) k₁) axis : ℂ) = T₀ (keep₀ p)
        rw [referenceUV_wrapReanchor_wrapReanchor, e2]
        rfl
      have hsgn : ∀ᶠ L in l, (haveI := hF L;
          referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))) = 1 := by
        filter_upwards [hW1] with L h1
        exact (h1 (hF L)).2.2.1
      have hcov : Tendsto (fun L : ι => CL L p) l (𝓝 (CP p)) :=
        (selectedTorusWickMatrix_tendsto_of_moving_ratio P i j (fun _ => z) z
          tendsto_const_nhds hz χ ψ (bl p) (wh p) dI eI
          (fun h => hDirs _ _) (fun h => hDirs _ _)).comp tendsto_comap
      have hden : Tendsto (fun L : ι => factor * dens (CL L p)) l
          (𝓝 (factor * dens (CP p))) :=
        tendsto_const_nhds.mul
          (((continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).tendsto
            (CP p)).comp hcov)
      refine ((hden.const_mul 1).const_mul (T₀ (keep₀ p))).congr' ?_
      filter_upwards [hsgn, hT] with L hL hT
      rw [hT]
      change T₀ (keep₀ p) * (1 * _) = T₀ (keep₀ p) * ((haveI := hF L;
        referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))) * _)
      rw [hL]
  -- dominated convergence
  have hR1 : ∀ᶠ L in l, 1 ≤ R * L.1 :=
    ((tendsto_const_mul_atTop_of_pos hR).2 tendsto_comap).eventually_ge_atTop 1
  have hbound : ∀ᶠ L in l, ∀ p, p.2 ∈ S L → ‖TL L (kL L p) * DL L p‖ ≤ Gs p := by
    filter_upwards [hR1] with L hL p hp
    rw [norm_mul]
    calc
      _ ≤ (C * (Wy p.1 * ∏ h, referenceUV_steinerEdgeWeight 0 (R • p.2 h) (0 : ℝ × ℝ))) *
          Gd p :=
        mul_le_mul (hTLb L p) (hDLbound L hL p hp) (norm_nonneg _)
          (mul_nonneg hC (mul_nonneg (hWy0 _)
            (Finset.prod_nonneg fun _ _ =>
              zero_le_one.trans (one_le_referenceUV_steinerEdgeWeight_zero _ _))))
      _ = Gs p := by
        simp only [Gd, Gs, Ex]
        ring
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
    have hlim : Tendsto (fun L : ι => DL L p) l (𝓝 (D₀ p)) := by
      have hW1 := hTat.eventually (referenceUV_wrap_eventually_planar anchor (ret p))
      have hcov : Tendsto (fun L : ι => CL L p) l (𝓝 (CP p)) :=
        (selectedTorusWickMatrix_tendsto_of_moving_ratio P i j (fun _ => z) z
          tendsto_const_nhds hz χ ψ (bl p) (wh p) dI eI
          (fun h => hDirs _ _) (fun h => hDirs _ _)).comp tendsto_comap
      have hden : Tendsto (fun L : ι => factor * dens (CL L p)) l
          (𝓝 (factor * dens (CP p))) :=
        tendsto_const_nhds.mul
          (((continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).tendsto
            (CP p)).comp hcov)
      refine (hden.const_mul 1).congr' ?_
      filter_upwards [hW1] with L h1
      change 1 * _ = (haveI := hF L;
        referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))) * _
      rw [(h1 (hF L)).2.2.1]
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [(hpt p).1, hR1] with L hL h1
    exact hDLbound L h1 p hL
  have hD₀i : Integrable D₀ (μ.variation.prod mX) :=
    hGdi.mono' hD₀.aestronglyMeasurable (ae_of_all _ hD₀b)
  have key := tendsto_pinnedHistoryPushforward_integral μ mX S DL kL TL D₀ keep₀ T₀
    (by filter_upwards [hDLi] with L hL; exact ⟨hS L, hDL L, hL, hkL L, hTL L⟩)
    hD₀ hD₀i hk₀ hT₀ Gs hGs0 hGsi hbound (ae_of_all _ fun p => hpt p)
  have hrow (L : ι) : (haveI := hF L; nativePositionPlacedHistoryRow
      (selectedTorusGeometryAtRatio D z j L.1) A pick H
      root χ ψ dirs keepSource anchor U factor) =
      pinnedHistoryPushforward μ (mX.restrict (S L)) (DL L) (kL L) := by
    have := hF L
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    change pinnedHistoryPushforward μ (Measure.pi fun _ => (volume : Measure (ℝ × ℝ)).restrict
      (Metric.closedBall 0 (σ * L.1 / 2))) _ _ = _
    rw [← Measure.restrict_pi_pi]
    rfl
  refine ⟨?_, key.congr' (Eventually.of_forall fun L => ?_)⟩
  · filter_upwards [hDLi] with L hL
    have := hF L
    have h := (pinnedHistoryPushforward_spec μ (mX.restrict (S L)) (DL L) (hDL L) hL (kL L)
      (hkL L)).1
    rw [← hrow L] at h
    exact h
  have := hF L
  change _ = ∫ᵛ x, TL L x ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow
    (selectedTorusGeometryAtRatio D z j L.1) A pick H root χ ψ dirs keepSource anchor U factor]
  rw [hrow L]

end TiltedIsing.Impl.Reference.Packet7R1
