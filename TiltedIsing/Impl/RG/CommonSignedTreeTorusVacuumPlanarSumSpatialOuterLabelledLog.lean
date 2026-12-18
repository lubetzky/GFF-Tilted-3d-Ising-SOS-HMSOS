-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSourceSlots
import Mathlib.Tactic

/-! # Labelled Taylor coefficients of the actual finite outer log -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Weak51
open scoped ContDiff FirstSourceGaussianBanach Topology

noncomputable local instance vacuumPlanarLabelledLogRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarLabelledLogSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem vacuumPlanarSpatial_tupleAmplitude_analytic
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (w : LiquidHoneycombWeights)
    (J : Finset CoefficientRgEdge) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    AnalyticAt ℂ (fun A : CoefficientRgFiniteSource J =>
      ∏ v, movingFirstSourceCoefficient Q w J A (i.2 v)) 0 := by
  classical
  apply Finset.analyticAt_fun_prod
  intro v _
  unfold movingFirstSourceCoefficient firstSourceCombinedCoefficient
  cases i.2 v with
  | inl p =>
    unfold rgPlanarPatternSourceMultiplier
    refine (Finset.analyticAt_fun_prod _ fun x _ => ?_).mul analyticAt_const
    apply AnalyticAt.cexp'
    apply Finset.analyticAt_fun_sum
    intro j _
    split
    · exact (ContinuousLinearMap.proj j : CoefficientRgFiniteSource J →L[ℂ] ℂ).analyticAt _
    · exact analyticAt_const
  | inr e =>
    by_cases he : e ∈ J
    · simp only [ite_eq_left he, dite_eq_left he, firstSourceFreeCoefficient]
      refine analyticAt_const.mul ?_
      exact ((ContinuousLinearMap.proj (⟨e,he⟩ : J)).analyticAt (0 : CoefficientRgFiniteSource J)).cexp'.sub
        analyticAt_const
    · simp only [ite_eq_right he]
      exact analyticAt_const

private theorem vacuumPlanarSpatial_scatter_iteratedFDeriv
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {J : Finset CoefficientRgEdge} (e : Fin 2 → J) (f : CoefficientRgFiniteSource J → A)
    (hf : AnalyticAt ℂ f 0) {n : ℕ} (slots : Fin n → Fin 2) :
    iteratedFDeriv ℂ n (f ∘ vacuumPlanarSpatialSourceScatter e) 0
        (fun i => Pi.single (slots i) 1) =
      iteratedFDeriv ℂ n f 0 (fun i => Pi.single (e (slots i)) 1) := by
  let L := vacuumPlanarSpatialSourceScatter e
  obtain ⟨U, hsub, hU, hz⟩ := mem_nhds_iff.mp
    (show {x | AnalyticAt ℂ f x} ∈ 𝓝 0 from hf.eventually_analyticAt)
  have hpre := hU.preimage L.continuous
  have hLz : L 0 ∈ U := by simpa only [map_zero] using hz
  have hdiff : ContDiffOn ℂ n f U :=
    (show AnalyticOnNhd ℂ f U from fun _ hx => hsub hx).contDiffOn_of_completeSpace
  have hchain := L.iteratedFDerivWithin_comp_right hdiff hU.uniqueDiffOn hpre.uniqueDiffOn hLz
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre hLz, iteratedFDerivWithin_of_isOpen n hU hLz,
    map_zero] at hchain
  change iteratedFDeriv ℂ n (f ∘ L) 0 _ = _
  rw [hchain, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [L, vacuumPlanarSpatialSourceScatter_single]

/-- At a fixed outer connected order, the labelled Taylor coefficient
of the actual finite logarithm is the corresponding polynomial of
supported marked tuples. Distinct labels can select the same edge. -/
theorem vacuumPlanarSpatial_outerLog_labelled_eq_markedOuterOrder
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {N d : ℕ} (loc : HexVertex → Fin N) (s : Fin N → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (r : ℕ) {n : ℕ} (slots : Fin n → Fin 2) :
    let J := Finset.univ.image e
    let lbl (i : Fin 2) : J := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin N) (Fin N) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin N) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin N) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (LinearMap.id.comp F))).toLinearMap
    let X (t : Fin 2 → ℂ) := ∑ x ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e t) x
    let log (t : Fin 2 → ℂ) :=
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E (X t)) (r+1)
    (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n log 0 (fun i => Pi.single (slots i) 1) =
      vacuumPlanarSpatial_markedOuterOrder Q K z L M sites W d (lbl ∘ slots) r := by
  classical
  intro J lbl site fast B A F E X log
  let Fits (a : FirstSourceCombinedInput) :=
    firstTreePatchSupport (firstSourceCombinedData L M a).2.2 ⊆ W.image firstTreePatchVertexEquiv
  let Allowed : Set (Fin (r+1) → FirstSourceCombinedInput) := {a | ∀ v, Fits (a v)}
  letI supportedFinite : Finite {a : FirstSourceCombinedInput // Fits a} :=
    vacuumPlanarSpatial_outerSupported_finite L M W
  have hfinite : Allowed.Finite := (Set.finite_range
    (fun a : Fin (r+1) → {a : FirstSourceCombinedInput // Fits a} => fun v => (a v).val)).subset
    (fun a ha => ⟨fun v => ⟨a v, ha v⟩, rfl⟩)
  let P := hfinite.toFinset
  let c (a : Fin (r+1) → FirstSourceCombinedInput) (U : CoefficientRgFiniteSource J) :=
    ∏ v, movingFirstSourceCoefficient Q K.weights J U (a v)
  let b (a : Fin (r+1) → FirstSourceCombinedInput) :=
    movingFirstSourceUnitTerm L M K z (firstTreeWindowSite sites d) ⟨r,a⟩
  let target (U : CoefficientRgFiniteSource J) := ∑ a ∈ P, c a U • b a
  have hc (a : Fin (r+1) → FirstSourceCombinedInput) : AnalyticAt ℂ (c a) 0 :=
    vacuumPlanarSpatial_tupleAmplitude_analytic Q K.weights J ⟨r,a⟩
  have hcb (a : Fin (r+1) → FirstSourceCombinedInput) :
      AnalyticAt ℂ (fun U => c a U • b a) 0 := by
    let Lb : ℂ →L[ℂ] Algebra d := (LinearMap.id.smulRight (b a)).toContinuousLinearMap
    exact (Lb.analyticAt (c a 0)).comp (hc a)
  have ht : AnalyticAt ℂ target 0 :=
    Finset.analyticAt_fun_sum P (fun a _ => hcb a)
  have hlog : log = target ∘ vacuumPlanarSpatialSourceScatter lbl := by
    funext t
    have he := vacuumPlanarSpatial_outerOrder_eq_markedWindow Q K z heven L M e t W loc s
      hsite site LinearMap.id r
    dsimp only at he
    change log t = _ at he
    rw [he, tsum_eq_sum (s := P)]
    · unfold target
      apply Finset.sum_congr rfl
      intro a ha
      have h : ∀ v, Fits (a v) := hfinite.mem_toFinset.mp ha
      rw [ite_eq_left h, ExteriorAlgebra.map_id, AlgHom.id_apply, movingFirstSourceSeriesTerm_eq_smul]
      rw [show (fun j : J => ∑ i, if e i = j.val then t i else 0) =
        vacuumPlanarSpatialSourceScatter lbl t from funext fun j => by
          change _ = ∑ i, if lbl i = j then t i else 0
          apply Finset.sum_congr rfl
          intro i _
          by_cases he : e i = j.val
          · rw [ite_eq_left he, ite_eq_left (show lbl i = j from Subtype.ext he)]
          · rw [ite_eq_right he, ite_eq_right (show lbl i ≠ j from fun h => he (congrArg Subtype.val h))]]
      simp only [site, neg_neg, c, b]
      rfl
    · intro a ha
      exact ite_eq_right (fun h => ha (hfinite.mem_toFinset.mpr h))
  rw [hlog, vacuumPlanarSpatial_scatter_iteratedFDeriv lbl target ht slots]
  have hD : iteratedFDeriv ℂ n target 0 =
      ∑ a ∈ P, iteratedFDeriv ℂ n (fun U => c a U • b a) 0 :=
    iteratedFDeriv_fun_sum_apply (fun a _ => (hcb a).contDiffAt)
  unfold vacuumPlanarSpatial_markedOuterOrder
  rw [tsum_eq_sum (s := P)]
  · rw [hD, sum_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [ite_eq_left (show ∀ v, Fits (a v) from hfinite.mem_toFinset.mp ha)]
    let Lb : ℂ →L[ℂ] Algebra d := (LinearMap.id.smulRight (b a)).toContinuousLinearMap
    change (n.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ n (Lb ∘ c a) 0 (fun i => Pi.single (lbl (slots i)) 1) =
      coefficientRgSourceTaylorReadout (c a) (lbl ∘ slots) • b a
    have hd := Lb.iteratedFDeriv_comp_left
      (show ContDiffAt ℂ (n : ℕ∞ω) (c a) 0 from (hc a).contDiffAt)
      (i := n) le_rfl
    have hval := DFunLike.congr_fun hd (fun i => Pi.single (lbl (slots i)) (1 : ℂ))
    refine (congrArg (fun X : Algebra d => (n.factorial : ℂ)⁻¹ • X) hval).trans ?_
    change (n.factorial : ℂ)⁻¹ •
        (iteratedFDeriv ℂ n (c a) 0 (fun i => Pi.single (lbl (slots i)) 1) • b a) = _
    rw [coefficientRgSourceTaylorReadout, smul_smul]
    rfl
  · intro a ha
    exact ite_eq_right (fun h => ha (hfinite.mem_toFinset.mpr h))

end TiltedIsing.Impl.RG.Packet3

