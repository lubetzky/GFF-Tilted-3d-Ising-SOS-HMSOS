-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeInputs
public import TiltedIsing.Impl.Reference.RouteBRetainedProbeLimit
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeMovingError
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeMassLimit
import TiltedIsing.Impl.RG.RouteBReferenceMatchedDiagonal
import TiltedIsing.Impl.RG.RouteBReferenceNativeSubsetFinite
import TiltedIsing.Impl.RG.RouteBReferenceSummedDiagonal
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import TiltedIsing.Impl.Reference.RouteBMarkedProbeOrderLimit
import TiltedIsing.Impl.Reference.SquareChartConnectedInputDivision
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import all TiltedIsing.Impl.Reference.ContinuumNativeBilinear

/-! # The summed positive probe of the actual selected run -/

public section

open Filter MeasureTheory Metric Set PowerSeries
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Compare the native positive-order logarithm on supplied signed word families.
The same fixed rows may also be used in a sampled Wick comparison. -/
theorem routeB_nativePositiveProbe_tendsto_of_suppliedWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ)
      (wOut : ℤˣ) (j : ℕ) {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
      (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
      (B κ ρ : ℝ), 0 < κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
      θ * (B * ‖g‖) ≤ 1/8 →
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := c/2*L
    let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let scale (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let row (L : ℝ) (n : ℕ) :=
      let B := nativePositionTorusTrackTarget D g w 0 j L 0
      let J := nativePositionTorusTrackTarget D g w 0 j L 1
      nativeOutgoingProbe D g wOut L (j+1)
        (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
          (substitute B) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ J))))
    ‖nativeStepRatio D g j‖ ≤ 1/201 →
    (∀ m l t, (labels.directions m l t).length ≤ 2) →
    nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (V 0) ≤
      ENNReal.ofReal (B * ‖g‖) →
    nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) (V 1) < ⊤ →
    (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
      (labels.directions m) (U L m - V m)) atTop (𝓝 0)) →
    (∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let Q := nativeReceivingLowModeProjection c L j
      (∀ m t, IsFiniteMeasure (U L m t).variation) ∧
      ∀ m (z : Finset (Fin (4 * irDim c L))),
        Summable (fun t : I m => ‖(basis _).coord z (Q
          (nativeSuccessorPairedJetWord c L (T L) amp (labels.colors m t)
            (labels.directions m t) (U L m t)))‖) ∧
        HasSum (fun t : I m => (basis _).coord z (Q
          (nativeSuccessorPairedJetWord c L (T L) amp (labels.colors m t)
            (labels.directions m t) (U L m t))))
          ((basis _).coord z (Q (nativePositionTorusTrackTarget D g w 0 j L m)))) →
    let plane (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) :=
      let dirs := fun k => labels.directions _ (p k)
      routeBPlaneOutgoingProbe D g wOut (j+1) amp K.colors (K.directions dirs)
        (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => V _ (p k))
          (fun k => scale (nativePositionTupleSector 1 k)) 1)
    (∑' n, ∑' p, ∑' K, ‖plane n p K‖ₑ) < ⊤ ∧
    Summable (fun n => ‖∑' p, ∑' K, plane n p K‖) ∧
    Tendsto (fun L => ∑' n, row L n) atTop (𝓝 (∑' n, ∑' p, ∑' K, plane n p K)) := by
  classical
  obtain ⟨θF, ΓF, κF, hθF, hΓF, hκF, hFixed⟩ := routeB_periodizedMarkedProbeOrders_tendsto_with_absolute_envelope P
  obtain ⟨θD, ΓD, κD, hθD, hΓD, hκD, hMoving⟩ := routeB_torusMarkedProbeOrders_difference_tendsto P
  let Γ := max ΓF ΓD
  let θ := max θF θD
  have hθ : 0 < θ := hθF.trans_le (le_max_left ..)
  refine ⟨θ, Γ, min κF κD, hθ, lt_min hκF hκD, ?_⟩
  intro i w g wOut j I labels U V B κ ρ hκ hκcap hρ hGram hSmallCoupling D c R T amp scale row
    hz hDirs hOrd hMarked hCmp hRead
  let A := ρ/2
  let a := A/2
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hA : 0 < A := half_pos hρ
  have ha : 0 < a := half_pos hA
  have hReserve (G : ℝ) (hG : G ≤ Γ) : a + 4 * Real.sqrt G ≤ A := by
    have h := Real.sqrt_le_sqrt hG
    dsimp [a, A]
    linarith only [h, hGram, Real.sqrt_nonneg Γ]
  have hz' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hScale (m : Fin 2) : ‖scale m‖ ≤ 4 := by
    fin_cases m
    · norm_num [scale]
    · change ‖(nativeDivisor D g j)⁻¹‖ ≤ 4
      exact (norm_nativeDivisor_inv_le_of_ratio D g j (hz.trans (by norm_num))).trans (by norm_num)
  let F (m : Fin 2) :=
    nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (V m)
  have hF (m : Fin 2) : F m < ⊤ := by
    fin_cases m
    · exact hOrd.trans_lt ENNReal.ofReal_lt_top
    · exact hMarked
  letI : ∀ m t, IsFiniteMeasure (V m t).variation := fun m =>
    isFiniteMeasure_variation_of_planeFamilyMass_lt_top (labels.degree m) (labels.positive m)
      κ ρ R R hκ.le hρ hR (labels.directions m) (V m) (hF m)
  let E (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ A R R (labels.directions m)
    (fun t => scale m^(labels.degree m t/2) • V m t)
  have hE (m : Fin 2) : E m ≤ F m := by
    apply plane_degreeReserve labels m κ ρ R A hA.le (scale m) _ V
    have h := (Real.sqrt_le_sqrt (hScale m)).trans_eq (show Real.sqrt 4 = 2 by norm_num)
    exact (mul_le_mul_of_nonneg_left h hA.le).trans_eq (by dsimp [A]; ring)
  have hSmall : ENNReal.ofReal θ * E 0 ≤ ENNReal.ofReal (1/8) := by
    apply (mul_le_mul' le_rfl ((hE 0).trans hOrd)).trans
    rw [← ENNReal.ofReal_mul hθ.le]
    exact ENNReal.ofReal_le_ofReal hSmallCoupling
  have hScaled (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ A R R
      (labels.directions m) (fun t => scale m^(labels.degree m t/2) • (U L m t - V m t))) atTop (𝓝 0) := by
    have h := routeB_nativeProbe_scaled_difference_tendsto (labels.degree m) (labels.directions m)
      T κ ρ R 4 hρ.le hR.le (by norm_num) (scale m) (hScale m) (fun L => U L m) (fun _ => V m) (hCmp m)
    simpa only [show Real.sqrt 4 = 2 by norm_num, A, Pi.sub_apply] using h
  have hWin : ∀ m t, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V m t).variation) < ⊤ := by
    intro m t
    have hf := (ENNReal.le_tsum t).trans_lt (hF m)
    apply ENNReal.lt_top_of_mul_ne_top_right hf.ne
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hS₀ (t : ℝ) (ht : t ≤ θ) : ENNReal.ofReal t * E 0 ≤ ENNReal.ofReal (1/8) :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl).trans hSmall
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
  letI : l.NeBot := comap_val_atTop_neBot
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hReads := hIndex.eventually hRead
  have hMeshEventually : ∀ᶠ L in l, planeNorm (adaptedMode L.val (0,0)) ≤ c / 2^j := by
    have hπ : Tendsto (fun L : Ioi (0 : ℝ) => Real.pi / L.val) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hIndex
    have hπ₂ : Tendsto (fun L : Ioi (0 : ℝ) => (Real.pi / L.val)^2) l (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hπ.pow 2
    have hMesh : Tendsto (fun L : Ioi (0 : ℝ) => planeNorm (adaptedMode L.val (0,0))) l (𝓝 0) := by
      simpa only [planeNorm, adaptedMode_zero_pair, add_zero, Real.sqrt_zero] using (hπ₂.add hπ₂).sqrt
    exact hMesh.eventually_le_const (div_pos (packet7InitialRadius_pos D) (pow_pos zero_lt_two _))
  obtain ⟨M, hM, hMbound, hAbs, hLimit⟩ := hFixed i g j hz' κ hκ (hκcap.trans (min_le_left ..))
    labels hDirs V a A ha (hReserve ΓF (le_max_left ..)) hWin
    (fun m => (hE m).trans_lt (hF m)) ((hS₀ θF (le_max_left ..)).trans (by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num))) wOut amp
  have hDiff := hMoving i g j hz' κ hκ (hκcap.trans (min_le_right ..)) labels hDirs U V a A ha
    (hReserve ΓD (le_max_right ..)) wOut amp
    (fun _ _ => inferInstance) (hReads.mono fun L h => (h L.property).1)
    (fun m => (hE m).trans_lt (hF m)) (hS₀ θD (le_max_right ..)) hScaled
  intro plane
  refine ⟨(ENNReal.tsum_le_tsum hAbs).trans_lt hM, ?_, ?_⟩
  · have hPlane (n : ℕ) : ‖∑' p, ∑' K, plane n p K‖ ≤ (M n).toReal :=
      le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hLimit n))
        (hMbound.mono fun L hL => by
          simpa using ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hM.ne n) (hL n))
    exact (ENNReal.summable_toReal hM.ne).of_nonneg_of_le (fun _ => norm_nonneg _) hPlane
  · as_aux_lemma =>
      let pType (n : ℕ) := NativePositionShellTuple I 1 (n+1)
      let test (L : Ioi (0 : ℝ)) (Y : NativePositionWords labels) (n : ℕ) (p : pType n)
          (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
            (fun k => labels.colors _ (p k))) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let dirs := fun k => labels.directions _ (p k)
        nativeOutgoingProbe D g wOut L.val (j+1)
          (nativeSuccessorPairedJetWord c L.val (T L.val) amp K.colors (K.directions dirs)
            (K.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs
              (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => Y _ (p k))
              (fun k => scale (nativePositionTupleSector 1 k)) 1))
      let fixed (L : Ioi (0 : ℝ)) (n : ℕ) (p : pType n) := ∑' K, test L V n p K
      let moving (L : Ioi (0 : ℝ)) (n : ℕ) (p : pType n) := ∑' K, test L (U L.val) n p K
      let error (L : Ioi (0 : ℝ)) := ∑' n, ∑' p : pType n, ∑' K,
        ‖test L (U L.val) n p K - test L V n p K‖ₑ
      have hFixedSum : ∀ᶠ L in l, Summable (fun n => ∑' p, fixed L n p) := by
        filter_upwards [hMbound] with L hL
        apply Summable.of_enorm
        exact ((ENNReal.tsum_le_tsum hL).trans_lt hM).ne
      have hActual : ∀ᶠ L in l, ∀ n, HasSum (moving L n) (row L.val n) := by
        as_aux_lemma =>
          filter_upwards [hReads, hMeshEventually] with L hL hMesh n
          have hT : 0 < T L.val := mul_pos (packet7InitialRadius_half_pos D) L.property
          haveI : Fact (0 < T L.val) := ⟨hT⟩
          haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR hT⟩
          letI : ∀ m t, IsFiniteMeasure (U L.val m t).variation := (hL L.property).1
          have hSub (p : pType n) (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
              (fun k => labels.colors _ (p k))) :
              IsFiniteMeasure ((K.coefficient (nativePositionShellGeometryT D g j L.val) 0
                (fun k => labels.directions _ (p k)) (nativePositionTupleSource (m := 1) (r := n+1))
                (fun k => U L.val _ (p k)) (fun _ => 1) 1).variation) :=
            routeB_nativeRetainedSubset_finite_at_positive_periods P i g j L.property K 0
              (fun k => labels.directions _ (p k)) (fun k v => hDirs _ _ v)
              (fun k => labels.even _ (p k)) (nativePositionTupleSource (m := 1) (r := n+1))
              (fun k => U L.val _ (p k)) (fun _ => 1) 1 hz'
          simpa only [row, nativePositionTorusTrackTarget, zero_add, ite_eq_left rfl, ite_true, (show (1 : Fin 2) ≠ 0 by decide), if_false]
            using routeB_nativeOutgoingProbe_order_hasSum_of_maskedInputs_at_chirality P i g w wOut j (n+1) hz' L.property
              labels hDirs (U L.val) hMesh (fun z => ((hL L.property).2 0 z).1)
              (fun z => by simpa only [nativePositionTorusTrackTarget, zero_add, ite_eq_left rfl, ite_true] using ((hL L.property).2 0 z).2)
              (fun z => ((hL L.property).2 1 z).1)
              (fun z => by simpa only [nativePositionTorusTrackTarget, zero_add, (show (1 : Fin 2) ≠ 0 by decide), if_false]
                using ((hL L.property).2 1 z).2) hSub
      have hError : ∀ᶠ L in l, (∑' x : Σ n, pType n, ‖moving L x.1 x.2 - fixed L x.1 x.2‖ₑ) ≤ error L := by
        refine Eventually.of_forall fun L => ?_
        rw [ENNReal.tsum_sigma']
        apply ENNReal.tsum_le_tsum
        intro n
        apply ENNReal.tsum_le_tsum
        intro p
        simp only [moving, fixed, tsum_fintype, ← Finset.sum_sub_distrib]
        exact enorm_sum_le _ _
      have hFixedLimit : Tendsto (fun L => ∑' n, ∑' p, fixed L n p) l
          (𝓝 (∑' n, ∑' p, ∑' K, plane n p K)) :=
        tendsto_tsum_of_enorm_le_envelope _ _ M hM.ne hMbound hLimit
      have h := routeB_nativePositiveProbeSum_tendsto_of_absolute_word_difference moving fixed
        (fun L n => row L.val n) error _ hFixedSum hActual hError hDiff hFixedLimit
      have hRange : range (Subtype.val : Ioi (0 : ℝ) → ℝ) ∈ (atTop : Filter ℝ) := by
        rw [Subtype.range_val]
        exact (eventually_ge_atTop (1 : ℝ)).mono fun x hx => Set.mem_Ioi.mpr (zero_lt_one.trans_le hx)
      exact (tendsto_comap'_iff hRange).mp h

/-- The positive ordinary part of the actual marked logarithm converges
to the sum of the untrimmed signed probe rows on its limiting incoming
plane words. The radius is shared across the receiving depths, and the outgoing
probe may test either chirality of the same incoming source. -/
theorem routeB_selectedNativePositiveProbe_tendsto_at_chirality_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d κ ρ : ℝ, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ),
        g ∈ ball (0 : ℂ) d → ∀ (wOut : ℤˣ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let T (L : ℝ) := c/2*L
        let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let scale (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let row (L : ℝ) (n : ℕ) :=
          let B := nativePositionTorusTrackTarget D g w 0 j L 0
          let J := nativePositionTorusTrackTarget D g w 0 j L 1
          nativeOutgoingProbe D g wOut L (j+1)
            (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
              (substitute B) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ J))))
        ∃ (I : Fin 2 → Type) (labels : NativePositionWordLabels I)
          (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels),
          (∀ m l t, (labels.directions m l t).length ≤ 2) ∧
          (∀ m, nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (V m) < ⊤) ∧
          (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
            (labels.directions m) (U L m - V m)) atTop (𝓝 0)) ∧
          (∀ᶠ L in atTop, ∀ hL : 0 < L,
            letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
            let Q := nativeReceivingLowModeProjection c L j
            (∀ m t, IsFiniteMeasure (U L m t).variation) ∧
            ∀ m (z : Finset (Fin (4 * irDim c L))),
              HasSum (fun t : I m => (basis _).coord z (Q
                (nativeSuccessorPairedJetWord c L (T L) amp (labels.colors m t)
                  (labels.directions m t) (U L m t))))
                ((basis _).coord z (Q (nativePositionTorusTrackTarget D g w 0 j L m)))) ∧
          let plane (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
              (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
                (fun k => labels.colors _ (p k))) :=
            let dirs := fun k => labels.directions _ (p k)
            routeBPlaneOutgoingProbe D g wOut (j+1) amp K.colors (K.directions dirs)
              (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
                (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => V _ (p k))
                (fun k => scale (nativePositionTupleSector 1 k)) 1)
          Summable (fun n => ‖∑' p, ∑' K, plane n p K‖) ∧
          Tendsto (fun L => ∑' n, row L n) atTop (𝓝 (∑' n, ∑' p, ∑' K, plane n p K)) := by
  classical
  obtain ⟨S, hS, hInput⟩ := routeB_selectedNativeProbeInputs_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨θ, Γ, cap, hθ, hCap, hProbe⟩ := routeB_nativePositiveProbe_tendsto_of_suppliedWords P
  obtain ⟨d₀, B, κ, ρ, hd₀, hB, hκ, hκcap, hρ, hGram, hRun⟩ :=
    hInput P hs Γ cap hCap
  refine ⟨min d₀ (1/(8*θ*B)), κ, ρ, lt_min hd₀ (by positivity), hκ, hρ, ?_⟩
  intro i w g hg wOut j D c R T amp scale row
  obtain ⟨hz, I, labels, U, V, hDirs, hOrd, hMarked, hCmp, hRead⟩ :=
    hRun i w g (ball_subset_ball (min_le_left ..) hg) j
  have hg' : ‖g‖ < 1/(8*θ*B) := (mem_ball_zero_iff.mp hg).trans_le (min_le_right ..)
  have h := (lt_div_iff₀ (by positivity : 0 < 8*θ*B)).mp hg'
  have hSmall : θ * (B * ‖g‖) ≤ 1/8 := by nlinarith only [h]
  refine ⟨I, labels, U, V, hDirs, ?_, hCmp, ?_, ?_⟩
  · intro m
    fin_cases m
    · exact hOrd.trans_lt ENNReal.ofReal_lt_top
    · exact hMarked
  · exact hRead.mono fun L hL hPos => ⟨(hL hPos).1, fun m z => ((hL hPos).2 m z).2⟩
  · exact (hProbe i w g wOut j labels U V B κ ρ hκ hκcap hρ hGram hSmall
      hz hDirs hOrd hMarked hCmp hRead).2

/-- The positive ordinary part of the actual marked logarithm converges
to the sum of the untrimmed signed probe rows on its limiting incoming
plane words. The radius is shared across the receiving depths. -/
theorem routeB_selectedNativePositiveProbe_tendsto_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d κ ρ : ℝ, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ),
        g ∈ ball (0 : ℂ) d → ∀ (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let T (L : ℝ) := c/2*L
        let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let scale (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let row (L : ℝ) (n : ℕ) :=
          let B := nativePositionTorusTrackTarget D g w 0 j L 0
          let J := nativePositionTorusTrackTarget D g w 0 j L 1
          nativeOutgoingProbe D g w L (j+1)
            (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
              (substitute B) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ J))))
        ∃ (I : Fin 2 → Type) (labels : NativePositionWordLabels I)
          (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels),
          (∀ m l t, (labels.directions m l t).length ≤ 2) ∧
          (∀ m, nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (V m) < ⊤) ∧
          (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
            (labels.directions m) (U L m - V m)) atTop (𝓝 0)) ∧
          (∀ᶠ L in atTop, ∀ hL : 0 < L,
            letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
            let Q := nativeReceivingLowModeProjection c L j
            (∀ m t, IsFiniteMeasure (U L m t).variation) ∧
            ∀ m (z : Finset (Fin (4 * irDim c L))),
              HasSum (fun t : I m => (basis _).coord z (Q
                (nativeSuccessorPairedJetWord c L (T L) amp (labels.colors m t)
                  (labels.directions m t) (U L m t))))
                ((basis _).coord z (Q (nativePositionTorusTrackTarget D g w 0 j L m)))) ∧
          let plane (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
              (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
                (fun k => labels.colors _ (p k))) :=
            let dirs := fun k => labels.directions _ (p k)
            routeBPlaneOutgoingProbe D g w (j+1) amp K.colors (K.directions dirs)
              (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
                (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => V _ (p k))
                (fun k => scale (nativePositionTupleSector 1 k)) 1)
          Summable (fun n => ‖∑' p, ∑' K, plane n p K‖) ∧
          Tendsto (fun L => ∑' n, row L n) atTop (𝓝 (∑' n, ∑' p, ∑' K, plane n p K)) := by
  obtain ⟨S, hS, h⟩ := routeB_selectedNativePositiveProbe_tendsto_at_chirality_of_proposition10
    support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, κ, ρ, hd, hκ, hρ, hRun⟩ := h P hs
  exact ⟨d, κ, ρ, hd, hκ, hρ, fun i w g hg j => hRun i w g hg w j⟩

end TiltedIsing.Impl.Reference.Packet7R1
