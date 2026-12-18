-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbePositiveAssembly
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
import all TiltedIsing.Impl.RG.RouteBReferenceNativeProbeInputs
import all TiltedIsing.Impl.RG.RouteBReferenceMatchedUnary
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import TiltedIsing.Impl.Reference.PositionShellFinite

/-! # Native period input on the signed Route B seed words -/

public section

open Filter MeasureTheory Metric Set PowerSeries
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem marked_uv_comparison_with_contact
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (T : ℝ → ℝ) (κ ρ : ℝ)
    (M : ℝ → ∀ l : NativeUVMarkedIndex,
      VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hCmp : Tendsto (fun L => nativeJetFamilyMassAt (fun l : NativeUVMarkedIndex => l.1.val)
      (T L) κ ρ 1 1 (fun _ _ => []) (fun l => M L l -
        (show VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ from
          markedUVPositionSeed D g w 1 (.inr l)))) atTop (𝓝 0)) :
    let marked := markedUVPositionLabels D w
    Tendsto (fun L => nativeJetFamilyMassAt (marked.degree 1) (T L)
      κ ρ 1 1 (marked.directions 1)
      (fun l => routeBUVMarkedInputAt D g w (M L) l -
        (show VectorMeasure ((Fin (marked.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ from
          markedUVPositionSeed D g w 1 l)))
      atTop (𝓝 0) := by
  intro marked
  apply hCmp.congr
  intro L
  unfold nativeJetFamilyMassAt
  split
  · rw [nativeJetFamilyMass, nativeJetFamilyMass, Summable.tsum_sum ENNReal.summable ENNReal.summable]
    have hBare (l : Unit) :
        routeBUVMarkedInputAt D g w (M L) (.inl l) -
          (show VectorMeasure ((Fin (marked.degree 1 (.inl l)) ⊕ Fin 1) → ℝ × ℝ) ℂ from
            markedUVPositionSeed D g w 1 (.inl l)) = 0 := sub_self _
    simp only [hBare, nativeJetMass, VectorMeasure.variation_zero, lintegral_zero_measure,
      mul_zero, tsum_zero, zero_add]
    rfl
  · rfl

private theorem selected_uv_masked_read
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (O : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (M : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
    (HasSum (fun l : NativeCenteredZeroIndex => read
      (nativeOrdinaryPairedJetWord c L T a
        (nativePositionOrdinaryTrackSeedLabels.2.colors 0 l) (fun _ => []) (O l)))
      (read (nativePositionTorusTrackTarget D g w 0 0 L 0))) →
    (HasSum (Sum.elim
      (fun _ : Unit => read (nativeSuccessorPairedJetWord c L T a
        (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
          (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹)))
      (fun k => read (nativeSuccessorPairedJetWord c L T a k.2.2 (fun _ => []) (M k))))
      (read (nativePositionTorusTrackTarget D g w 0 0 L 1))) →
    let ordinary := nativePositionOrdinaryTrackSeedLabels.2
    let marked := markedUVPositionLabels D w
    let labels := nativeColumnLabels ordinary marked
    let U := nativeColumnWords ordinary marked O (routeBUVMarkedInputAt D g w M)
    ∀ m, HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
      (labels.colors m l) (labels.directions m l) (U m l)))
      (read (nativePositionTorusTrackTarget D g w 0 0 L m)) := by
  intro c read hOrd hMark ordinary marked labels U
  have h₀ : HasSum (fun l : NativeCenteredZeroIndex => read
      (nativeSuccessorPairedJetWord c L T a (ordinary.colors 0 l)
        (ordinary.directions 0 l) (O l))) (read (nativePositionTorusTrackTarget D g w 0 0 L 0)) := by
    refine hOrd.congr_fun fun l => ?_
    exact congrArg read (nativeSuccessorPairedJetWord_ordinary _ _ _ _ _ _ _).symm
  have h₁ : HasSum (fun l : MarkedUVPositionIndex 1 => read
      (nativeSuccessorPairedJetWord c L T a (marked.colors 1 l)
        (marked.directions 1 l) (routeBUVMarkedInputAt D g w M l)))
      (read (nativePositionTorusTrackTarget D g w 0 0 L 1)) :=
    routeBUVMarkedInputAt_hasSum D g w L c T a M read _ hMark
  exact joined_masked_hasSum ordinary marked O (routeBUVMarkedInputAt D g w M)
    c L T a read (fun m => read (nativePositionTorusTrackTarget D g w 0 0 L m)) h₀ h₁

private theorem selected_uv_masked_eventually
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (O : ℝ → ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (M : ℝ → ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let ordinary := nativePositionOrdinaryTrackSeedLabels.2
    let marked := markedUVPositionLabels D w
    (∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        (∀ X, read (nativeReceivingLowModeProjection c L 0 X) = read X) →
        HasSum (fun l => read (nativeOrdinaryPairedJetWord c L (T L) a
          (ordinary.colors 0 l) (ordinary.directions 0 l) (O L l)))
          (read (nativePositionTorusTrackTarget D g w 0 0 L 0))) →
    (∀ᶠ L in atTop, ∀ [Fact (0 < T L)] [Fact (0 < (1 : ℝ)*T L)],
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, HasSum (Sum.elim
        (fun _ : Unit => read (nativeSuccessorPairedJetWord c L (T L) a
          (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
          (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
            (((c / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹)))
        (fun k => read (nativeSuccessorPairedJetWord c L (T L) a k.2.2 (fun _ => []) (M L k))))
        (read (nativePositionTorusTrackTarget D g w 0 0 L 1))) →
    let labels := nativeColumnLabels ordinary marked
    let U (L : ℝ) := nativeColumnWords ordinary marked (O L) (routeBUVMarkedInputAt D g w (M L))
    ∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let Q := nativeReceivingLowModeProjection c L 0
      ∀ m (z : Finset (Fin (4 * irDim c L))),
        HasSum (fun l => (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors m l) (labels.directions m l) (U L m l))))
          ((basis _).coord z (Q (nativePositionTorusTrackTarget D g w 0 0 L m))) := by
  intro c T a ordinary marked hOrd hMark labels U
  filter_upwards [hOrd, hMark] with L hOL hML
  intro hL
  let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let : Fact (0 < (1 : ℝ)*T L) := ⟨by simpa only [one_mul] using (Fact.out : 0 < T L)⟩
  intro Q m z
  let read := (basis _).coord z ∘ₗ Q.toLinearMap
  have hMask (x : Alg (irDim c L)) : read (Q x) = read x := by
    apply congrArg ((basis _).coord z)
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro k
    split_ifs <;> norm_num
  have ho := hOL hL read hMask
  have hm := hML read
  have h := selected_uv_masked_read D g w L (T L) a (O L) (M L) read ho hm m
  simpa only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using h

/-- The positive-order native comparison can start on the explicit
ordinary and marked words tested by the restored shell-zero lattice run. -/
theorem routeB_nativeProbeInputs_zero_of_selectedUVWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ cap : ℝ) (hρ : 1 ≤ ρ) (hcap : 0 < cap) :
    ∃ κ d B : ℝ, 0 < κ ∧ κ ≤ cap ∧ 0 < d ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let ordinary := nativePositionOrdinaryTrackSeedLabels.2
      let marked := markedUVPositionLabels D w
      let labels := nativeColumnLabels ordinary marked
      let V := nativeColumnWords ordinary marked (selectedOrdinaryUVSeedWords P i g 0)
        (markedUVPositionSeed D g w 1)
      ∃ U : ℝ → NativePositionWords labels,
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ 1 1 (labels.directions 0) (V 0) ≤
          ENNReal.ofReal (B * ‖g‖) ∧
        nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) (V 1) < ⊤ ∧
        (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ 1 1
          (labels.directions m) (U L m - V m)) atTop (𝓝 0)) ∧
        ∀ᶠ L in atTop, ∀ hL : 0 < L,
          letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          let Q := nativeReceivingLowModeProjection c L 0
          (∀ m l, IsFiniteMeasure (U L m l).variation) ∧
          ∀ m (z : Finset (Fin (4 * irDim c L))),
            let row (l : _) := (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) a
              (labels.colors m l) (labels.directions m l) (U L m l)))
            Summable (fun l => ‖row l‖) ∧
            HasSum row ((basis _).coord z (Q (nativePositionTorusTrackTarget D g w 0 0 L m))) := by
  classical
  obtain ⟨κO, dO, B, hκO, hdO, hB, hOrd⟩ := routeB_selectedOrdinaryUVWords_read_of_cutoffLimits P ρ hρ
  obtain ⟨_, κM, dM, _, hκM, hdM, hMark⟩ := routeB_selectedNativeMarkedUVSeed_of_properWords P ρ hρ
  let κ := min cap (min κO κM)
  have hκ : 0 < κ := lt_min hcap (lt_min hκO hκM)
  have hκ₀ : κ ≤ κO := (min_le_right ..).trans (min_le_left ..)
  have hκ₁ : κ ≤ κM := (min_le_right ..).trans (min_le_right ..)
  refine ⟨κ, min dO dM, B, hκ, min_le_left .., lt_min hdO hdM, hB, ?_⟩
  intro i w g hg D c T a ordinary marked labels V
  obtain ⟨O, _, hMass₀, hCmp₀, hRead₀⟩ := hOrd i g (hg.trans_le (min_le_left ..))
  obtain ⟨M, hMass₁, hCmp₁, hRead₁⟩ :=
    hMark i g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_right ..))) w
  let U₁ (L : ℝ) := routeBUVMarkedInputAt D g w (M L)
  let U (L : ℝ) := nativeColumnWords ordinary marked (O L) (U₁ L)
  let slots₀ (l : NativeCenteredZeroIndex) : Nonempty (Fin (ordinary.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, ordinary.positive 0 l⟩⟩
  let slots₁ (l : MarkedUVPositionIndex 1) : Nonempty (Fin (marked.degree 1 l) ⊕ Fin 1) :=
    ⟨.inr ⟨0, by decide⟩⟩
  have h₀ : nativeJetPlaneFamilyMass (labels.degree 0) κ ρ 1 1 (labels.directions 0) (V 0) ≤
      ENNReal.ofReal (B * ‖g‖) :=
    (nativeJetPlaneFamilyMass_mono_spatial _ slots₀ hκ₀ ρ 1 1 _ _).trans hMass₀
  have h₁ : nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) (V 1) < ⊤ :=
    (nativeJetPlaneFamilyMass_mono_spatial _ slots₁ hκ₁ ρ 1 1 _ _).trans_lt hMass₁
  have hFull := marked_uv_comparison_with_contact D g w T κM ρ M hCmp₁
  have hCmp (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ 1 1
      (labels.directions m) (U L m - V m)) atTop (𝓝 0) := by
    as_aux_lemma =>
      fin_cases m
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmp₀ (fun _ => bot_le) ?_
        intro L
        exact nativeJetFamilyMassAt_mono_spatial _ slots₀ (T L) hκ₀ ρ 1 1 _ _
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFull (fun _ => bot_le) ?_
        intro L
        exact nativeJetFamilyMassAt_mono_spatial _ slots₁ (T L) hκ₁ ρ 1 1 _ _
  have hFinite (m : Fin 2) : nativeJetPlaneFamilyMass (labels.degree m) κ ρ 1 1
      (labels.directions m) (V m) < ⊤ := by
    fin_cases m
    · exact h₀.trans_lt ENNReal.ofReal_lt_top
    · exact h₁
  have hDirs (m : Fin 2) : ∀ l k, (labels.directions m l k).length ≤ 2 := by
    fin_cases m <;> exact fun _ _ => Nat.zero_le _
  have hAbs := masked_input_mass labels hDirs D 0 κ ρ hκ (zero_lt_one.trans_le hρ) U V
    (by simpa only [pow_zero, inv_one] using hFinite)
    (by simpa only [pow_zero, inv_one] using hCmp)
  refine ⟨U, h₀, h₁, hCmp, ?_⟩
  have hRead := selected_uv_masked_eventually D g w O M hRead₀
    (hRead₁.mono fun _ h => by
      intro hT hOneT
      exact (@h hT hOneT).2)
  refine (hAbs.and hRead).mono ?_
  rintro L ⟨hA, hR⟩ hL
  exact ⟨(hA hL).1, fun m z => ⟨(hA hL).2 m z, hR hL m z⟩⟩

/-- In a positive native order the only retained subsets that can
contribute have an internal pair. Keep the marked label as the root
coordinate, for the signed comparison and its absolute envelope. -/
theorem routeB_planePositiveProbe_tsum_eq_rooted
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (hr : 0 < r)
    (V : NativePositionWords labels) (a : ℂ)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (test : ℂ → M) (hZero : test 0 = 0) :
    let E := nativePositionRootedTupleEquiv (I := I) 1 r
    let probe (p : NativePositionShellTuple I 1 r)
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) :=
      let dirs := fun k => labels.directions _ (p k)
      routeBPlaneOutgoingProbe D g w (j+1) a K.colors (K.directions dirs)
        (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          (nativePositionTupleSource (m := 1) (r := r)) (fun k => V _ (p k))
          (fun k => if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹) 1)
    (∑' p, ∑' K, test (probe p K)) =
      ∑' p, ∑ K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (E p k))
          (fun k => labels.colors _ (E p k)) // 0 < K.pairs}, test (probe (E p) K.val) := by
  classical
  intro E probe
  rw [← E.tsum_eq (fun p => ∑' K, test (probe p K))]
  refine tsum_congr fun p => ?_
  let S := NativePositionRetainedSubset (fun k => labels.degree _ (E p k))
    (fun k => labels.colors _ (E p k))
  letI nativeFintype : Fintype S := nativePositionRetainedSubsetFintype
  let f (K : S) := test (probe (E p) K)
  change (∑' K : S, f K) = ∑ K : {K : S // 0 < K.pairs}, f K.val
  rw [tsum_fintype, ← Fintype.sum_subtype_add_sum_subtype (fun K : S => 0 < K.pairs) f]
  suffices h : (∑ K : {K : S // ¬0 < K.pairs}, f K.val) = 0 by
    rw [h, add_zero]
  apply Finset.sum_eq_zero
  intro K _
  have hPairs : K.val.pairs < r := (Nat.eq_zero_of_not_pos K.property).trans_lt hr
  let dirs := fun k => labels.directions _ (E p k)
  let scale (k : Fin (r+1)) : ℂ :=
    if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹
  have hCoeff := K.val.coefficient_eq_zero_of_pairs_lt hPairs
    (nativePositionShellGeometryP D g j) 0 dirs (nativePositionTupleSource (m := 1) (r := r))
    (fun k => V _ (E p k)) scale 1
  change test (routeBPlaneOutgoingProbe D g w (j+1) a K.val.colors (K.val.directions dirs)
    (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
      (nativePositionTupleSource (m := 1) (r := r)) (fun k => V _ (E p k)) scale 1)) = 0
  rw [hCoeff]
  have hProbe {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) :
      routeBPlaneOutgoingProbe D g w (j+1) a β dirs 0 = 0 := by
    by_cases hf : f = 2
    · subst f
      simp only [routeBPlaneOutgoingProbe, dite_true, VectorMeasure.integral_zero_vectorMeasure,
        mul_zero, ite_self]
    · simp only [routeBPlaneOutgoingProbe, dif_neg hf]

  rw [hProbe, hZero]

/-- At shell zero the actual native positive orders converge to the
signed Wick probe on the explicit UV words used in the sampled comparison.
The ungrouped sum has finite absolute mass. -/
theorem routeB_selectedNativePositiveProbe_zero_tendsto_on_matchedSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      ‖g‖ < δ → ∀ (w wOut : ℤˣ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let ordinary := nativePositionOrdinaryTrackSeedLabels.2
      let marked := markedUVPositionLabels D w
      let labels := nativeColumnLabels ordinary marked
      let V := nativeColumnWords ordinary marked (selectedOrdinaryUVSeedWords P i g 0)
        (markedUVPositionSeed D g w 1)
      let scale (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g 0)⁻¹
      let row (L : ℝ) (n : ℕ) :=
        let B := nativePositionTorusTrackTarget D g w 0 0 L 0
        let J := nativePositionTorusTrackTarget D g w 0 0 L 1
        nativeOutgoingProbe D g wOut L 1
          (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L 0))
            (substitute B) (substitute (rescaleEven (nativeDivisor D g 0)⁻¹ J))))
      let E (n : ℕ) := nativePositionRootedTupleEquiv
        (I := fun m => nativeColumnSectorIndex NativeCenteredZeroIndex (MarkedUVPositionIndex 1) m) 1 (n+1)
      let plane (n : ℕ) (root : MarkedUVPositionIndex 1 × (Fin (n+1) → NativeCenteredZeroIndex))
          (K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (E n root k))
            (fun k => labels.colors _ (E n root k)) // 0 < K.pairs}) :=
        let p := E n root
        let dirs := fun k => labels.directions _ (p k)
        routeBPlaneOutgoingProbe D g wOut 1 a K.val.colors (K.val.directions dirs)
          (K.val.coefficient (nativePositionShellGeometryP D g 0) 0 dirs
            (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => V _ (p k))
            (fun k => scale (nativePositionTupleSector 1 k)) 1)
      ‖nativeStepRatio D g 0‖ ≤ 1/201 →
      (∑' n, ∑' p, ∑ K, ‖plane n p K‖ₑ) < ⊤ ∧
      Tendsto (fun L => ∑' n, row L n) atTop (𝓝 (∑' n, ∑' p, ∑ K, plane n p K)) := by
  classical
  obtain ⟨θ, Γ, cap, hθ, hCap, hProbe⟩ := routeB_nativePositiveProbe_tendsto_of_suppliedWords P
  let ρ := max 1 (20 * Real.sqrt Γ)
  have hρ : 1 ≤ ρ := le_max_left _ _
  obtain ⟨κ, d, B, hκ, hκCap, hd, hB, hInputs⟩ :=
    routeB_nativeProbeInputs_zero_of_selectedUVWords P ρ cap hρ hCap
  refine ⟨min d (1/(8*θ*B)), lt_min hd (by positivity), ?_⟩
  intro i g hg w wOut D c a ordinary marked labels V scale row E plane hz
  obtain ⟨U, hOrd, hMark, hCmp, hRead⟩ :=
    hInputs i w g (hg.trans_le (min_le_left ..))
  have hg' := hg.trans_le (min_le_right d (1/(8*θ*B)))
  have hMul := (lt_div_iff₀ (by positivity : 0 < 8*θ*B)).mp hg'
  have hSmall : θ * (B * ‖g‖) ≤ 1/8 := by nlinarith only [hMul]
  have hDirs (m : Fin 2) : ∀ l k, (labels.directions m l k).length ≤ 2 := by
    fin_cases m <;> exact fun _ _ => Nat.zero_le _
  obtain ⟨hAbs, _, hLimit⟩ := hProbe i w g wOut 0 labels U V B κ ρ hκ hκCap
    (zero_lt_one.trans_le hρ) (le_max_right ..) hSmall hz hDirs
    (by simpa only [pow_zero, inv_one] using hOrd)
    (by simpa only [pow_zero, inv_one] using hMark)
    (by simpa only [pow_zero, inv_one] using hCmp) hRead
  have hMass (n : ℕ) :=
    routeB_planePositiveProbe_tsum_eq_rooted labels D g wOut 0 (n+1) (Nat.succ_pos n)
      V a (fun z => ‖z‖ₑ) enorm_zero
  have hSigned (n : ℕ) :=
    routeB_planePositiveProbe_tsum_eq_rooted labels D g wOut 0 (n+1) (Nat.succ_pos n)
      V a id rfl
  exact ⟨(tsum_congr hMass) ▸ hAbs, (tsum_congr hSigned) ▸ hLimit⟩

end TiltedIsing.Impl.Reference.Packet7R1
