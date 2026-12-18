-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeUnaryMoving
public import TiltedIsing.Impl.RG.RouteBReferenceNativeUnarySum
import TiltedIsing.Impl.RG.RouteBReferenceNativeSubsetFinite
import all TiltedIsing.Impl.Reference.ContinuumNativeBilinear

/-! # Signed plane identification of the native unary probe -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- If the masked marked inputs are reconstructed by the moving words,
the self-contraction of the actual source has the proper unary plane
limit on the same family of words used in the positive orders. -/
theorem routeB_nativeSelf_tendsto_plane_of_maskedInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let d := (nativeDivisor D g j)⁻¹
      let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (hDirs : ∀ t k, (labels.directions 1 t k).length ≤ 2)
        (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
        [∀ t, IsFiniteMeasure (V 1 t).variation]
        (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ t, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V 1 t).variation) < ⊤) →
      nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
        (fun t => d^(labels.degree 1 t/2) • V 1 t) < ⊤ →
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ A R R
        (labels.directions 1) (fun t => d^(labels.degree 1 t/2) • (U L 1 t - V 1 t))) atTop (𝓝 0) →
      ∀ (S : (L : ℝ) → Alg (irDim c L)),
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        let Q := nativeReceivingLowModeProjection c L j
        (∀ t, IsFiniteMeasure (U L 1 t).variation) ∧
        ∀ z, HasSum (fun t => (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) amp
          (labels.colors 1 t) (labels.directions 1 t) (U L 1 t)))) ((basis _).coord z (Q (S L)))) →
      Tendsto (fun L => nativeOutgoingProbe D g w L (j+1) (nativeSelfContraction D g L j (S L))) atTop
        (𝓝 (∑' t : I 1, ∑' K : NativePositionProperUnarySubset (labels.colors 1 t),
          let dirs : Fin 1 → Fin (labels.degree 1 t) → List (Fin 2) := fun _ => labels.directions 1 t
          routeBPlaneOutgoingProbe D g w (j+1) amp K.val.colors (K.val.directions dirs)
            (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
              (fun _ => V 1 t) (fun _ => d) 1))) := by
  classical
  obtain ⟨Γp, κp, hΓp, hκp, hPlane⟩ := routeB_periodizedUnaryProbe_tendsto_of_inputMass P
  obtain ⟨Γm, κm, hΓm, hκm, hMoving⟩ := routeB_periodizedUnaryProbe_difference_tendsto_of_inputMass P
  refine ⟨max Γp Γm, min κp κm, hΓp.trans (le_max_left ..), lt_min hκp hκm, ?_⟩
  intro i g w j D c T R d amp hz κ hκ hcap I labels hDirs U V _ a A ha hA hReserve hGram hWin hMass
    hCmp S hRead
  obtain ⟨hLimit, hFixed⟩ := hPlane i g j hz κ hκ (hcap.trans (min_le_left ..)) labels
    hDirs V a A ha hA hReserve ((le_max_left ..).trans hGram) hWin hMass w amp
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hDiff := hMoving i g j hz κ hκ (hcap.trans (min_le_right ..)) labels
    hDirs U V a A ha hA hReserve ((le_max_right ..).trans hGram) w amp
    (by filter_upwards [hRead, eventually_gt_atTop (0 : ℝ)] with L hL hPos t
        exact (hL hPos).1 t) hCmp
  let row (Y : NativePositionWords labels) (L : Ioi (0 : ℝ)) (t : I 1)
      (K : NativePositionProperUnarySubset (labels.colors 1 t)) :=
    haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let dirs : Fin 1 → Fin (labels.degree 1 t) → List (Fin 2) := fun _ => labels.directions 1 t
    nativeOutgoingProbe D g w L.val (j+1)
      (nativeSuccessorPairedJetWord c L.val (T L.val) amp K.val.colors (K.val.directions dirs)
        (K.val.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs (fun k => ⟨0,k⟩)
          (fun _ => Y 1 t) (fun _ => d) 1))
  let moving L t := ∑ K, row (U L.val) L t K
  let fixed L t := ∑ K, row V L t K
  let err L := ∑' t, ∑' K, ‖row (U L.val) L t K - row V L t K‖ₑ
  have hErr : Tendsto err l (𝓝 0) := hDiff
  have hMesh : ∀ᶠ L in l, planeNorm (adaptedMode L.val (0,0)) ≤ c / 2^j := by
    have hπ : Tendsto (fun L : Ioi (0 : ℝ) => Real.pi / L.val) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hIndex
    have hπ₂ : Tendsto (fun L : Ioi (0 : ℝ) => (Real.pi / L.val)^2) l (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hπ.pow 2
    have h := (hπ₂.add hπ₂).sqrt
    simp only [planeNorm, adaptedMode_zero_pair, add_zero, Real.sqrt_zero] at h ⊢
    have hc : 0 < c := by
      have hhalf : 0 < c/2 := packet7InitialRadius_half_pos D
      linarith
    exact h.eventually_le_const (div_pos hc (pow_pos zero_lt_two _))
  have hActual : ∀ᶠ L in l, HasSum (moving L)
      (nativeOutgoingProbe D g w L.val (j+1) (nativeSelfContraction D g L.val j (S L.val))) := by
    as_aux_lemma =>
      filter_upwards [hIndex.eventually hRead, hMesh] with L hL hm
      letI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      letI : Fact (0 < R*T L.val) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
      letI : ∀ t, IsFiniteMeasure (U L.val 1 t).variation := (hL L.property).1
      let word (t : I 1) := nativeSuccessorPairedJetWord c L.val (T L.val) amp
        (labels.colors 1 t) (labels.directions 1 t) (U L.val 1 t)
      have h := routeB_nativeUnaryProbe_hasSum_of_projectedCoordinates D g w L.val j
        L.property (Fact.out : 0 < T L.val) hm word (S L.val) (hL L.property).2
      refine h.congr_fun fun t => ?_
      let dirs : Fin 1 → Fin (labels.degree 1 t) → List (Fin 2) := fun _ => labels.directions 1 t
      let keep : Fin 1 → Σ _ : Fin 1, Fin 1 := fun k => ⟨0,k⟩
      exact routeB_nativeOutgoingProbe_unary_eq_self_of_finite P i g w j hz L.property
        (fun _ => labels.even 1 t) (fun _ => labels.positive 1 t)
        (fun _ => labels.colors 1 t) dirs (fun _ => hDirs t) keep (fun _ => U L.val 1 t)
        (fun K => routeB_nativeRetainedSubset_finite_at_positive_periods P i g j L.property K 0
          dirs (fun _ => hDirs t) (fun _ => labels.even 1 t) keep (fun _ => U L.val 1 t)
          (fun _ => 1) 1 hz)
  have hError : Tendsto (fun L => ∑' t, (moving L t - fixed L t)) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hErr
      (fun _ => bot_le) fun L => enorm_tsum_le_tsum_enorm.trans ?_
    apply ENNReal.tsum_le_tsum
    intro t
    simp only [moving, fixed, tsum_fintype, ← Finset.sum_sub_distrib]
    exact enorm_sum_le _ _
  have hT := hError.add hLimit
  have hRange : range (Subtype.val : Ioi (0 : ℝ) → ℝ) ∈ (atTop : Filter ℝ) := by
    rw [Subtype.range_val]
    exact (eventually_ge_atTop (1 : ℝ)).mono fun x hx => Set.mem_Ioi.mpr (zero_lt_one.trans_le hx)
  apply (tendsto_comap'_iff hRange).mp
  simpa only [zero_add] using hT.congr' (by
    filter_upwards [hActual, hFixed] with L hA' hF
    have hs : Summable (fixed L) := by simpa only [fixed, tsum_fintype] using hF
    rw [hA'.summable.tsum_sub hs]
    have hEq : (∑' t, ∑' K, row V L t K) = ∑' t, fixed L t := by
      simp only [fixed, tsum_fintype]
    change (∑' t, moving L t) - (∑' t, fixed L t) +
      (∑' t, ∑' K, row V L t K) = _
    rw [hEq, sub_add_cancel, hA'.tsum_eq, Function.comp_apply])

end TiltedIsing.Impl.Reference.Packet7R1
