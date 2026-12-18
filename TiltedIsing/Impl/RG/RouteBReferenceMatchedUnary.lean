-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedDiagonal
public import TiltedIsing.Impl.RG.RouteBReferenceNativeUnaryAssembly
import TiltedIsing.Impl.RG.RouteBReferenceRetainedProbeSymbol
import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import TiltedIsing.Impl.Reference.NativeUVWordReconstruction
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeMassLimit
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.RG.RouteBReferenceNativeUnaryBudget
import TiltedIsing.Impl.Reference.RouteBRetainedProbeLimit
import TiltedIsing.Impl.Reference.PositionPlaneComparison
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The native marked unary limit on the matched UV seed -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Metric PowerSeries TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped Topology

private noncomputable def routeBUVMarkedInputAt (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ)
    (U : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (l : MarkedUVPositionIndex 1) :
    VectorMeasure ((Fin ((markedUVPositionLabels D w).degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ :=
  match l with
  | .inl u => markedUVPositionSeed D g w 1 (.inl u)
  | .inr t => U t

private theorem routeBUVMarkedInputAt_hasSum (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ)
    (c T : ℝ) [Fact (0 < T)] (amp : ℂ)
    (U : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (v : ℂ)
    (h : HasSum (Sum.elim
      (fun _ : Unit => read (nativeSuccessorPairedJetWord c L T amp
        (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
          (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹)))
      (fun k => read (nativeSuccessorPairedJetWord c L T amp k.2.2 (fun _ => []) (U k)))) v) :
    HasSum (fun t : MarkedUVPositionIndex 1 => read (nativeSuccessorPairedJetWord c L T amp
      ((markedUVPositionLabels D w).colors 1 t) (fun _ => []) (routeBUVMarkedInputAt D g w U t))) v := by
  refine h.congr_fun ?_
  intro t
  cases t with
  | inl t =>
    cases t
    simp only [Sum.elim_inl, routeBUVMarkedInputAt, markedUVPositionSeed_contact]
    rfl
  | inr t => rfl

/-- The native proper unary limit at the first receiving shell uses the
same raw marked seed labels as the compact lattice marginal. -/
theorem routeB_selectedNativeUVSelf_tendsto_on_matchedSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) δ → ∀ u w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := (nativeDivisor D g 0)⁻¹
      let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let labels := markedUVPositionLabels D u
      let S := gmt20NativeSourcePotential (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g u u 0
      ‖nativeStepRatio D g 0‖ ≤ 1/201 →
      Tendsto (fun L => nativeOutgoingProbe D g w L 1 (nativeSelfContraction D g L 0 (S L))) atTop
        (𝓝 (∑' t : MarkedUVPositionIndex 1, ∑' K : NativePositionProperUnarySubset (labels.colors 1 t),
          let dirs : Fin 1 → Fin (labels.degree 1 t) → List (Fin 2) := fun _ _ => []
          routeBPlaneOutgoingProbe D g w 1 amp K.val.colors (K.val.directions dirs)
            (K.val.coefficient (nativePositionShellGeometryP D g 0) 0 dirs (fun k => ⟨0,k⟩)
              (fun _ => markedUVPositionSeed D g u 1 t) (fun _ => d) 1))) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hUnary⟩ := routeB_nativeSelf_tendsto_plane_of_maskedInput P
  let A := 8 * Real.sqrt Γ
  have hA : 0 < A := by positivity
  let ρ := 2 * A
  have hρ : 1 ≤ ρ := by
    have h := Real.sqrt_le_sqrt hΓ
    rw [Real.sqrt_one] at h
    dsimp [ρ, A]
    linarith
  obtain ⟨κT, κP, δ, hκT, hκP, hδ, hSeed⟩ := routeB_selectedNativeMarkedUVSeed_of_properWords P ρ hρ
  refine ⟨δ, hδ, ?_⟩
  intro i g hg u w D c d amp labels S hz
  obtain ⟨Uplus, hP, hDiff, hRead⟩ := hSeed i g hg u
  let κ := min κP κ₀
  let T (L : ℝ) := c/2*L
  let V := markedUVPositionSeed D g u
  let U (L : ℝ) : NativePositionWords labels :=
    Fin.cases (motive := fun m => ∀ l : MarkedUVPositionIndex m,
      VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      (V 0) (fun m => by obtain rfl := Fin.eq_zero m; exact routeBUVMarkedInputAt D g u (Uplus L))
  have hκ : 0 < κ := lt_min hκP hκ₀
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  let slots (l : MarkedUVPositionIndex 1) :
      Nonempty (Fin (labels.degree 1 l) ⊕ Fin 1) := ⟨.inr 0⟩
  have hP' : nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) (V 1) < ⊤ :=
    (nativeJetPlaneFamilyMass_mono_spatial _ slots (min_le_left ..) ρ 1 1 _ _).trans_lt hP
  let _ : ∀ l, IsFiniteMeasure (V 1 l).variation :=
    isFiniteMeasure_variation_of_planeFamilyMass_lt_top (labels.degree 1) (labels.positive 1) κ ρ 1 1
      hκ.le hρpos one_pos (labels.directions 1) (V 1) hP'
  have hd : ‖d‖ ≤ 4 := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz).trans (by norm_num)
  have hSize : nativeJetPlaneFamilyMass (labels.degree 1) κ A 1 1 (labels.directions 1)
      (fun l => d^(labels.degree 1 l/2) • V 1 l) < ⊤ := by
    refine (plane_degreeReserve labels 1 κ ρ 1 A hA.le d ?_ V).trans_lt hP'
    have h := Real.sqrt_le_sqrt hd
    rw [show Real.sqrt 4 = 2 by norm_num] at h
    exact (mul_le_mul_of_nonneg_left h hA.le).trans_eq (mul_comm _ _)
  have hWind (l : MarkedUVPositionIndex 1) :
      (∫⁻ y, referencePlanar_steinerWeight κ ((1 : ℝ) • y) ∂(V 1 l).variation) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right ((ENNReal.le_tsum l).trans_lt hP').ne
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hFull : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L)
      κP ρ 1 1 (labels.directions 1) (U L 1 - V 1)) atTop (𝓝 0) := by
    apply hDiff.congr
    intro L
    unfold nativeJetFamilyMassAt
    split
    · rw [nativeJetFamilyMass, nativeJetFamilyMass, Summable.tsum_sum ENNReal.summable ENNReal.summable]
      have hBare (l : Unit) : (U L 1 - V 1) (.inl l) = 0 := sub_self _
      simp only [hBare, nativeJetMass, VectorMeasure.variation_zero,
        lintegral_zero_measure, mul_zero, tsum_zero, zero_add, Pi.sub_apply]
      rfl
    · rfl
  have hFull' : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L)
      κ ρ 1 1 (labels.directions 1) (U L 1 - V 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFull (fun _ => bot_le)
      (fun L => nativeJetFamilyMassAt_mono_spatial (labels.degree 1) slots (T L)
        (min_le_left ..) ρ 1 1 (labels.directions 1) _)
  have hScaled := routeB_nativeProbe_scaled_difference_tendsto (labels.degree 1) (labels.directions 1)
    T κ ρ 1 4 hρpos.le zero_le_one (by norm_num) d hd (fun L => U L 1) (fun _ => V 1) hFull'
  have hPrice : ρ / Real.sqrt 4 = A := by norm_num [ρ]
  rw [hPrice] at hScaled
  have hMasks : ∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let Q := nativeReceivingLowModeProjection c L 0
      (∀ t, IsFiniteMeasure (U L 1 t).variation) ∧
      ∀ z, HasSum (fun t => (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) amp
        (labels.colors 1 t) (labels.directions 1 t) (U L 1 t)))) ((basis _).coord z (Q (S L))) := by
    refine hRead.mono ?_
    intro L hData hL
    let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let : Fact (0 < (1 : ℝ) * T L) := ⟨by simpa only [one_mul] using mul_pos (packet7InitialRadius_half_pos D) hL⟩
    obtain ⟨hM,hReadL⟩ := hData
    refine ⟨fun t => ?_, fun z => ?_⟩
    · cases t with
      | inl t => exact inferInstanceAs (IsFiniteMeasure (V 1 (.inl t)).variation)
      | inr t =>
        exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κT ρ 1 1
          hκT.le hρpos one_pos (two_pos.trans_le t.1.property.1) (fun _ => [])
          (Uplus L t) ((ENNReal.le_tsum t).trans_lt hM)
    · let read := (basis (irDim c L)).coord z ∘ₗ (nativeReceivingLowModeProjection c L 0).toLinearMap
      have hSum := routeBUVMarkedInputAt_hasSum D g u L c (T L) amp (Uplus L) read
        (read (S L)) (hReadL read)
      have hInput : U L 1 = routeBUVMarkedInputAt D g u (Uplus L) := rfl
      rw [hInput]
      simpa only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using hSum
  have hΓA : Γ ≤ (A/4)^2 := by
    dsimp only [A]
    rw [show 8 * Real.sqrt Γ / 4 = 2 * Real.sqrt Γ by ring, mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have hTest := hUnary i g w 0 (hz.trans (by norm_num)) κ hκ (min_le_right ..) labels
    (fun _ _ => Nat.zero_le _) U V (A/2) A (half_pos hA) hA (by linarith) hΓA
  simp only [pow_zero, inv_one] at hTest
  exact hTest hWind hSize hScaled S hMasks

/-- The absolute plane proper-unary probe sum inherits the finite-period
bound on the same incoming word, before summing any colour tests. -/
theorem routeB_planeProperUnaryProbe_enorm_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] (d : ℂ) (a A : ℝ),
        0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation) < ⊤ →
      ∀ (w : ℤˣ) (amp : ℂ),
      let price := 2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
        (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2
      (∑' K : NativePositionProperUnarySubset β, ‖routeBPlaneOutgoingProbe D g w (j+1) amp
        K.val.colors (K.val.directions (fun _ => dirs))
        (K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => d) 1)‖ₑ) ≤
      ENNReal.ofReal price * ENNReal.ofReal (16*Γ/A^2) *
        nativeJetPlaneFamilyMass (m := 1) (fun _ : Unit => f) κ A R R
          (fun _ => dirs) (fun _ => d^(f/2) • U) := by
  classical
  obtain ⟨Γ, κT, hΓ, hκT, hTorus⟩ := routeB_torusUnaryProbe_enorm_le_of_inputMass P
  obtain ⟨κP, hκP, hPlane⟩ := routeB_retainedSubset_outgoingProbe_tendsto P
  refine ⟨Γ, min κT κP, hΓ, lt_min hκT hκP, ?_⟩
  intro i g j D R hz κ hκ hCap f hf β dirs hDirs U _ d a A ha hA hReserve hGram hMass w amp price
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
  let : l.NeBot := comap_val_atTop_neBot
  let T (L : Ioi (0 : ℝ)) := packet7InitialRadius D / 2 * L.val
  have hT (L : Ioi (0 : ℝ)) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hπ : ∀ᶠ L in l, Real.pi / T L ≤ R :=
    (tendsto_const_nhds.div_atTop
      ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hIndex)).eventually_le_const hR
  let row (L : Ioi (0 : ℝ)) (K : NativePositionProperUnarySubset β) :=
    haveI : Fact (0 < T L) := ⟨hT L⟩
    nativeOutgoingProbe D g w L.val (j+1)
      (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val (T L) amp
        K.val.colors (K.val.directions (fun _ => dirs))
        (K.val.coefficient (nativePositionShellGeometryT D g j L.val) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => d) 1))
  let plane (K : NativePositionProperUnarySubset β) :=
    routeBPlaneOutgoingProbe D g w (j+1) amp K.val.colors (K.val.directions (fun _ => dirs))
      (K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => dirs)
        (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => d) 1)
  have hLimit (K : NativePositionProperUnarySubset β) :
      Tendsto (fun L => row L K) l (𝓝 (plane K)) := by
    have hκP' : κ ≤ κP := hCap.trans (min_le_right κT κP)
    let : ∀ _ : Fin 1, IsFiniteMeasure U.variation := fun _ => inferInstance
    have h := hPlane i g j hz (r := 0) (f := fun _ => f) (src := fun _ => 1)
      (β := fun _ => β) K.val 0 (fun _ => dirs) (fun _ k => hDirs k)
      (fun k => ⟨0,k⟩) (fun _ => ⟨.inr 0⟩) (fun _ => hf) (fun _ => U)
      (fun _ => d) 1 κ hκ hκP' (fun _ => hMass) w amp
    simpa only [row, plane, T] using h
  have hBound : ∀ᶠ L in l, (∑' K, ‖row L K‖ₑ) ≤
      ENNReal.ofReal price * ENNReal.ofReal (16*Γ/A^2) *
        nativeJetPlaneFamilyMass (m := 1) (fun _ : Unit => f) κ A R R
          (fun _ => dirs) (fun _ => d^(f/2) • U) := by
    filter_upwards [hIndex.eventually (eventually_zeroMode_mem D), hπ] with L hm hπL
    let : Fact (0 < T L) := ⟨hT L⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
    refine (hTorus i g j hz L.property κ hκ (hCap.trans (min_le_left ..)) hm hπL
      hf β dirs hDirs U d a A ha hA hReserve hGram w amp).trans ?_
    apply mul_le_mul' le_rfl
    calc
      nativeJetMass (T L) κ A R R dirs (d^(f/2) • U) =
        nativeJetFamilyMassAt (m := 1) (fun _ : Unit => f) (T L) κ A R R
          (fun _ => dirs) (fun _ => d^(f/2) • U) := by
        simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR (hT L)), nativeJetFamilyMass]
        rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      _ ≤ _ := nativeJetFamilyMassAt_le_plane _ (fun _ => ⟨.inr 0⟩) _ _ _ _ _ hκ _ _
  change (∑' K, ‖plane K‖ₑ) ≤ _
  refine le_of_tendsto ?_ hBound
  let : Fintype (NativePositionProperUnarySubset β) := Fintype.ofFinite _
  simp only [tsum_fintype]
  apply tendsto_finsetSum
  intro K _
  exact continuous_enorm.continuousAt.tendsto.comp (hLimit K)

end TiltedIsing.Impl.Reference.Packet7R1
