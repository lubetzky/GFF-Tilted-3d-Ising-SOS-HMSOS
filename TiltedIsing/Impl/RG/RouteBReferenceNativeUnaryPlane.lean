-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeUnaryBudget
public import TiltedIsing.Impl.Reference.RouteBRetainedProbeLimit
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import all TiltedIsing.Impl.Reference.FreeRun

/-! # The proper unary plane probe at fixed incoming words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters

/-- The tested proper unary rows of fixed incoming plane words converge
to their signed plane sum on the selected chart. -/
theorem routeB_periodizedUnaryProbe_tendsto_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let d := (nativeDivisor D g j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (hDirs : ∀ l k, (labels.directions 1 l k).length ≤ 2)
        (U : NativePositionWords labels) [∀ l, IsFiniteMeasure (U 1 l).variation]
        (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 1 l).variation) < ⊤) →
      nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
        (fun l => d^(labels.degree 1 l/2) • U 1 l) < ⊤ →
      ∀ (w : ℤˣ) (amp : ℂ),
      let T (L : Ioi (0 : ℝ)) := packet7InitialRadius D / 2 * L.val
      let row (L : Ioi (0 : ℝ)) (l : I 1)
          (K : NativePositionProperUnarySubset (labels.colors 1 l)) :=
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let dirs : Fin 1 → Fin (labels.degree 1 l) → List (Fin 2) := fun _ => labels.directions 1 l
        nativeOutgoingProbe D g w L.val (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val (T L) amp
            K.val.colors (K.val.directions dirs)
            (K.val.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs (fun k => ⟨0,k⟩)
              (fun _ => U 1 l) (fun _ => d) 1))
      let plane (l : I 1) (K : NativePositionProperUnarySubset (labels.colors 1 l)) :=
        let dirs : Fin 1 → Fin (labels.degree 1 l) → List (Fin 2) := fun _ => labels.directions 1 l
        routeBPlaneOutgoingProbe D g w (j+1) amp K.val.colors (K.val.directions dirs)
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
            (fun _ => U 1 l) (fun _ => d) 1)
      Tendsto (fun L => ∑' l, ∑' K, row L l K) (comap Subtype.val atTop)
        (𝓝 (∑' l, ∑' K, plane l K)) ∧
      ∀ᶠ L in comap Subtype.val atTop, Summable (fun t => ∑' K, row L t K) := by
  classical
  obtain ⟨Γ, κb, hΓ, hκb, hBudget⟩ := routeB_torusUnaryProbe_enorm_le_of_inputMass P
  obtain ⟨κl, hκl, hLimit⟩ := routeB_retainedSubset_outgoingProbe_tendsto P
  refine ⟨Γ, min κb κl, hΓ, lt_min hκb hκl, ?_⟩
  intro i g j D R d hz κ hκ hcap I labels hDirs U _ a A ha hA hReserve hGram hWin hMass
    w amp T row plane
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hMesh : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hIndex
  have hπ : ∀ᶠ L in l, Real.pi / T L ≤ R :=
    (tendsto_const_nhds.div_atTop hMesh).eventually_le_const hR
  let C := ENNReal.ofReal (2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
    (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2) * ENNReal.ofReal (16*Γ/A^2)
  let scaled (t : I 1) := d^(labels.degree 1 t/2) • U 1 t
  let price (t : I 1) :=
    ENNReal.ofReal (A^(labels.degree 1 t) * (Real.sqrt R)^(labels.degree 1 t) *
      R^(ordinaryJetOrder (labels.directions 1 t) + 1) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(scaled t).variation
  have hEnv : (∑' t, C * price t) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      hMass).ne
  have hBound : ∀ᶠ L in l, ∀ t, ‖∑' K, row L t K‖ₑ ≤ C * price t := by
    filter_upwards [hIndex.eventually (eventually_zeroMode_mem D), hπ] with L hn hp t
    have hT : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
    letI : Fact (0 < T L) := ⟨hT⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos hR hT⟩
    have hle : nativeJetMass (T L) κ A R R (labels.directions 1 t) (scaled t) ≤ price t := by
      unfold nativeJetMass price
      apply mul_le_mul' le_rfl
      have : Nonempty (Fin (labels.degree 1 t) ⊕ Fin (1 : Fin 2).val) :=
        ⟨.inl ⟨0, labels.positive _ t⟩⟩
      exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ.le (R • y)
    have h := hBudget i g j hz L.property κ hκ.le (hcap.trans (min_le_left _ _))
      hn hp (labels.even 1 t) (labels.colors 1 t) (labels.directions 1 t) (hDirs t)
      (U 1 t) d a A ha hA hReserve hGram w amp
    exact enorm_tsum_le_tsum_enorm.trans (h.trans (mul_le_mul' le_rfl hle))
  refine ⟨tendsto_tsum_of_enorm_le_envelope _ _ (fun t => C * price t) hEnv hBound ?_, ?_⟩
  · intro t
    simp only [tsum_fintype]
    refine tendsto_finsetSum _ (fun K _ => ?_)
    let dirs : Fin 1 → Fin (labels.degree 1 t) → List (Fin 2) := fun _ => labels.directions 1 t
    let keep : Fin 1 → Σ _ : Fin 1, Fin 1 := fun k => ⟨0,k⟩
    have hSlots : ∀ _ : Fin 1, Nonempty (Fin (labels.degree 1 t) ⊕ Fin 1) :=
      fun _ => ⟨.inl ⟨0, labels.positive _ t⟩⟩
    exact hLimit i g j hz K.val 0 dirs (fun _ => hDirs t) keep hSlots (fun _ => labels.even 1 t)
      (fun _ => U 1 t) (fun _ => d) 1 κ hκ.le (hcap.trans (min_le_right _ _)) (fun _ => hWin t) w amp
  · filter_upwards [hBound] with L h
    exact Summable.of_enorm ((ENNReal.tsum_le_tsum h).trans_lt hEnv.lt_top).ne

end TiltedIsing.Impl.Reference.Packet7R1
