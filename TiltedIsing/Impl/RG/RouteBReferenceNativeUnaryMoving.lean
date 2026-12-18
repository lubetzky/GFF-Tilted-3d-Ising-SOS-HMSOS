-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeUnaryPlane
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeTelescope
import TiltedIsing.Impl.RG.RouteBReferenceNativeSubsetFinite
import all TiltedIsing.Impl.Reference.FreeRun

/-! # The signed unary probe for moving input words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters

/-- For a proper unary probe the moving-period error is controlled by the
weighted variation of the difference of the incoming marked words. -/
theorem routeB_periodizedUnaryProbe_difference_tendsto_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let d := (nativeDivisor D g j)⁻¹
      let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (hDirs : ∀ t k, (labels.directions 1 t k).length ≤ 2)
        (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
        [∀ t, IsFiniteMeasure (V 1 t).variation]
        (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      ∀ (w : ℤˣ) (amp : ℂ),
      let T (L : ℝ) := packet7InitialRadius D / 2 * L
      let scale (Y : ∀ t, VectorMeasure ((Fin (labels.degree 1 t) ⊕ Fin 1) → ℝ × ℝ) ℂ) :=
        fun t => d^(labels.degree 1 t/2) • Y t
      let row (Y : NativePositionWords labels) (L : Ioi (0 : ℝ)) (t : I 1)
          (K : NativePositionProperUnarySubset (labels.colors 1 t)) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let dirs : Fin 1 → Fin (labels.degree 1 t) → List (Fin 2) := fun _ => labels.directions 1 t
        nativeOutgoingProbe D g w L.val (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val (T L.val) amp
            K.val.colors (K.val.directions dirs)
            (K.val.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs (fun k => ⟨0,k⟩)
              (fun _ => Y 1 t) (fun _ => d) 1))
      (∀ᶠ L : ℝ in atTop, ∀ t, IsFiniteMeasure (U L 1 t).variation) →
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ A R R
        (labels.directions 1) (scale (U L 1 - V 1))) atTop (𝓝 0) →
      Tendsto (fun L => ∑' t, ∑' K, ‖row (U L.val) L t K - row V L t K‖ₑ) l (𝓝 0) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hBudget⟩ := routeB_torusUnaryProbe_enorm_le_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R d l hz κ hκ hcap I labels hDirs U V _ a A ha hA hReserve hGram w amp
    T scale row hU hCmp
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hMesh : Tendsto (fun L : Ioi (0 : ℝ) => T L.val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hIndex
  have hπ : ∀ᶠ L in l, Real.pi / T L.val ≤ R :=
    (tendsto_const_nhds.div_atTop hMesh).eventually_le_const hR
  let C := ENNReal.ofReal (2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
    (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2) * ENNReal.ofReal (16*Γ/A^2)
  have hC : C ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hUp := ENNReal.Tendsto.const_mul (hCmp.comp hIndex) (Or.inr hC)
  rw [mul_zero] at hUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hIndex.eventually hU, hIndex.eventually (eventually_zeroMode_mem D), hπ] with L hUL hn hp
  letI (t : I 1) : IsFiniteMeasure (U L.val 1 t).variation := hUL t
  letI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  letI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
  let Y := U L.val - V
  letI (t : I 1) : IsFiniteMeasure (Y 1 t).variation := by
    change IsFiniteMeasure ((U L.val 1 t - V 1 t).variation)
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  change (∑' t, ∑' K, ‖row (U L.val) L t K - row V L t K‖ₑ) ≤
    C * nativeJetFamilyMassAt (labels.degree 1) (T L.val) κ A R R
      (labels.directions 1) (scale (U L.val 1 - V 1))
  rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T L.val), nativeJetFamilyMass,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro t
  let dirs : Fin 1 → Fin (labels.degree 1 t) → List (Fin 2) := fun _ => labels.directions 1 t
  let keep : Fin 1 → Σ _ : Fin 1, Fin 1 := fun k => ⟨0,k⟩
  have hEq (K : NativePositionProperUnarySubset (labels.colors 1 t)) :
      row (U L.val) L t K - row V L t K = row Y L t K := by
    let test := routeB_nativeOutgoingProbe_subset_sub_eq_vertexSum_of_finite D g w j L.property
      K.val 0 dirs keep (fun _ => U L.val 1 t) (fun _ => V 1 t) (fun _ => d) 1 amp
    have hFin (Z : VectorMeasure ((Fin (labels.degree 1 t) ⊕ Fin 1) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure Z.variation] : IsFiniteMeasure
          (K.val.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs keep
            (fun _ => Z) (fun _ => d) 1).variation :=
      routeB_nativeRetainedSubset_finite_at_positive_periods P i g j L.property K.val 0 dirs
        (fun _ => hDirs t) (fun _ => labels.even 1 t) keep (fun _ => Z) (fun _ => d) 1 hz
    have hSplice (i : Fin 1) :
        (fun k : Fin 1 => if k = i then U L.val 1 t - V 1 t
          else if k < i then U L.val 1 t else V 1 t) = fun _ => Y 1 t := by
      funext k
      rw [Subsingleton.elim k i, if_pos rfl]
      rfl
    have h := test (hFin (U L.val 1 t)) (hFin (V 1 t)) (fun i => by
      simpa only [hSplice i] using hFin (Y 1 t))
    simp only [hSplice] at h
    refine h.trans ?_
    exact Fintype.sum_eq_single (0 : Fin 1) (fun k hk => (hk (Fin.eq_zero k)).elim)
  simp only [hEq]
  have h := hBudget i g j hz L.property κ hκ.le hcap hn hp
    (labels.even 1 t) (labels.colors 1 t) (labels.directions 1 t) (hDirs t)
    (Y 1 t) d a A ha hA hReserve hGram w amp
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
