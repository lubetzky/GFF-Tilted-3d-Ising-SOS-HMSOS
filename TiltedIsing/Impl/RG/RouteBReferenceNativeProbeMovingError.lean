-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeDifferenceSum
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import all TiltedIsing.Impl.Reference.FreeRun

/-! # Vanishing summed error of the moving native inputs -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- At a fixed receiving scale the total absolute probe error tends to
zero when the moving words converge at the field-divided input price.
Small ordinary activity is required at an explicit margin below the
connected series threshold. -/
theorem routeB_torusMarkedProbeOrders_difference_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := packet7InitialRadius D / 2 * L
      let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
        (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      ∀ (w : ℤˣ) (amp : ℂ),
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let scale (m : Fin 2)
          (Y : ∀ l, VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        fun t => d m^(labels.degree m t/2) • Y t
      let E (m : Fin 2) :=
        nativeJetPlaneFamilyMass (labels.degree m) κ A R R (labels.directions m) (scale m (V m))
      let read (Y : NativePositionWords labels) (L : Ioi (0 : ℝ))
          (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
          (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
            (fun k => labels.colors _ (p k))) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let dirs := fun k => labels.directions _ (p k)
        nativeOutgoingProbe D g w L.val (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val (T L.val) amp
            K.colors (K.directions dirs)
            (K.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs
              (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => Y _ (p k))
              (fun k => d (nativePositionTupleSector 1 k)) 1))
      (∀ m t, IsFiniteMeasure (V m t).variation) →
      (∀ᶠ L in l, ∀ m t, IsFiniteMeasure (U L.val m t).variation) →
      (∀ m, E m < ⊤) → ENNReal.ofReal θ * E 0 ≤ ENNReal.ofReal (1/8) →
      (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ A R R
        (labels.directions m) (scale m (U L m - V m))) atTop (𝓝 0)) →
      Tendsto (fun L => ∑' n, ∑' p, ∑' K, ‖read (U L.val) L n p K - read V L n p K‖ₑ) l (𝓝 0) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hBound⟩ := routeB_torusMarkedProbeOrders_difference_le_of_inputMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T l hz κ hκ hcap I labels hDirs U V a A ha hReserve w amp d scale E read
    hV hU hE hsmall hCmp
  letI : ∀ m t, IsFiniteMeasure (V m t).variation := hV
  have hA : 0 ≤ A := (add_nonneg ha.le (by positivity)).trans hReserve
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSlots (m : Fin 2) (t : I m) : Nonempty (Fin (labels.degree m t) ⊕ Fin m.val) :=
    ⟨.inl ⟨0, labels.positive m t⟩⟩
  let Δ (m : Fin 2) (L : ℝ) := nativeJetFamilyMassAt (labels.degree m) (T L) κ A R R
    (labels.directions m) (scale m (U L m - V m))
  let B := ENNReal.ofReal (2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
    (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2)
  let ε := ENNReal.ofReal (1 / (4 * θ))
  let cap (m : Fin 2) := E m + ε + E m
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hcapF (m : Fin 2) : cap m < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hE m, ENNReal.ofReal_lt_top⟩, hE m⟩
  have hεθ : ENNReal.ofReal θ * ε = ENNReal.ofReal (1/4) := by
    dsimp [ε]
    rw [← ENNReal.ofReal_mul hθ.le]
    congr 1
    field_simp
  have hCapSmall : ENNReal.ofReal θ * cap 0 ≤ 1/2 := by
    simp only [cap, mul_add, hεθ]
    calc
      _ ≤ ENNReal.ofReal (1/8) + ENNReal.ofReal (1/4) + ENNReal.ofReal (1/8) :=
        add_le_add (add_le_add hsmall le_rfl) hsmall
      _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        convert ENNReal.ofReal_div_of_pos (x := 1) (by norm_num : (0 : ℝ) < 2) using 1 <;> norm_num
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hMesh : Tendsto (fun L : Ioi (0 : ℝ) => T L.val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hIndex
  have hπ : ∀ᶠ L in l, Real.pi / T L.val ≤ R :=
    (tendsto_const_nhds.div_atTop hMesh).eventually_le_const hR
  have hApproach (m : Fin 2) : Tendsto (fun L : Ioi (0 : ℝ) => Δ m L.val) l (𝓝 0) :=
    (hCmp m).comp hIndex
  let C₁ := 32 * ENNReal.ofReal θ * cap 1
  let C₀ := 8 * ENNReal.ofReal θ * cap 0
  have hC₁ : C₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (hcapF 1).ne
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (hcapF 0).ne
  have hLimit : Tendsto (fun L : Ioi (0 : ℝ) => B * (C₁ * Δ 0 L.val + C₀ * Δ 1 L.val)) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ENNReal.Tendsto.const_mul
        ((ENNReal.Tendsto.const_mul (hApproach 0) (a := C₁) (Or.inr hC₁)).add
          (ENNReal.Tendsto.const_mul (hApproach 1) (a := C₀) (Or.inr hC₀)))
        (a := B) (Or.inr ENNReal.ofReal_ne_top)
  have hComp (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L)
      κ A R R (labels.directions m) (scale m (U L m) - scale m (V m))) atTop (𝓝 0) := by
    have heq (L : ℝ) : scale m (U L m) - scale m (V m) = scale m (U L m - V m) := by
      funext t
      simp only [scale, Pi.sub_apply, smul_sub]
    simpa only [heq] using hCmp m
  have hPrices (m : Fin 2) := nativeJetFamilyMassAt_price_eventually_le_of_comparison
    (labels.degree m) (labels.even m) (hSlots m) (labels.directions m)
    T κ A A R hκ.le hA le_rfl (fun L => scale m (U L m)) (scale m (V m)) (hComp m) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hU, hIndex.eventually (eventually_zeroMode_mem D), hπ,
    eventually_all.mpr (fun m => hIndex.eventually (hPrices m))] with L hUL hm hMeshL hMassL
  letI : ∀ m t, IsFiniteMeasure (U L.val m t).variation := hUL
  letI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  letI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
  let price (m : Fin 2) (Z : NativePositionWords labels) (t : I m) :=
    nativeJetMass (T L.val) κ A R R (labels.directions m t) (scale m (Z m) t)
  let M (m : Fin 2) := ∑' t, (price m (U L.val) t + price m V t)
  have hPV (m : Fin 2) : (∑' t, price m V t) ≤ E m := by
    have h := nativeJetFamilyMassAt_le_plane (labels.degree m) (hSlots m) (T L.val) κ A R R hκ.le
      (labels.directions m) (scale m (V m))
    simpa only [price, E, nativeJetFamilyMassAt, nativeJetFamilyMass,
      dite_eq_left (Fact.out : 0 < R*T L.val)] using h
  have hDiff (m : Fin 2) : (∑' t, price m (U L.val - V) t) = Δ m L.val := by
    simp only [Δ, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T L.val)]
    rfl
  have hM (m : Fin 2) : M m ≤ cap m := by
    unfold M cap
    rw [ENNReal.tsum_add]
    apply add_le_add _ (hPV m)
    simpa only [price, E, nativeJetFamilyMassAt, nativeJetFamilyMass,
      dite_eq_left (Fact.out : 0 < R*T L.val)] using hMassL m
  have h := hBound i g j hz L.property κ hκ.le hcap hm hMeshL labels hDirs (U L.val) V a A
    ha hReserve w amp ((mul_le_mul' le_rfl (hM 0)).trans hCapSmall)
  refine h.trans ?_
  change B * (32 * ENNReal.ofReal θ * M 1 * (∑' t, price 0 (U L.val - V) t) +
      8 * ENNReal.ofReal θ * M 0 * (∑' t, price 1 (U L.val - V) t)) ≤ _
  rw [hDiff, hDiff]
  exact mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' (mul_le_mul' le_rfl (hM 1)) le_rfl)
    (mul_le_mul' (mul_le_mul' le_rfl (hM 0)) le_rfl))

end TiltedIsing.Impl.Reference.Packet7R1
