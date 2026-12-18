-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.RouteBRetainedProbeLimit
public import TiltedIsing.Impl.Reference.RouteBMarkedTupleProbeMass
import TiltedIsing.Impl.Reference.PositionShellMassLimit
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import all TiltedIsing.Impl.Reference.FreeRun

/-! # Dominated native probe orders on fixed periodized input words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The positive ordinary orders of the untrimmed marked probe on fixed
plane incoming words converge to the signed plane probe orders. The
majorant is summable over both the order and the incoming tuple and
holds once the lowest mode lies in the receiving mesh. -/
theorem routeB_periodizedMarkedProbeOrders_tendsto_with_absolute_envelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (_hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
        (U : NativePositionWords labels) [∀ m l, IsFiniteMeasure (U m l).variation]
        (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let e (m : Fin 2) (l : I m) :=
        ENNReal.ofReal (A^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
          R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(d m^(labels.degree m l/2) • U m l).variation
      (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
      (∀ m, (∑' l, e m l) < ⊤) → ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
      ∀ (w : ℤˣ) (amp : ℂ),
      let T (L : Ioi (0 : ℝ)) := packet7InitialRadius D / 2 * L.val
      let row (L : Ioi (0 : ℝ)) (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
          (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
            (fun k => labels.colors _ (p k))) :=
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let dirs := fun k => labels.directions _ (p k)
        nativeOutgoingProbe D g w L.val (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val (T L) amp
            K.colors (K.directions dirs)
            (K.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs
              (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => U _ (p k))
              (fun k => d (nativePositionTupleSector 1 k)) 1))
      let planeRow (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
          (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
            (fun k => labels.colors _ (p k))) :=
        let dirs := fun k => labels.directions _ (p k)
        routeBPlaneOutgoingProbe D g w (j+1) amp K.colors (K.directions dirs)
          (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
            (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => U _ (p k))
            (fun k => d (nativePositionTupleSector 1 k)) 1)
      ∃ M : ℕ → ℝ≥0∞, (∑' n, M n) < ⊤ ∧
        (∀ᶠ L in comap Subtype.val atTop, ∀ n,
          ‖∑' p, ∑' K, row L n p K‖ₑ ≤ M n) ∧
        (∀ n, (∑' p, ∑' K, ‖planeRow n p K‖ₑ) ≤ M n) ∧
        ∀ n, Tendsto (fun L => ∑' p, ∑' K, row L n p K)
          (comap Subtype.val atTop) (𝓝 (∑' p, ∑' K, planeRow n p K)) := by
  classical
  obtain ⟨θ, Γ, κb, hθ, hΓ, hκb, hBudget⟩ :=
    routeB_torusMarkedTupleProbe_enorm_le_of_inputMass P
  obtain ⟨κl, hκl, hLimit⟩ := routeB_retainedSubset_outgoingProbe_tendsto P
  refine ⟨θ, Γ, min κb κl, hθ, hΓ, lt_min hκb hκl, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U _ a A ha hReserve d e
    hWin hFinite hSmall w amp T row planeRow
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT (L : Ioi (0 : ℝ)) : 0 < T L :=
    mul_pos (packet7InitialRadius_half_pos D) L.property
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
  letI : l.NeBot := comap_val_atTop_neBot
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hMesh : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hIndex
  have hπ : ∀ᶠ L in l, Real.pi / T L ≤ R :=
    (tendsto_const_nhds.div_atTop hMesh).eventually_le_const hR
  let C := ENNReal.ofReal (2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
    (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2)
  let M (r : ℕ) (p : NativePositionShellTuple I 1 r) :=
    (if r = 0 then 0 else C * ENNReal.ofReal θ^r) * ∏ k, e _ (p k)
  have hM : (∑' r, ∑' p, M r p) < ⊤ :=
    nativePositionWickEnvelope_tsum_lt_top 1 e (ENNReal.ofReal θ) 0 C
      ENNReal.ofReal_lt_top (by simp) ENNReal.ofReal_lt_top (hFinite 0) (hFinite 1) hSmall
  have hShifted : (∑' n : ℕ, ∑' p, M (n+1) p) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun r => ∑' p, M r p)).trans_lt hM
  have hBound : ∀ᶠ L in l, ∀ (n : ℕ) (p : NativePositionShellTuple I 1 (n+1)),
      (∑' K, ‖row L n p K‖ₑ) ≤ M (n+1) p := by
    filter_upwards [hIndex.eventually (eventually_zeroMode_mem D), hπ] with L hm hp n p
    letI : Fact (0 < T L) := ⟨hT L⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
    let src (k : Fin (n+1+1)) := (nativePositionTupleSector (1 : Fin 2) k).val
    let keep : Fin 1 ≃ Σ k, Fin (src k) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective (1 : Fin 2) (n+1))
    have h := hBudget i g j hz L.property κ hκ.le (hcap.trans (min_le_left _ _)) hm hp
      (fun k => labels.colors _ (p k)) (Nat.succ_pos n) 0 (fun k => labels.directions _ (p k))
      (fun k v => hDirs _ _ v) (fun k => labels.even _ (p k))
      keep (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1
      a A ha hReserve w amp
    apply h.trans
    simp only [M, Nat.succ_ne_zero, ite_false, enorm_one, mul_one, C]
    apply mul_le_mul' le_rfl
    apply Finset.prod_le_prod
    intro k _
    unfold nativeJetMass
    apply mul_le_mul' le_rfl
    haveI : Nonempty (Fin (labels.degree _ (p k)) ⊕ Fin (src k)) :=
      ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩
    exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ.le (R • y)
  have hTerm (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
      (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k))) :
      Tendsto (fun L => row L n p K) l (𝓝 (planeRow n p K)) := by
    have hSlots (k : Fin (n+1+1)) :
        Nonempty (Fin (labels.degree _ (p k)) ⊕ Fin (nativePositionTupleSector (1 : Fin 2) k).val) :=
      ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩
    exact hLimit i g j hz K 0 (fun k => labels.directions _ (p k)) (fun k v => hDirs _ _ v)
      (nativePositionTupleSource (m := 1) (r := n+1)) hSlots (fun k => labels.even _ (p k)) (fun k => U _ (p k))
      (fun k => d (nativePositionTupleSector 1 k)) 1 κ hκ.le (hcap.trans (min_le_right _ _))
      (fun k => hWin _ (p k)) w amp
  refine ⟨fun n => ∑' p, M (n+1) p, hShifted, ?_, ?_, ?_⟩
  · filter_upwards [hBound] with L hL n
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun p =>
      enorm_tsum_le_tsum_enorm.trans (hL n p))
  · intro n
    apply ENNReal.tsum_le_tsum
    intro p
    have hNorm (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k))) :
        Tendsto (fun L => ‖row L n p K‖ₑ) l (𝓝 ‖planeRow n p K‖ₑ) :=
      continuous_enorm.continuousAt.tendsto.comp (hTerm n p K)
    have h := tendsto_finsetSum Finset.univ (fun K _ => hNorm K)
    rw [tsum_fintype]
    refine le_of_tendsto h (hBound.mono fun L hL => ?_)
    simpa only [tsum_fintype] using hL n p
  · intro n
    refine tendsto_tsum_of_enorm_le_envelope _ _ _
      (ENNReal.ne_top_of_tsum_ne_top hShifted.ne n)
      (hBound.mono fun L hL p => enorm_tsum_le_tsum_enorm.trans (hL n p)) ?_
    intro p
    simp only [tsum_fintype]
    exact tendsto_finsetSum _ (fun K _ => hTerm n p K)

/-- The positive ordinary orders of the untrimmed marked probe on fixed
plane incoming words converge to the signed plane probe orders. The
majorant is summable over both the order and the incoming tuple and
holds once the lowest mode lies in the receiving mesh. -/
theorem routeB_periodizedMarkedProbeOrders_tendsto_with_envelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (_hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
        (U : NativePositionWords labels) [∀ m l, IsFiniteMeasure (U m l).variation]
        (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let e (m : Fin 2) (l : I m) :=
        ENNReal.ofReal (A^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
          R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(d m^(labels.degree m l/2) • U m l).variation
      (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
      (∀ m, (∑' l, e m l) < ⊤) → ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
      ∀ (w : ℤˣ) (amp : ℂ),
      let T (L : Ioi (0 : ℝ)) := packet7InitialRadius D / 2 * L.val
      let row (L : Ioi (0 : ℝ)) (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
          (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
            (fun k => labels.colors _ (p k))) :=
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let dirs := fun k => labels.directions _ (p k)
        nativeOutgoingProbe D g w L.val (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val (T L) amp
            K.colors (K.directions dirs)
            (K.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs
              (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => U _ (p k))
              (fun k => d (nativePositionTupleSector 1 k)) 1))
      let planeRow (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
          (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
            (fun k => labels.colors _ (p k))) :=
        let dirs := fun k => labels.directions _ (p k)
        routeBPlaneOutgoingProbe D g w (j+1) amp K.colors (K.directions dirs)
          (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
            (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => U _ (p k))
            (fun k => d (nativePositionTupleSector 1 k)) 1)
      ∃ M : ℕ → ℝ≥0∞, (∑' n, M n) < ⊤ ∧
        (∀ᶠ L in comap Subtype.val atTop, ∀ n,
          ‖∑' p, ∑' K, row L n p K‖ₑ ≤ M n) ∧
        ∀ n, Tendsto (fun L => ∑' p, ∑' K, row L n p K)
          (comap Subtype.val atTop) (𝓝 (∑' p, ∑' K, planeRow n p K)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, h⟩ := routeB_periodizedMarkedProbeOrders_tendsto_with_absolute_envelope P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U hU a A ha hReserve d e hWin hFin hSmall w amp T row planeRow
  obtain ⟨M, hM, hBound, _, hLimit⟩ :=
    h i g j hz κ hκ hcap labels hDirs U a A ha hReserve hWin hFin hSmall w amp
  exact ⟨M, hM, hBound, hLimit⟩

end TiltedIsing.Impl.Reference.Packet7R1
