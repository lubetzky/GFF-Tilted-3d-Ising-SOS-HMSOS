-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionMarkedContactLimit
public import TiltedIsing.Impl.Reference.NativeColumnConnectedRead
import TiltedIsing.Impl.Reference.PositionContactSeriesLimit
import TiltedIsing.Impl.Reference.PositionShellMassLimit
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

/-! # Signed positive-order marked contact series on fixed plane inputs -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For fixed plane words the positive-order marked Wick contacts converge
as a signed sum. The marked root and the ordinary children use their
respective field-scaled plane masses for domination. -/
theorem selectedPositionMarkedConnectedContacts_tendsto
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
      ∀ lab : NativePositionLocalLabel 1,
      let rows (L : {L : ℝ // 0 < L}) (n : ℕ) :=
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        ∑' p : NativePositionShellTuple I 1 (n+1), ∑' K,
          nativePositionConnectedContactRowT labels D g j L.val lab U p K
      (∀ L, Summable (rows L)) ∧
      Tendsto (fun L => ∑' n, rows L n)
        (comap Subtype.val atTop)
        (𝓝 (∑' n : ℕ, ∑' p : NativePositionShellTuple I 1 (n+1),
          ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
              (fun k => labels.colors _ (p k)) // 0 < K.pairs},
            let dirs := fun k => labels.directions _ (p k)
            nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
              nativePositionTrimGeometryP K.val.colors 1
              (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource
                (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1) lab)) := by
  classical
  obtain ⟨θ, Γ, κb, hθ, hΓ, hκb, hBudget⟩ :=
    selectedPositionTorusMarkedTupleContact_enorm_le_of_inputMass P
  obtain ⟨κl, hκl, hLimit⟩ := selectedPositionRetainedSubset_markedContact_tendsto P
  refine ⟨θ, Γ, min κb κl, hθ, hΓ, lt_min hκb hκl, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U _ a A ha hReserve d e hWin hFinite hSmall lab rows
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let M (r : ℕ) (p : NativePositionShellTuple I 1 r) :=
    (if r = 0 then 0 else C * ENNReal.ofReal θ^r) * ∏ k, e _ (p k)
  have hM : (∑' r, ∑' p, M r p) < ⊤ :=
    nativePositionWickEnvelope_tsum_lt_top 1 e (ENNReal.ofReal θ) 0 C
      ENNReal.ofReal_lt_top (by simp) ENNReal.ofReal_lt_top (hFinite 0) (hFinite 1) hSmall
  have hShifted : (∑' n : ℕ, ∑' p, M (n+1) p) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun r => ∑' p, M r p)).trans_lt hM
  let row (L : {L : ℝ // 0 < L}) (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
      (K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k)) // 0 < K.pairs}) :=
    haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) := ⟨mul_pos hR Fact.out⟩
    nativePositionConnectedContactRowT labels D g j L.val lab U p K
  have hBound (L : {L : ℝ // 0 < L}) (n : ℕ) (p : NativePositionShellTuple I 1 (n+1)) :
      (∑' K, ‖row L n p K‖ₑ) ≤ M (n+1) p := by
    let T := packet7InitialRadius D / 2 * L.val
    have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let f (k : Fin (n+1+1)) := labels.degree _ (p k)
    let src (k : Fin (n+1+1)) := (nativePositionTupleSector (1 : Fin 2) k).val
    let β (k : Fin (n+1+1)) := labels.colors _ (p k)
    let dirs (k : Fin (n+1+1)) := labels.directions _ (p k)
    let keep : Fin 1 ≃ Σ k, Fin (src k) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective (1 : Fin 2) (n+1))
    have h := hBudget i g j hz L.property κ hκ (hcap.trans (min_le_left _ _)) β
      (Nat.succ_pos n) 0 dirs (fun k l => hDirs _ _ l) (fun k => labels.even _ (p k))
      keep (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1 a A ha hReserve lab
    apply h.trans
    simp only [M, Nat.succ_ne_zero, ite_false, enorm_one, mul_one, C]
    apply mul_le_mul' le_rfl
    apply Finset.prod_le_prod
    intro k _
    unfold nativeJetMass
    apply mul_le_mul' le_rfl
    haveI : Nonempty (Fin (f k) ⊕ Fin (src k)) := ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩
    exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • y)
  constructor
  · intro L
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ((ENNReal.tsum_le_tsum fun n => ?_).trans_lt hShifted).ne
    change ‖∑' p, ∑' K, row L n p K‖ₑ ≤ ∑' p, M (n+1) p
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun p =>
      enorm_tsum_le_tsum_enorm.trans (hBound L n p))
  · refine nativePositionContactSeries_tendsto_of_tupleEnvelope row _ (fun n => M (n+1))
      hShifted (Eventually.of_forall hBound) (fun n p K => ?_)
    let dirs (k : Fin (n+1+1)) := labels.directions _ (p k)
    have hSlots (k : Fin (n+1+1)) :
        Nonempty (Fin (labels.degree _ (p k)) ⊕ Fin (nativePositionTupleSector (1 : Fin 2) k).val) :=
      ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩
    let keep : Fin 1 → Σ k : Fin (n+1+1), Fin (nativePositionTupleSector (1 : Fin 2) k).val :=
      nativePositionTupleSource (m := 1) (r := n+1)
    have h := hLimit i g j hz K.val 0 dirs (fun k l => hDirs _ _ l) keep hSlots
      (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1 1 lab κ hκ.le
      (hcap.trans (min_le_right κb κl)) (fun k => hWin _ (p k))
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simpa only [row, nativePositionConnectedContactRowT, ite_eq_right hne, d, keep, dirs] using h

end TiltedIsing.Impl.Reference.Packet7R1
