-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingKineticEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCommonKineticRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.Reference.FreeRun

/-! # The same kinetic envelope on the selected torus and on the plane -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The stopped kinetic envelope also bounds the plane read. Use a constant
table in the auxiliary-period limit to keep the same price for both
carriers. -/
theorem finiteWindowGroupedKineticEnvelope_plane_and_torus_of_preStop_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ a A : ℝ)
      (M : PlaneInputIndex → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let x := ∑' q, envelopeActivity A 1 j M q
      let K := (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
        ENNReal.ofReal ((a^2)⁻¹)
      0 < κ → κ ≤ κ₀ → 0 < a → 0 < A → a ≤ A/2 → Γ ≤ (A/2)^2 →
      a + 4*Real.sqrt Γ ≤ A → (∀ q, M q < ⊤) →
      ENNReal.ofReal (2*(B/Γ)) * (2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      K * ((1+C)*x) ≤ ENNReal.ofReal (1/201) →
      ∃ E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞,
        (∑' p, E p) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201) ∧
        (∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℂ) (U : SelectedPlaneWords),
          let w : Window := ⟨D,L,hL,N⟩
          let T := packet7InitialRadius D/2*L
          letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
            (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
          j < jointStop w → ‖z‖ ≤ 1/2 →
          (∀ q : PlaneInputIndex, Even q.1 → 0 < q.1 → q.2.1 = 0 →
            torusReceivingWordMass T κ j U q ≤ M q) →
          ∀ p, ‖finiteWindowGroupedKineticTerm w z j U p‖ₑ ≤ E p) ∧
        ∀ (z : ℂ) (U : SelectedPlaneWords), ‖z‖ < 1/4 →
          (∀ q : SelectedScalarInputWord,
            (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U q.1.val 0 q.2 Fin.elim0).variation) ≤
              M ⟨q.1.val,0,q.2,Fin.elim0⟩) →
          ∀ p, ‖finiteWindowGroupedKineticPlaneRead D z j U p‖ₑ ≤ E p := by
  obtain ⟨B,Γ,κ₁,C,hB,hΓ,hκ₁,hC,H⟩ := finiteWindowGroupedKineticEnvelope_of_preStop_wordPrice P
  obtain ⟨κ₂,hκ₂,HLim⟩ := finiteWindowGroupedOrdinaryKinetic_tendsto_of_movingInput_and_ratio P
  refine ⟨B,Γ,min κ₁ κ₂,C,hB,hΓ,lt_min hκ₁ hκ₂,hC,?_⟩
  intro i j κ a A M D R x K hκ hCap ha hA hDegree hGram hConn hM hSmall hActivity
  obtain ⟨E,hE,hPrice⟩ := H i j κ a A M hκ (hCap.trans (min_le_left ..))
    ha hA hDegree hGram hConn hM hSmall hActivity
  refine ⟨E,hE,hPrice,?_⟩
  intro z U hz hU p
  let Side := {L : ℝ // 0 < L}
  let l : Filter Side := comap Subtype.val atTop
  let T (L : Side) := packet7InitialRadius D/2*L.val
  let hT (L : Side) : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
    (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
  have hTorus (L : Side) (q : PlaneInputIndex) (he : Even q.1) (hp : 0 < q.1) (hm : q.2.1 = 0) :
      letI := hT L
      torusReceivingWordMass (T L) κ j U q ≤ M q := by
    rcases q with ⟨f,m,β,c⟩
    change m = 0 at hm
    subst m
    letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hp⟩⟩
    have hc : c = Fin.elim0 := Subsingleton.elim _ _
    subst c
    exact (lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar
      (R*T L) κ hκ.le (R • y)).trans (hU ⟨⟨f,he,hp⟩,β⟩)
  have hPlane (k : Fin (p.1+1)) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U (p.2.1 k).1.val 0
        (p.2.1 k).2 Fin.elim0).variation) < ⊤ := (hU _).trans_lt (hM _)
  have hFin (k : Fin (p.1+1)) :
      IsFiniteMeasure (U (p.2.1 k).1.val 0 (p.2.1 k).2 Fin.elim0).variation := by
    letI : Nonempty (Slots (p.2.1 k).1.val 0) := ⟨.inl ⟨0,(p.2.1 k).1.property.2⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)).trans_lt (hPlane k)
  let cap := ∑ k : Fin (p.1+1), M ⟨(p.2.1 k).1.val,0,(p.2.1 k).2,Fin.elim0⟩
  have hCapFin : cap < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => hM _
  have hWord (L : Side) (k : Fin (p.1+1)) :
      letI := hT L
      torusReceivingWordMass (T L) κ j U ⟨(p.2.1 k).1.val,0,(p.2.1 k).2,Fin.elim0⟩ ≤ cap :=
    (hTorus L _ (p.2.1 k).1.property.1 (p.2.1 k).1.property.2 rfl).trans
      (Finset.single_le_sum (f := fun k => M ⟨(p.2.1 k).1.val,0,(p.2.1 k).2,Fin.elim0⟩)
        (fun _ _ => zero_le) (Finset.mem_univ k))
  have hg : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h, norm_zero]
    norm_num
  have hLim := HLim i 0 j (fun _ => z) z hz tendsto_const_nhds κ hκ
    (hCap.trans (min_le_right ..)) p.2 (fun _ => U) U cap hCapFin.ne hg
    (fun _ => hFin) hPlane (Eventually.of_forall fun L k => ⟨hWord L k,hWord L k⟩)
    (fun k => by simpa only [sub_self,VectorMeasure.variation_zero,lintegral_zero_measure] using
      (tendsto_const_nhds : Tendsto (fun _ : Side => (0 : ℝ≥0∞)) l (𝓝 0)))
  have hLim' : Tendsto (fun L : Side =>
      finiteWindowGroupedKineticTerm ⟨D,L.val,L.property,0⟩ z j U p) l
      (𝓝 (finiteWindowGroupedKineticPlaneRead D z j U p)) :=
    hLim.congr fun L => (finiteWindowGroupedKineticTerm_eq_paired ⟨D,L.val,L.property,0⟩ z j U p).symm
  haveI : l.NeBot := comap_val_atTop_neBot
  apply le_of_tendsto hLim'.enorm
  filter_upwards [(packet8_fixedShell_eventually_lt_jointStop D j).comap Subtype.val] with L hL
  exact hPrice L.val L.property 0 z U (hL L.property 0) (hz.le.trans (by norm_num)) (hTorus L) p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
