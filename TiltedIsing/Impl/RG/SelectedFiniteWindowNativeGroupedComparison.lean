-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import TiltedIsing.Impl.Reference.PositionPlaneComparison
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Grouping the native receiving comparison -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Grouping the native torus rows by ordered receiving words preserves
the masked read and the comparison with the grouped plane rows. Both sides
group the same labelled carrier with the same placement of derivatives. -/
theorem nativePositionOrdinaryGroupedComparison_of_labelledRows
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (hd : ∀ i k, (labels.directions 0 i k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
    (X : ∀ L : ℝ, Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let R := stagedScale j
    let T (L : ℝ) := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Q (L : ℝ) := nativeReceivingLowModeProjection c L j
    let p (i : I 0) : SectorWord 0 := ⟨(nativePositionGroupedWordIndex labels hd i).1.val,
      (nativePositionGroupedWordIndex labels hd i).2,Fin.elim0⟩
    let G (L : ℝ) := nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R (labels.directions 0)
    let P := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
    (∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      (∀ Z, read (Q L Z) = read Z) →
      HasSum (fun i => read (nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors 0 i) (labels.directions 0 i) (U L 0 i))) (read (Q L (X L)))) →
    Tendsto (fun L : ℝ => G L (U L 0 - V 0)) atTop (𝓝 0) → P (V 0) < ⊤ →
    ∃ (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
      (∀ q E, MeasurableSet E → HasSum (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun z : SectorWord 0 => VM z.1 0) i.property) (V 0 i.val)) E) (v q E)) ∧
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ P (V 0) ∧
      Tendsto (fun L => nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (T L) κ ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) (u L-v)) atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        let w : Window := ⟨D,L,hL,0⟩
        ∀ k, HasSum (fun q : SelectedScalarInputWord => (basis _).coord k (Q L
          (finiteWindowTransferWord w (Prod.fst ∘ q.2) (selectedPlaneDirections ∘ q.2)
            Fin.elim0 (u L ⟨q.1.val,q.2,Fin.elim0⟩)))) ((basis _).coord k (Q L (X L))) := by
  classical
  intro c R T a Q p G P hRead hCmp hPlane
  have hR : 0 < R := stagedScale_pos j
  let d := labels.directions 0
  have hOrders (i : I 0) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i) := by
    apply Finset.sum_congr rfl
    intro k _
    exact (List.perm_iff_count.mpr (receiverJet_counts (labels.colors 0 i k) (d i k) (hd i k))).length_eq
  obtain ⟨v,hV,hv⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κ ρ R hκ hρ hR p (labels.positive 0) d (V 0) hOrders hPlane
  let good (L : ℝ) (u : ∀ q : SectorWord 0, VM q.1 0) :=
    (∀ q E, MeasurableSet E → HasSum (fun i : p ⁻¹' {q} =>
      (cast (congrArg (fun z : SectorWord 0 => VM z.1 0) i.property) (U L 0 i.val)) E) (u q E)) ∧
    ∀ hL : 0 < L, let w : Window := ⟨D,L,hL,0⟩
      ∀ k, HasSum (fun q : SelectedScalarInputWord => (basis _).coord k (Q L
        (finiteWindowTransferWord w (Prod.fst ∘ q.2) (selectedPlaneDirections ∘ q.2)
          Fin.elim0 (u ⟨q.1.val,q.2,Fin.elim0⟩)))) ((basis _).coord k (Q L (X L)))
  let u (L : ℝ) := if h : ∃ u, good L u then h.choose else 0
  have hGood : ∀ᶠ L : ℝ in atTop, good L (u L) := by
    filter_upwards [hRead,hCmp.eventually_lt_const ENNReal.zero_lt_top,eventually_gt_atTop (0 : ℝ)]
      with L hReadL hDiffL hL
    let w : Window := ⟨D,L,hL,0⟩
    have hTL : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hL
    let : Fact (0 < T L) := ⟨hTL⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR hTL⟩
    have hDiff : nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R d (U L 0 - V 0) < ⊤ := by
      simpa only [G,nativeJetFamilyMassAt,dite_eq_left (mul_pos hR hTL)] using hDiffL
    let hslots (i : I 0) : Nonempty (Slots (labels.degree 0 i) 0) :=
      ⟨.inl ⟨0,labels.positive 0 i⟩⟩
    have hVmass : nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R d (V 0) < ⊤ := by
      have h := nativeJetFamilyMassAt_le_plane (labels.degree 0) hslots (T L) κ ρ R R hκ d (V 0)
      simpa only [nativeJetFamilyMassAt,dite_eq_left (mul_pos hR hTL)] using h.trans_lt hPlane
    have hUmass : nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R d (U L 0) < ⊤ := by
      let raw := nativeJetFamilyMass (m := 0) (labels.degree 0) (T L) κ ρ R R d
      have hTriangle : raw (U L 0) ≤ raw (U L 0 - V 0) + raw (V 0) := by
        simpa only [raw, nativeJetFamilyMass, Pi.sub_apply, Pi.zero_apply, sub_zero] using
          nativeJetFamilyMass_sub_le (m := 0) (labels.degree 0) (T L) κ ρ R R d
            (U L 0) (V 0) 0
      have hSum : raw (U L 0 - V 0) + raw (V 0) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨hDiff,hVmass⟩
      exact hTriangle.trans_lt hSum
    obtain ⟨u₀,_,hU,hUread⟩ := nativePositionOrdinaryGroupedRows_of_maskedReads
      labels hd w j κ ρ hκ hρ (U L) (X L) hUmass (hReadL hL)
    have he : ∃ u, good L u := by
      refine ⟨u₀,hU,?_⟩
      intro hPositive
      exact hUread
    simpa only [u,dite_eq_left he] using he.choose_spec
  refine ⟨u,v,hV,hv,?_,hGood.mono fun _ h => h.2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCmp
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hGood,eventually_gt_atTop (0 : ℝ)] with L hu hL
  have hRT : 0 < R*T L := mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hL)
  let : Fact (0 < R*T L) := ⟨hRT⟩
  simp only [G, nativeJetFamilyMassAt, dite_eq_left hRT]
  exact finiteWindowPreparedFibreMass_sub_le_of_gradedRows (m := 0) (T L) κ ρ R R hκ hρ hR
    p (labels.positive 0) d (U L 0) (V 0) hOrders (u L) v hu.1 hV

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
