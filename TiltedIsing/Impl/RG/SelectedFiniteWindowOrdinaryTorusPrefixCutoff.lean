-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryTorusCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRawPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRetainedPrice

/-! # Cutoff induction on the actual signed ordinary torus prefix -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The common physical ordinary word price propagates cutoff convergence
to every depth of a prescribed preterminal prefix. The ratios on the
cutoff-free table are the limits of the same adjacent window ratios. -/
theorem selectedFiniteWindow_ordinaryTorusPrefixCutoff_of_preparedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L)
        (κ ρ : ℝ) (H : ℕ), 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ∀ (M : ℕ → PlaneInputIndex → ℝ≥0∞) (cap : ℝ≥0∞),
        (∀ j p, M j p < ⊤) → cap < ⊤ →
        ENNReal.ofReal (2*(B/Γ))*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∀ j < H, (∑' p, envelopeActivity ρ 0 j (M j) p) < cap ∧
          (∑' p, envelopeActivity ρ 1 j (M j) p) < ⊤ ∧ 1 ≤ stagedScale j*L) →
      ∀ (u : ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
        (u₀ : ∀ q : SectorWord 0, VM q.1 0) (Z : ℕ → ℂ),
        let D := packet7C3SelectedChart P i
        let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
        (∀ j ≤ H, ‖Z j‖ < 1/17 ∧ Tendsto (fun N => zAt (w N) g j) atTop (𝓝 (Z j))) →
        (∀ j < H, ∀ᶠ N in atTop, StagedOrdinaryAuxiliaryStep (w N) g L hL j (u N j) (u N (j+1))) →
        (∀ j < H, ∀ᶠ N in atTop, ∀ p, WordMassAt (w N) κ j L hL (u N j) p ≤ M j p) →
        (∀ j < H, ∀ᶠ N in atTop, ∀ p : SelectedScalarInputWord,
          IsFiniteMeasure (u N j ⟨p.1.val,p.2,Fin.elim0⟩).variation) →
        (∀ p : SelectedScalarInputWord, Tendsto (fun N => VectorMeasure.etvDist
          (u N 0 ⟨p.1.val,p.2,Fin.elim0⟩) (u₀ ⟨p.1.val,p.2,Fin.elim0⟩)) atTop (𝓝 0)) →
        ∀ j ≤ H, ∃ V : ∀ q : SectorWord 0, VM q.1 0,
          ∀ p : SelectedScalarInputWord, Tendsto (fun N => VectorMeasure.etvDist
            (u N j ⟨p.1.val,p.2,Fin.elim0⟩) (V ⟨p.1.val,p.2,Fin.elim0⟩)) atTop (𝓝 0) := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,HRaw⟩ := selectedFiniteWindowGroupedRawPrice_of_fullDegreeEnvelope P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i g L hL κ ρ H hκ hκCap hρ hReserve M cap hM hCap hSmall hBudget u u₀ Z D w
    hZ hSteps hWord hFin hSeed j
  induction j with
  | zero => exact fun _ => ⟨u₀,hSeed⟩
  | succ j ih =>
    intro hj
    have hj' : j < H := hj
    obtain ⟨V,hV⟩ := ih hj'.le
    obtain ⟨hOrd,hSum,hSide⟩ := hBudget j hj'
    let R := stagedScale j
    let T := packet7InitialRadius D/2*L
    have hR := stagedScale_pos j
    have hT := mul_pos (packet7InitialRadius_half_pos D) hL
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let J := Σ r : ℕ, (Fin 0 → Fin (r+1)) × FiniteWindowGroupedCutIndex r
    let f (p : I) : J := ⟨p.1,Fin.elim0,p.2⟩
    have hf : Function.Injective f := fun _ _ h =>
      congrArg (fun p : J => (⟨p.1,p.2.2⟩ : I)) h
    obtain ⟨e,he,hePrice⟩ := HRaw i j κ ρ hκ hκCap hρ hReserve (M j) cap (hM j)
      hCap hSmall hOrd hSum (m := 0) (Nat.zero_le _) Fin.elim0
    have he' : (∑' p : I, e (f p)) < ⊤ := (ENNReal.tsum_comp_le_tsum_of_injective hf e).trans_lt he
    obtain ⟨hz₀,hz⟩ := hZ j hj'.le
    obtain ⟨ha₀,ha⟩ := hZ (j+1) hj
    have hNZ : 1+Z (j+1) ≠ 0 := by
      apply ne_zero_of_norm_sub_one_lt_one
      simpa only [add_sub_cancel_left] using ha₀.trans (by norm_num : (1 : ℝ)/17 < 1)
    have hPrice :
        ∀ᶠ N : ℕ in atTop, ρ * Real.sqrt (‖(1 + zAt (w N) g (j+1))⁻¹‖/2) ≤ 3*ρ/4 ∧
        ∀ p : I,
          nativeJetMass T κ (3*ρ/4) R R
            ((finiteWindowGroupedCut p.2.1 p.2.2).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2))
            (finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D (zAt (w N) g j) j L)
              (finiteWindowOrdinaryAsPlaneWords (u N j)) p.2) ≤ e (f p) := by
      filter_upwards [hWord j hj',(hz.norm.eventually (Iio_mem_nhds hz₀)),
        (ha.norm.eventually (Iio_mem_nhds ha₀))] with N hWordN hzN haN
      have h := hePrice L hL (zAt (w N) g j) (1+zAt (w N) g (j+1))
        (finiteWindowOrdinaryAsPlaneWords (u N j)) (hzN.le.trans (by norm_num)) hSide
        ((norm_inv_one_add_le_of_small haN.le).trans (by norm_num)) (fun p _ _ _ => hWordN p)
      refine ⟨h.1,fun p => ?_⟩
      have hCut := (h.2 (f p)).2
      have hOrdinary := allocatedCut_zero_eq_ordinaryCut p.2 (selectedTorusGeometryAtRatio D (zAt (w N) g j) j L)
        (finiteWindowOrdinaryAsPlaneWords (u N j)) Fin.elim0
      dsimp only [f] at hCut
      rw [hOrdinary] at hCut
      exact hCut
    obtain ⟨V',_,hDiff⟩ := finiteWindowOrdinaryTorusCutoff_succ_of_preparedWords D L hL j κ ρ (3*ρ/4)
      hκ hρ (by positivity) (fun N => zAt (w N) g j) (fun N => zAt (w N) g (j+1))
      (Z j) (Z (j+1)) hz (hz₀.trans (by norm_num)) ha hNZ
      (fun N => u N j) (fun N => u N (j+1)) V (fun p => e (f p)) he'
      (hFin j hj') hV (hSteps j hj') hPrice
    refine ⟨V',fun p => ?_⟩
    let q : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
    letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hDiff q p.1.property.2)
      (fun _ => bot_le) fun N => ?_
    change (u N (j+1) q - V' q).variation univ ≤ _
    rw [← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le ((R/2)*T) κ hκ.le ((R/2) • x)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
