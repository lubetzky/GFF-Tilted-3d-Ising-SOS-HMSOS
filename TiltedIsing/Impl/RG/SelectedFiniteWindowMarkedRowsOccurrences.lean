-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOccurrencePeriodFromWords
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import all TiltedIsing.Impl.RG.SelectedWindowEnvelope

/-! # The two occurrence limits on one prepared word table -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The priced prepared words yield the two occurrence limits using the
same cutoff-free physical table. The plane occurrence rows retain
the limiting prepared words used in the period comparison. -/
theorem selectedP267PhysicalOccurrences_withPlaneWords_of_markedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (κ κ' ρ : ℝ) (a : Fin 3 → Bool → ℂ) (Z : ℝ → ℂ),
        let D := packet7C3SelectedChart P i
        32 * Real.sqrt (384 / Real.pi^2) ≤ ρ → κ ≤ κ₀ →
        P267MarkedRowsAt D g κ κ' ρ B j a →
        ‖nativeStepRatio D g j‖ < 1/4 → Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z L))) →
        ∃ (U : Window → SelectedPlaneWords)
          (V : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
          (Y : SelectedPlaneWords) (e : SelectedP180ScalarOccurrence → ℝ≥0∞),
          let row (o : SelectedP180ScalarOccurrence) :=
            selectedP180PlaneOccurrenceTerm D g j Y o.1 (.inr 1) o.2
          (∑' o, e o) ≠ ⊤ ∧ (∀ o, (row o).variation univ ≤ e o) ∧
          (∀ o, Tendsto (fun L => VectorMeasure.etvDist (V L o) (row o)) atTop (𝓝 0)) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            (∀ o, (V L o).variation univ ≤ e o) ∧
            (∀ᶠ N : ℕ in atTop,
              (∀ o, (selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o).variation
                univ ≤ e o) ∧ P267ConservingSectorJetsAt ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) a ∧
              ∀ f m β col, Even f → 0 < f → m ≤ 2 →
                IsFiniteMeasure (U ⟨D,L,hL,N⟩ f m β col).variation) ∧
            ∀ o, Tendsto (fun N => VectorMeasure.etvDist
              (selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o) (V L o)) atTop (𝓝 0) := by
  obtain ⟨B,κ₀,hB,hκ₀,HC⟩ := selectedP267PhysicalOccurrenceCutoff_of_preparedWordVariation P
  refine ⟨B,κ₀,hB,hκ₀,?_⟩
  intro i g j κ κ' ρ a Z D hρfloor hκcap hRows hz₀ hz hZ
  obtain ⟨hκ,hκκ',hρ,_,δ,M,U,V,Y,hδ,hM,hSum,hSmall,hY,hRows,hPeriod⟩ := hRows
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D/2*L
  let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ 2
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT (L : ℝ) (hL : 0 < L) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hL
  have hMono (L : ℝ) (hL : 0 < L) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂)
      (A : SelectedPlaneWords) (p : PlaneInputIndex) (hp : active p) :
      letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L hL)⟩
      torusReceivingWordMass (T L) w₁ j A p ≤ torusReceivingWordMass (T L) w₂ j A p := by
    rcases p with ⟨f,m,β,col⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L hL)⟩
    letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hp.2.1⟩⟩
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hw (R • x)
  have hzSmall : ∀ᶠ L : ℝ in atTop, ‖Z L‖ < 1/2 :=
    hz.norm.eventually (Iio_mem_nhds (hz₀.trans (by norm_num)))
  obtain ⟨e,he,hCut⟩ := HC i g j κ ρ δ hκ.le hκcap hρ hδ hρfloor U V Z M hM hSum hSmall (by
    filter_upwards [hRows,hZ,hzSmall] with L hRows hZ hzSmall
    intro hL
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L hL)⟩
    obtain ⟨_,hWindow,hLimit⟩ := hRows hL
    refine ⟨hzSmall,hZ hL,?_,hLimit⟩
    filter_upwards [hWindow,(hZ hL).norm.eventually (Iio_mem_nhds hzSmall)] with N hN hZsmall
    exact ⟨hZsmall.le,fun p hp => (hMono L hL hκκ'.le _ p hp).trans (hN.1 p hp)⟩)
  have hP := selectedP267PhysicalOccurrencePeriod_of_preparedWordVariation P i g j V Y Z M hM hz₀ hz
    (by
      rintro ⟨f,m,β,col⟩ hp
      letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hp.2.1⟩⟩
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' 0
        (hκ.le.trans hκκ'.le) (R • x)).trans (hY _ hp))
    (hRows.mono fun L hL hPos p hp => (hMono L hPos (hκ.le.trans hκκ'.le) _ p hp).trans ((hL hPos).1 p hp))
    (by
      intro p hp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hPeriod p hp)
        (fun _ => bot_le) fun L => ?_
      by_cases hL : 0 < L
      · rcases p with ⟨f,m,β,col⟩
        simpa only [dite_eq_left hL,torusReceivingWordMass,T] using
          hMono L hL hκ.le (fun f m β col => V L f m β col - Y f m β col) ⟨f,m,β,col⟩ hp
      · simp [hL])
  refine ⟨U,_,Y,e,he,?_,hP,?_⟩
  · intro o
    exact variation_le_of_eventually_le_and_etvDist _ _ _ (by
      filter_upwards [hCut,eventually_gt_atTop (0 : ℝ)] with L hL hPos
      exact (hL hPos).1 o) (hP o)
  · filter_upwards [hCut,hRows] with L hCut hRows
    intro hL
    obtain ⟨hV,hN,hLim⟩ := hCut hL
    refine ⟨hV,?_,hLim⟩
    filter_upwards [hN,(hRows hL).2.1] with N hN hU
    refine ⟨hN,hU.2,fun f m β col he hf hm => ⟨?_⟩⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L hL)⟩
    letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
    rw [← lintegral_one]
    exact ((lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ'
      (hκ.le.trans hκκ'.le) (R • x)).trans (hU.1 ⟨f,m,β,col⟩ ⟨he,hf,hm⟩)).trans_lt (hM _)

/-- The priced prepared words yield the two occurrence limits using the
same cutoff-free physical table. The occurrence price extends to the
plane by variation convergence. -/
theorem selectedP267PhysicalOccurrences_of_markedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (κ κ' ρ : ℝ) (a : Fin 3 → Bool → ℂ) (Z : ℝ → ℂ),
        let D := packet7C3SelectedChart P i
        32 * Real.sqrt (384 / Real.pi^2) ≤ ρ → κ ≤ κ₀ →
        P267MarkedRowsAt D g κ κ' ρ B j a →
        ‖nativeStepRatio D g j‖ < 1/4 → Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z L))) →
        ∃ (U : Window → SelectedPlaneWords)
          (V : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
          (Y : SelectedP180ScalarOccurrence → VM 0 2) (e : SelectedP180ScalarOccurrence → ℝ≥0∞),
          (∑' o, e o) ≠ ⊤ ∧ (∀ o, (Y o).variation univ ≤ e o) ∧
          (∀ o, Tendsto (fun L => VectorMeasure.etvDist (V L o) (Y o)) atTop (𝓝 0)) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            (∀ o, (V L o).variation univ ≤ e o) ∧
            (∀ᶠ N : ℕ in atTop,
              (∀ o, (selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o).variation
                univ ≤ e o) ∧ P267ConservingSectorJetsAt ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) a ∧
              ∀ f m β col, Even f → 0 < f → m ≤ 2 →
                IsFiniteMeasure (U ⟨D,L,hL,N⟩ f m β col).variation) ∧
            ∀ o, Tendsto (fun N => VectorMeasure.etvDist
              (selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o) (V L o)) atTop (𝓝 0) := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedP267PhysicalOccurrences_withPlaneWords_of_markedRows P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j κ κ' ρ a Z D hρ hκ hRows hz hZ hCut
  obtain ⟨U, V, Y, e, h⟩ := H i g j κ κ' ρ a Z hρ hκ hRows hz hZ hCut
  exact ⟨U, V, fun o => selectedP180PlaneOccurrenceTerm D g j Y o.1 (.inr 1) o.2, e, h⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
