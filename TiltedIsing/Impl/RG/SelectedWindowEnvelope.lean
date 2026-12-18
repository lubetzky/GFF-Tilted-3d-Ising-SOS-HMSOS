-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass
public import TiltedIsing.Impl.RG.SelectedOccurrenceEnvelopeSum

/-! # One envelope for finite windows and their period limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem variation_le_of_eventually_le_and_etvDist
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι} [l.NeBot]
    (u : ι → VectorMeasure X ℂ) (v : VectorMeasure X ℂ) (a : ℝ≥0∞)
    (hu : ∀ᶠ i in l, (u i).variation univ ≤ a)
    (hv : Tendsto (fun i => VectorMeasure.etvDist (u i) v) l (𝓝 0)) :
    v.variation univ ≤ a := by
  have hT : Tendsto (fun i => a + VectorMeasure.etvDist (u i) v) l (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hv
  refine ge_of_tendsto hT ?_
  filter_upwards [hu] with i hi
  have h := VectorMeasure.etvDist_triangle v (u i) 0
  rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_right,
    VectorMeasure.etvDist_comm v (u i), add_comm] at h
  exact h.trans (add_le_add hi le_rfl)

/-- The guarded window estimates give one summable majorant for the
cutoff-limit and plane-limit occurrences. The large-period and large-cutoff
conditions precede the occurrence labels. -/
theorem commonP180OccurrenceEnvelope_of_wordMass_and_variation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ A δ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < A → 0 < δ →
      32 * Real.sqrt (384 / Real.pi^2) ≤ A →
    ∀ (U : Window → SelectedPlaneWords)
      (period : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
      (plane : SelectedP180ScalarOccurrence → VM 0 2) (M : PlaneInputIndex → ℝ≥0∞),
    let D := packet7C3SelectedChart P i
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := packet7InitialRadius D / 2 * L
    (∀ p, M p ≠ ⊤) →
    (∑' p, envelopeActivity A δ j M p) < ⊤ →
    ENNReal.ofReal B * (∑' p, envelopeActivity A δ j M p) < 1 →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < R * T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∀ᶠ N : ℕ in atTop,
        ‖zAt ⟨D,L,hL,N⟩ g j‖ ≤ 1/2 ∧
        ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
          Even f → 0 < f → m ≤ 2 →
          (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y)
            ∂((U ⟨D,L,hL,N⟩) f m β c).variation) ≤ M ⟨f,m,β,c⟩) →
    (∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) o,
      Tendsto (fun N : ℕ => VectorMeasure.etvDist
        (selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o)
        (period L o)) atTop (𝓝 0)) →
    (∀ o, Tendsto (fun L => VectorMeasure.etvDist (period L o) (plane o)) atTop (𝓝 0)) →
    ∃ price : SelectedP180ScalarOccurrence → ℝ≥0∞,
      (∑' o, price o) ≠ ⊤ ∧
      (∀ o, (plane o).variation univ ≤ price o) ∧
      (∀ᶠ L : ℝ in atTop, ∀ o, (period L o).variation univ ≤ price o) := by
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedP180FiniteWindowOccurrence_variation_le_of_wordPrice P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j κ A δ hκ hcap hA hδ hA' U period plane M D R T hM hAct hSmall
    hWindows hCutoff hPlane
  let price (o : SelectedP180ScalarOccurrence) := occurrenceEnvelope B j M o.1 o.2.1
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ R*L := by
    have hR : 0 < R := by dsimp only [R]; positivity
    filter_upwards [eventually_ge_atTop (1/R)] with L hL
    exact ((div_le_iff₀ hR).mp hL).trans_eq (mul_comm _ _)
  have hPeriod : ∀ᶠ L : ℝ in atTop, ∀ o, (period L o).variation univ ≤ price o := by
    filter_upwards [hSide, eventually_gt_atTop (0 : ℝ), hWindows, hCutoff]
      with L hLside hL hWindow hCut
    intro o
    refine variation_le_of_eventually_le_and_etvDist
      (fun N : ℕ => selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j
        (U ⟨D,L,hL,N⟩) o) _ _ ?_ (hCut hL o)
    letI : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    filter_upwards [hWindow hL] with N hN
    let d := o.2.1
    let V := U ⟨D,L,hL,N⟩
    let p (k : Fin (d.r+1)) := inputTuple o.1 d.r ⟨d,rfl⟩ k
    have hWord (k : Fin (d.r+1)) :=
      hN.2 (d.fields k) (d.sources k) (d.legs k)
        (fun a => o.1 (d.sourceSlots.symm ⟨k,a⟩)) (d.fields_even k) (d.fields_positive k)
        (by simpa using Fintype.card_le_of_injective _ (d.sourceSlots_ordered k).injective)
    haveI hFinite (k : Fin (d.r+1)) :
        IsFiniteMeasure (selectedPlaneVertexInput d V o.1 k).variation := by
      letI : Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
        ⟨.inl ⟨0, d.fields_positive k⟩⟩
      constructor
      rw [← lintegral_one]
      refine (lintegral_mono fun y : Pos (d.fields k) (d.sources k) =>
        referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ (R • y)).trans_lt ?_
      exact (hWord k).trans_lt (lt_top_iff_ne_top.mpr (hM (p k)))
    have hb := hBound i g j L hL N hLside hN.1 κ hκ hcap d o.2.2 V o.1
      (fun k => M (p k)) (fun k => lt_top_iff_ne_top.mpr (hM (p k))) hWord
    refine hb.trans_eq ?_
    dsimp only [price, occurrenceEnvelope, d, p, R]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity : 0 ≤ B / ((2:ℝ)^j)⁻¹)]
  exact ⟨price, (occurrenceEnvelope_tsum_lt_top B A δ j M hB.le hA hδ hA' hM hAct hSmall).ne,
    fun o => variation_le_of_eventually_le_and_etvDist (fun L => period L o) (plane o) (price o)
      (hPeriod.mono fun _ h => h o) (hPlane o), hPeriod⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
