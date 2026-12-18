-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardGroupedMarkedHistoryInput
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthPlaneFamily
public import TiltedIsing.Impl.RG.DensityWardRestoredSelectedWords
import TiltedIsing.Impl.RG.DensityWardSampledSingletonMass
import TiltedIsing.Impl.RG.DensityTransferWordRescale
import TiltedIsing.Impl.Reference.SquareChartConnectedInputDivision

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- The two sampled singleton insertions use one signed word table.
The degree reserve pays the common field divisor and leaves twice the
outgoing birth weight. Both marked reads hold at the same periods. -/
theorem selectedWardDividedSingletons_of_sampledSeeds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hVac : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201)
    (ρ κCap : ℝ) (hρ : 0 < ρ) (hκCap : 0 < κCap) :
    ∃ δ κ₀ : ℝ, 0 < δ ∧ 0 < κ₀ ∧ κ₀ ≤ κCap ∧
    ∀ κ ∈ Ioc 0 κ₀, ∀ i g, g ∈ ball (0 : ℂ) δ → ∀ (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := c/2*L.val
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
      let d := (nativeDivisor D g j)⁻¹
      ∃ (V : SelectedScalarInputWord → NativeEarlierJoinWord 1) (U : Side → ∀ a, VM (V a).degree 1)
        (E : SelectedScalarInputWord → ℝ≥0∞),
        (∑' a, E a) < ⊤ ∧
        (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V a).measure.variation) < ⊤ ∧
          Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L (U L a - (V a).measure)) l (𝓝 0)) ∧
        ∀ᶠ L in l,
          let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
          let window : Window := ⟨D,L.val,L.property,0⟩
          let Q := nativeReceivingLowModeProjection c L.val j
          let M (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L.val w w (Pi.single (-n) 1) (Pi.single n 1) j
          (∀ a, nativeJetMass (T L) κ (2*ρ) R R (V a).dirs (U L a) ≤ E a) ∧
          ∀ n,
            parityMap _ (M n).1 = (M n).1 ∧ parityMap _ (M n).2.1 = (M n).2.1 ∧
            (∀ z, nativeOrdinaryTranslate c L.val (T L) z (M n).1 =
              finiteWindowTransferCharacter (T L) z (-n) • (M n).1) ∧
            (∀ z, nativeOrdinaryTranslate c L.val (T L) z (M n).2.1 =
              finiteWindowTransferCharacter (T L) z n • (M n).2.1) ∧
            (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval window (fun _ => -n)
              {V a with measure := U L a}))) ((basis _).coord u (Q (rescaleEven d (M n).1)))) ∧
            ∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval window (fun _ => n)
              {V a with measure := U L a}))) ((basis _).coord u (Q (rescaleEven d (M n).2.1))) := by
  obtain ⟨δS, κ₀, σ, hδS, hκ₀, hσ, hReserve, hCap, hSlots⟩ :=
    selectedWardRestoredSharedWords_of_centered_and_sampledSeeds_withBudget P hsupport hPrinted hVac
      hRate dᵣ hdᵣ hRatio (2*ρ*Real.sqrt 2) κCap 1 hκCap zero_lt_one
  obtain ⟨δE, hδE, hEven⟩ := selectedWardSampledSingletons_even_and_translate P
  refine ⟨min δS (min dᵣ δE), κ₀, lt_min hδS (lt_min hdᵣ hδE), hκ₀, hCap, ?_⟩
  intro κ hκ i g hg w j D c Side l T R hR d
  have hgS := ball_subset_ball (min_le_left ..) hg
  have hgR := ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg
  have hgE := ball_subset_ball ((min_le_right ..).trans (min_le_right ..)) hg
  have hd : ‖d‖ ≤ 2 :=
    (norm_nativeDivisor_inv_le_of_ratio D g j ((hRatio i g (mem_ball_zero_iff.mp hgR) j).trans
      (by norm_num))).trans (by norm_num)
  have hρσ : 2*ρ ≤ σ / Real.sqrt 2 := (le_div_iff₀ (by positivity)).mpr hReserve
  obtain ⟨E, hE, _, hRows⟩ := hSlots i g hgS w j
  obtain ⟨u, v, hPlane, hCmp, hRows⟩ := hRows 1
  change (ℝ → ∀ q : SectorWord 1, VM q.1 1) at u
  change (∀ q : SectorWord 1, VM q.1 1) at v
  let tag (p : SelectedScalarInputWord) : SectorWord 1 := ⟨p.1.val,p.2,fun _ => 0⟩
  let V := wardGroupedMarkedHistoryWord d v
  let U (L : Side) (p : SelectedScalarInputWord) :=
    d^(p.1.val/2) • u L.val (tag p)
  let pull : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  let a (p : SelectedScalarInputWord) :=
    ENNReal.ofReal (σ^p.1.val * (Real.sqrt R)^p.1.val *
      R^(ordinaryJetOrder (V p).dirs + 1) / R^2)
  have ha (p : SelectedScalarInputWord) : a p ≠ 0 := by dsimp [a]; positivity
  have hPlaneWord (p : SelectedScalarInputWord) :
      (∫⁻ x, referencePlanar_steinerWeight κ₀ (R • x) ∂(v (tag p)).variation) < ⊤ := by
    have h := (ENNReal.le_tsum (tag p)).trans_lt hPlane
    change a p * (∫⁻ x, referencePlanar_steinerWeight κ₀ (R • x) ∂(v (tag p)).variation) < ⊤ at h
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ha p)
  have hTorusWord (p : SelectedScalarInputWord) :
      Tendsto (fun L => earlierJoinBirthTorusMoment D κ₀ R hR L (u L.val (tag p) - v (tag p))) l (𝓝 0) := by
    have hInv : (a p)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ha p)
    have hBound := ENNReal.Tendsto.const_mul (a := (a p)⁻¹) (hCmp.comp pull) (Or.inr hInv)
    rw [mul_zero] at hBound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound (fun _ => bot_le) ?_
    intro L
    let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
    have h := ENNReal.le_tsum
      (f := fun q : SectorWord 1 => nativeJetMass (T L) κ₀ σ R R (selectedPlaneDirections ∘ q.2.1)
        ((u L.val - v) q)) (tag p)
    change a p * earlierJoinBirthTorusMoment D κ₀ R hR L (u L.val (tag p) - v (tag p)) ≤ _ at h
    have h' := mul_le_mul' (le_rfl (a := (a p)⁻¹)) h
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ha p) ENNReal.ofReal_ne_top, one_mul] at h'
    change _ ≤ (a p)⁻¹ * nativeJetFamilyMassAt (fun q : SectorWord 1 => q.1) (T L) κ₀ σ R R
      (fun q => selectedPlaneDirections ∘ q.2.1) (u L.val - v)
    simpa only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR (hT L)), nativeJetFamilyMass] using h'
  refine ⟨V,U,E 1,hE 1,?_,?_⟩
  · intro p
    let : Nonempty (Slots (tag p).1 1) := ⟨.inr 0⟩
    let aₘ := ‖d^(p.1.val/2)‖ₑ
    have haₘ : aₘ ≠ ⊤ := by finiteness
    refine ⟨?_, ?_⟩
    · change (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(d^(p.1.val/2) • v (tag p)).variation) < ⊤
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top haₘ.lt_top ((lintegral_mono fun x =>
        referencePlanar_steinerWeight_mono_parameter κ₀ κ hκ.2 (R • x)).trans_lt (hPlaneWord p))
    · have hLim := ENNReal.Tendsto.const_mul (a := aₘ) (hTorusWord p) (Or.inr haₘ)
      rw [mul_zero] at hLim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le) ?_
      intro L
      let : Fact (0 < R*(packet7InitialRadius D / 2 * L.val)) := ⟨mul_pos hR (hT L)⟩
      change earlierJoinBirthTorusMoment D κ R hR L
        (d^(p.1.val/2) • u L.val (tag p) - d^(p.1.val/2) • v (tag p)) ≤ _
      rw [← smul_sub]
      unfold earlierJoinBirthTorusMoment
      dsimp only
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        referenceTorus_torusSteinerWeight_mono _ hκ.2 _)
  · filter_upwards [pull.eventually hRows, pull.eventually (hEven i g hgE w)] with L hL hSymm
    intro hRT window Q M
    let : Fact (0 < R*T L) := hRT
    obtain ⟨hBounds,hRead⟩ := hL L.property
    have hOne : (1 : Fin 2) ≠ 0 := by decide
    let (p : SelectedScalarInputWord) : IsFiniteMeasure (u L.val (tag p)).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ₀ σ R R hκ₀.le hσ hR
        p.1.property.2 ((V p).dirs) (u L.val (tag p))
        (((hBounds p).1).trans_lt ((ENNReal.le_tsum p).trans_lt (hE 1)))
    refine ⟨?_,?_⟩
    · intro p
      refine le_trans ?_ ((wardGroupedMarkedHistoryWord_mass_le (T L) κ₀ σ R 2 hR.le hσ.le
        (by norm_num) d hd (u L.val) p).trans ((hBounds p).1))
      simp only [V, U, wardGroupedMarkedHistoryWord]
      unfold nativeJetMass
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr))
        (lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono _ hκ.2 _)
    · intro n
      let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L.val w w
        (fun k => if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0)
        (fun k => if k = -n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0) j
      have hBare (z : ℤ × ℤ) : (fun k => if k = z then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0) =
          (Pi.single z (1 : ℂ) : (ℤ × ℤ) → ℂ) := by
        funext k
        simp [Pi.single_apply, packet7C3_bareField_eq_one]
      have hLeft : (A (-n)).1 = (M n).1 := by
        simp only [A, hBare, neg_neg, M]
      have hRight : (A n).1 = (M n).2.1 := by
        have hSwap : (A n).1 = (A (-n)).2.1 := (hSymm j n).1
        rw [hSwap]
        simp only [A, hBare, neg_neg, M]
      have hEq (p : SelectedScalarInputWord) :
          wardGroupedMarkedHistoryWord d (u L.val) p = {V p with measure := U L p} := rfl
      refine ⟨hLeft ▸ (hSymm j (-n)).2.1, hRight ▸ (hSymm j n).2.1,
        fun z => hLeft ▸ (hSymm j (-n)).2.2 z, fun z => hRight ▸ (hSymm j n).2.2 z, ?_, ?_⟩
      · intro z
        have h := wardGroupedMarkedHistoryWord_masked_hasSum_of_taggedRows window j (-n) d (u L.val) (A (-n)).1 z
          (by
            have h := (hRead (-n) z).1
            rw [ite_eq_right hOne] at h
            exact h)
        simpa only [hLeft, hEq] using h
      · intro z
        have h := wardGroupedMarkedHistoryWord_masked_hasSum_of_taggedRows window j n d (u L.val) (A n).1 z
          (by
            have h := (hRead n z).1
            rw [ite_eq_right hOne] at h
            exact h)
        simpa only [hRight, hEq] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
