-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedQuarticVolume
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.Reference.ContinuumIncomingLimit
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import TiltedIsing.Impl.Reference.C3QuarticOccupiedLocalProbes
import TiltedIsing.Impl.Reference.C3QuarticOccupiedProbeTranslation
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
import Mathlib.Tactic

/-! # The signed quartic readout of the selected ordinary coefficients -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem quarticLogReadout_coord (c L : ℝ) (h : ((0,0) : ℤ × ℤ) ∈ irModes c L) :
    packet7C3QuarticLogReadout c L =
      (L : ℂ)^6 • (basis _).coord (packet7C3QuarticSupport c L (0,0) h) := by
  rw [packet7C3QuarticLogReadout, dite_eq_left h]
  congr 2
  exact quadSet_map _ _

/-- On the native low-mode carrier, the connected-order linear test
is the quartic coordinate used to define the running local value. -/
theorem selectedOrdinaryQuarticLogReadout_eq_quarticKernel
    (c L : ℝ) (hL : 0 < L) (h : ((0,0) : ℤ × ℤ) ∈ irModes c L)
    (Y : Alg (irDim c L)) :
    packet7C3QuarticLogReadout c L Y = quarticKernel c L Y := by
  let u := packet7C3QuarticSupport c L (0,0) h
  have hu : (packet7C3OccupiedQuarticSupport c L h).map (phiEmb _) = u := quadSet_map _ _
  have hCard : (packet7C3OccupiedQuarticSupport c L h).card = 4 := by
    rw [← Finset.card_map (f := phiEmb (irDim c L)), hu]
    exact packet7C3QuarticSupport_card c L (0,0) h
  rw [quarticLogReadout_coord c L h, LinearMap.smul_apply, smul_eq_mul, quarticKernel_eq_weighted c Y h]
  change _ = ((L : ℂ)^2)^(packet7C3OccupiedQuarticSupport c L h).card / (L : ℂ)^2 *
    (basis _).coord ((packet7C3OccupiedQuarticSupport c L h).map (phiEmb _)) Y
  rw [hCard, hu]
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp
  <;> ring

/-- The selected quartic coordinate uses both chiralities at the same
retained mode and therefore factors through the incoming shell mask. -/
theorem selectedOrdinaryQuarticLogReadout_lowModeProjection
    (c L : ℝ) (j : ℕ) (h : ((0,0) : ℤ × ℤ) ∈ irModes c L)
    (hm : ∀ w : ℤˣ, irEquiv c L (⟨(0,0),h⟩,w) ∈ lowShellModes c L j)
    (Y : Alg (irDim c L)) :
    packet7C3QuarticLogReadout c L (nativeReceivingLowModeProjection c L j Y) =
      packet7C3QuarticLogReadout c L Y := by
  classical
  let u := packet7C3QuarticSupport c L (0,0) h
  have hu : ∀ i ∈ u, blockMode i ∈ lowShellModes c L j := by
    intro i hi
    simp only [u, packet7C3QuarticSupport, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rw [blockMode_phi] <;> apply hm
  rw [quarticLogReadout_coord c L h, nativeReceivingLowModeProjection_eq]
  simp only [LinearMap.smul_apply, smul_eq_mul, ← show u =
    packet7C3QuarticSupport c L (0,0) h from rfl, Module.Basis.coord_apply, repr_torus]
  rw [Finset.prod_eq_one (fun i hi => ite_eq_left (hu i hi)), one_mul]

/-- The quartic test annihilates the vacuum. -/
theorem selectedOrdinaryQuarticLogReadout_one (c L : ℝ) :
    packet7C3QuarticLogReadout c L 1 = 0 := by
  by_cases h : ((0,0) : ℤ × ℤ) ∈ irModes c L
  · have hU : (packet7C3QuarticSupport c L (0,0) h).Nonempty :=
      Finset.card_pos.mp (by rw [packet7C3QuarticSupport_card]; decide)
    rw [quarticLogReadout_coord c L h, LinearMap.smul_apply,
      show (1 : Alg (irDim c L)) = algebraMap ℂ _ 1 by simp,
      coord_algebraMap_of_nonempty hU, smul_zero]
  · simp [packet7C3QuarticLogReadout, h]

/-- A retained word in any other degree has zero signed quartic test. -/
theorem selectedOrdinaryQuarticRetainedRead_eq_zero_of_degree_ne
    (c L T : ℝ) (a : ℂ) {n : ℕ} (hn : n ≠ 4)
    (β : Fin n → Bool × Bool) (y : Fin n → ℝ × ℝ) :
    nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L) n β y = 0 := by
  by_cases h : ((0,0) : ℤ × ℤ) ∈ irModes c L
  · have hw := coord_wedge_eq_zero_of_card_ne
      (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y l))
      (packet7C3QuarticSupport c L (0,0) h) (2*irDim c L) (by omega)
      (by simpa only [packet7C3QuarticSupport_card] using Ne.symm hn)
    rw [nativeCenteredRetainedRead, quarticLogReadout_coord c L h,
      LinearMap.smul_apply, smul_eq_mul]
    change _ * _ = _
    rw [show (basis _).coord _ _ = 0 from hw, mul_zero]
  · simp [nativeCenteredRetainedRead, packet7C3QuarticLogReadout, h]

/-- Translation preserves the quartic test of a retained word.
Both neutral pairs are on the common adapted mode. -/
theorem selectedOrdinaryQuarticRetainedRead_translate
    (c L T : ℝ) (a : ℂ) {n : ℕ} (β : Fin n → Bool × Bool)
    (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L) n β (fun i => y i+z) =
      nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L) n β y := by
  by_cases hn : n = 4
  · subst n
    by_cases h : ((0,0) : ℤ × ℤ) ∈ irModes c L
    · let U := packet7C3OccupiedQuarticSupport c L h
      let A := irEquiv c L (⟨(0,0),h⟩,(1 : ℤˣ))
      let B := irEquiv c L (⟨(0,0),h⟩,(-1 : ℤˣ))
      have hAB : A ≠ B := by
        intro he
        have hs : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c L).injective he)
        norm_num at hs
      have hU : U = quadSet A B := rfl
      have hCard : U.card = 4 := hU.symm ▸ quadSet_card hAB
      have hNeutral : (∏ i ∈ U, packet7C3SlowTranslationWeight c L T z i) = 1 :=
        hU.symm ▸ packet7C3SlowTranslationWeight_quadSet c L T z hAB
      have hTest : ∀ (γ : Fin U.card → Bool × Bool) (u : Fin U.card → ℝ × ℝ),
          nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L) U.card γ
            (fun i => u i+z) =
          nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L) U.card γ u := by
        intro γ u
        have H := packet7C3OccupiedSlowWedge_coord_translate c L T a U γ u z
        dsimp only at H
        rw [hNeutral, one_mul, packet7C3OccupiedSlowWedge_coord,
          packet7C3OccupiedSlowWedge_coord] at H
        simp only [nativeCenteredRetainedRead, packet7C3QuarticLogReadout, dite_eq_left h,
          LinearMap.smul_apply, smul_eq_mul]
        exact congrArg (fun w : ℂ => (L : ℂ)^6 * w) H
      exact (hCard ▸ hTest) β y
    · simp [nativeCenteredRetainedRead, packet7C3QuarticLogReadout, h]
  · rw [selectedOrdinaryQuarticRetainedRead_eq_zero_of_degree_ne c L T a hn,
      selectedOrdinaryQuarticRetainedRead_eq_zero_of_degree_ne c L T a hn]

private theorem quarticLabelSign_norm_le (c L : ℝ) (h : ((0,0) : ℤ × ℤ) ∈ irModes c L)
    (β : Fin 4 → Bool × Bool) :
    ‖packet7C3QuarticLabelSign c L (0,0) h β‖ ≤ 1 := by
  classical
  by_cases hβ : Function.Injective β
  · have hbij := (Fintype.bijective_iff_injective_and_card β).mpr ⟨hβ, by decide⟩
    let e := Equiv.ofBijective quarticOrderedLabels (by decide : Function.Bijective quarticOrderedLabels)
    let σ : Equiv.Perm (Fin 4) := (Equiv.ofBijective β hbij).trans e.symm
    have hσ : β = quarticOrderedLabels ∘ σ := by
      funext i
      exact (e.apply_symm_apply (β i)).symm
    unfold packet7C3QuarticLabelSign
    rw [hσ, ← Function.comp_assoc, (ExteriorAlgebra.ιMulti ℂ 4 (M := Gen (irDim c L))).map_perm]
    simp only [Units.smul_def, map_zsmul]
    change ‖(Equiv.Perm.sign σ : ℤ) • packet7C3QuarticLabelSign c L (0,0) h quarticOrderedLabels‖ ≤ 1
    rw [quarticLabelSign_ordered]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · unfold packet7C3QuarticLabelSign
    rw [(ExteriorAlgebra.ιMulti ℂ 4).map_eq_zero_of_not_injective _ (fun hi =>
      hβ (Function.Injective.of_comp hi)), map_zero, norm_zero]
    exact zero_le_one

/-- The Haar area and the four inverse Fourier areas in an ordinary
quartic word give the physical quartic normalization. The antiperiodic
phase is kept at finite period (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem selectedOrdinaryQuarticRetainedRead_area
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 4 → Bool × Bool) (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    (T : ℂ)^2 * nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L)
        4 β (x ∘ Sum.inl) =
      (Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L (0,0) h β *
        packet7C3QuarticFourierPhase T (0,0) (fun i => (β i).2) x := by
  intro c t T Q a
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs : (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)^2 = (t : ℂ)^3 * Q.sqrtDisc := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg (pow_nonneg ht.le _) Q.sqrtDisc_pos.le)
  rw [nativeCenteredRetainedRead, quarticLogReadout_coord c L h,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [Function.comp_apply]
  rw [packet7C3RetainedPositionProbe_quartic c L T a (0,0) h β x]
  dsimp only [a, T]
  push_cast
  have hs₄ : (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)^4 = ((t : ℂ)^3 * Q.sqrtDisc)^2 := by
    calc
      _ = ((Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)^2)^2 := by ring
      _ = _ := congrArg (fun z : ℂ => z^2) hs
  simp only [inv_inv, mul_pow, hs₄]
  field_simp [hLc, htc]

private theorem quarticFourierPhase_measurable (T : ℝ) (β : Fin 4 → Bool × Bool) :
    Measurable (packet7C3QuarticFourierPhase T (0,0) (fun i => (β i).2)) := by
  unfold packet7C3QuarticFourierPhase
  apply Finset.measurable_prod
  intro i _
  have h : Continuous (fun x : ℝ × ℝ =>
      Complex.exp (referenceDensityTorusRawFourierPhase T (0,0) x)) := by
    unfold referenceDensityTorusRawFourierPhase
    fun_prop
  by_cases hi : (β i).2
  · simp only [ite_eq_left hi]
    exact h.measurable.comp (measurable_pi_apply _)
  · simp only [ite_eq_right hi]
    exact h.measurable.comp (measurable_pi_apply _).neg

/-- The signed readout of one quartic retained word converges to
its signed plane coefficient multiplied by the physical conversion.
Only variation convergence is required, since the four phases have
unit modulus; the kinetic moment estimate is separate. -/
theorem selectedOrdinaryQuarticRetainedRead_tendsto
    (D : AdaptedInfraredCutoffData) (L₀ : ℝ)
    (h₀ : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L₀)
    (β : Fin 4 → Bool × Bool)
    (μ : ℝ → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation]
    (hVar : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0)) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    Tendsto (fun L : ℝ => (↑(t*L) : ℂ)^2 * ∫ᵛ x,
      nativeCenteredRetainedRead c L (t*L) a (packet7C3QuarticLogReadout c L) 4 β (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ L]) atTop
      (𝓝 ((Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L₀ (0,0) h₀ β * ν univ)) := by
  intro c t Q a
  let B := ContinuousLinearMap.mul ℝ ℂ
  let k : ℂ := (Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L₀ (0,0) h₀ β
  let F (L : ℝ) x := k * packet7C3QuarticFourierPhase (t*L) (0,0) (fun i => (β i).2) x
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hp (x) : Tendsto (fun L => F L x) atTop (𝓝 k) := by
    simpa only [F, Function.comp_apply, id_eq, mul_one] using ((packet7C3OccupiedQuarticPhase_tendsto (0,0)
      (fun i => (β i).2) x).comp (tendsto_id.const_mul_atTop ht)).const_mul k
  have hF : Tendsto (fun L => ∫ᵛ x, F L x ∂[B; μ L]) atTop (𝓝 (k * ν univ)) := by
    have h := tendsto_receivingIntegral_of_variation (μ := ν) μ hVar F (fun _ => k)
      (Eventually.of_forall fun L => (quarticFourierPhase_measurable (t*L) β).const_mul k)
      (C := ‖k‖) (Eventually.of_forall fun L x => by
        dsimp only [F]
        rw [norm_mul, packet7C3OccupiedQuarticPhase_norm, mul_one])
      (Eventually.of_forall hp)
    simpa only [B, VectorMeasure.integral_const, ContinuousLinearMap.mul_apply'] using h
  apply hF.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_minimalMode_mem c (packet7Radius_pos D)
    (m := (0,0)) (Or.inl rfl)] with L hL h
  let G (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) := nativeCenteredRetainedRead c L (t*L) a (packet7C3QuarticLogReadout c L) 4 β (x ∘ Sum.inl)
  change (∫ᵛ x, F L x ∂[B; μ L]) = (↑(t*L) : ℂ)^2 * (∫ᵛ x, G x ∂[B; μ L])
  have harea (x) : (↑(t*L) : ℂ)^2 * G x = F L x := by
    rw [selectedOrdinaryQuarticRetainedRead_area D hL h β x]
    rw [packet7C3QuarticLabelSign_eq c L c L₀ (0,0) (0,0) h h₀]
  rw [← Complex.ofReal_pow, ← Complex.real_smul, ← VectorMeasure.integral_fun_smul]
  simp_rw [Complex.real_smul, Complex.ofReal_pow, harea]

/-- The signed quartic test of one retained word costs only its variation
mass. The bound keeps the physical field conversion and is uniform in
the period. -/
theorem selectedOrdinaryQuarticRetainedRead_enorm_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 4 → Bool × Bool)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    ‖(↑(t*L) : ℂ)^2 * ∫ᵛ x,
      nativeCenteredRetainedRead c L (t*L) a (packet7C3QuarticLogReadout c L) 4 β (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc^2) * μ.variation univ := by
  intro c t Q a
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := t*L
  let k : ℂ := (Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L (0,0) h β
  let F := packet7C3QuarticFourierPhase T (0,0) (fun i => (β i).2)
  let G (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) := nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L) 4 β (x ∘ Sum.inl)
  have hp (x) : (T : ℂ)^2 * G x = k * F x :=
    selectedOrdinaryQuarticRetainedRead_area D hL h β x
  change ‖(T : ℂ)^2 * (∫ᵛ x, G x ∂[B; μ])‖ₑ ≤ _
  rw [← Complex.ofReal_pow, ← Complex.real_smul, ← VectorMeasure.integral_fun_smul]
  simp_rw [Complex.real_smul, Complex.ofReal_pow, hp]
  have hB : ‖B‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  calc
    _ ≤ ‖B‖ₑ * ∫⁻ x, ‖k * F x‖ₑ ∂μ.variation :=
      VectorMeasure.enorm_integral_le_lintegral_enorm
    _ ≤ ∫⁻ x, ‖k * F x‖ₑ ∂μ.variation := mul_le_of_le_one_left' hB
    _ ≤ ∫⁻ _ : (Fin 4 ⊕ Fin 0) → ℝ × ℝ, ENNReal.ofReal (Q.sqrtDisc^2) ∂μ.variation := by
      apply lintegral_mono
      intro x
      change ‖k * F x‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc^2)
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul, show ‖F x‖ = 1 from packet7C3OccupiedQuarticPhase_norm _ _ _ _,
        mul_one, show ‖k‖ = _ from norm_mul _ _, norm_pow, Complex.norm_of_nonneg Q.sqrtDisc_pos.le]
      exact mul_le_of_le_one_right (sq_nonneg _) (quarticLabelSign_norm_le c L h β)
    _ = _ := by rw [lintegral_const]

/-- A signed quartic reconstruction with a period-independent variation
envelope gives the planar readout and its absolute bound. -/
theorem selectedOrdinaryQuarticReadout_of_signedSeries
    (D : AdaptedInfraredCutoffData) (S : ℝ → ℂ) (L₀ : ℝ)
    (h₀ : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L₀)
    {I : Type*} (β : I → Fin 4 → Bool × Bool)
    (μ : ℝ → I → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : I → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (μ L i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (hVar : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (μ L i) (ν i)) atTop (𝓝 0))
    (E : I → ℝ≥0∞) (hE : (∑' i, E i) ≠ ⊤)
    (hMass : ∀ᶠ L : ℝ in atTop, ∀ i, (μ L i).variation univ ≤ E i) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let R (L : ℝ) (i : I) := (↑(t*L) : ℂ)^2 * ∫ᵛ x,
      nativeCenteredRetainedRead c L (t*L) a (packet7C3QuarticLogReadout c L) 4 (β i)
        (x ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; μ L i]
    let q := ∑' i, (Q.sqrtDisc : ℂ)^2 *
      packet7C3QuarticLabelSign c L₀ (0,0) h₀ (β i) * ν i univ
    (∀ᶠ L : ℝ in atTop, HasSum (R L) (S L)) →
    Tendsto S atTop (𝓝 q) ∧ ‖q‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc^2) * (∑' i, E i) := by
  intro c t Q a R q hSeries
  let J i := (Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L₀ (0,0) h₀ (β i) * ν i univ
  let B i := ENNReal.ofReal (Q.sqrtDisc^2) * E i
  have hB : (∑' i, B i) ≠ ⊤ := by
    rw [show (∑' i, B i) = ENNReal.ofReal (Q.sqrtDisc^2) * ∑' i, E i from ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE
  have hBf (i : I) : B i ≠ ⊤ :=
    ((ENNReal.le_tsum (f := B) i).trans_lt (lt_top_iff_ne_top.mpr hB)).ne
  have hRlim (i : I) : Tendsto (fun L => R L i) atTop (𝓝 (J i)) :=
    selectedOrdinaryQuarticRetainedRead_tendsto D L₀ h₀ (β i) (fun L => μ L i) (ν i) (hVar i)
  have hRbound : ∀ᶠ L : ℝ in atTop, ∀ i, ‖R L i‖ₑ ≤ B i := by
    filter_upwards [hMass, eventually_gt_atTop (0 : ℝ),
      eventually_minimalMode_mem c (packet7Radius_pos D) (m := (0,0)) (Or.inl rfl)]
      with L hMassL hL hMode i
    exact (selectedOrdinaryQuarticRetainedRead_enorm_le D hL hMode (β i) (μ L i)).trans
      (mul_le_mul' le_rfl (hMassL i))
  have hBnorm (i : I) : ‖(B i).toReal‖ₑ = B i := by
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hBf i)]
  have hSummable : Summable (fun i => (B i).toReal) := by
    have h : (∑' i, ‖(B i).toReal‖ₑ) ≠ ⊤ := by simpa only [hBnorm] using hB
    simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using
      tsum_enorm_ne_top_iff_summable_norm.mp h
  refine ⟨?_, ?_⟩
  · refine (tendsto_tsum_of_dominated_convergence hSummable hRlim ?_).congr'
      (hSeries.mono fun L hL => hL.tsum_eq)
    filter_upwards [hRbound] with L hL i
    simpa only [toReal_enorm] using ENNReal.toReal_mono (hBf i) (hL i)
  · have hJ (i : I) : ‖J i‖ₑ ≤ B i :=
      le_of_tendsto (hRlim i).enorm (hRbound.mono fun _ hL => hL i)
    change ‖∑' i, J i‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc^2) * (∑' i, E i)
    rw [← show (∑' i, B i) = ENNReal.ofReal (Q.sqrtDisc^2) * ∑' i, E i from ENNReal.tsum_mul_left]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hJ)

/-- A signed quartic reconstruction of the actual native shell increment
gives its planar quartic, with an absolute bound from the same retained
coefficients. The subtraction removes the incoming action before the
next field division, as in the signed successor rule at §5.7.1 [`sec:sharp-source-flow`]. -/
theorem selectedNativeQuarticIncrement_of_signedQuarticSeries
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L₀ : ℝ)
    (h₀ : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L₀)
    {I : Type*} (β : I → Fin 4 → Bool × Bool)
    (μ : ℝ → I → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : I → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (μ L i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (hVar : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (μ L i) (ν i)) atTop (𝓝 0))
    (E : I → ℝ≥0∞) (hE : (∑' i, E i) ≠ ⊤)
    (hMass : ∀ᶠ L : ℝ in atTop, ∀ i, (μ L i).variation univ ≤ E i) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
    let U L := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
    let S L := quarticKernel c L (V (j+1) L - U L)
    let R (L : ℝ) (i : I) := (↑(t*L) : ℂ)^2 * ∫ᵛ x,
      nativeCenteredRetainedRead c L (t*L) a (packet7C3QuarticLogReadout c L) 4 (β i)
        (x ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; μ L i]
    let q := ∑' i, (Q.sqrtDisc : ℂ)^2 *
      packet7C3QuarticLabelSign c L₀ (0,0) h₀ (β i) * ν i univ
    (∀ᶠ L : ℝ in atTop, HasSum (R L) (S L)) →
    Tendsto S atTop (𝓝 q) ∧ ‖q‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc^2) * (∑' i, E i) := by
  intro c t Q a V U S R q hSeries
  exact selectedOrdinaryQuarticReadout_of_signedSeries D S L₀ h₀ β μ ν hVar E hE hMass hSeries

end TiltedIsing.Impl.Reference.Packet7R1
