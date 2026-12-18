-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointSpatialLimit
public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.Reference.C3QuarticSeedVariationLimit
import Mathlib.Tactic

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed two-source UV words converge in the receiving Steiner weight
after evaluating their coupling series on a smaller disc. Both source slots
and the ordinary field labels are fixed across periods. -/
theorem nativeUV_jointWord_evaluatedSteinerLimit_of_orderMass
    {f m : ℕ} [Nonempty (Fin f ⊕ Fin m)] (s κ γ : ℝ) (hs : 0 < s) (hκ : 0 < κ) (hγ : 0 < γ)
    (U : {T : ℝ // 1 ≤ T} → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hLim : ∀ r, Tendsto (fun T => VectorMeasure.etvDist (U T r) (V r)) atTop (𝓝 0))
    (hMass : ∀ (T : {T : ℝ // 1 ≤ T}) r,
      letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
      ENNReal.ofReal γ ^ r *
        (∫⁻ x, nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ x) ∂(U T r).variation) ≤ B)
    (u : ℂ) (hu : ‖u‖ < γ) :
    let A T r := u^r • U T r
    let C r := u^r • V r
    ∃ (hA : ∀ T, (∑' r, (A T r).variation univ) ≠ ⊤)
      (hC : (∑' r, (C r).variation univ) ≠ ⊤),
      Tendsto (fun L : ℝ => if h : 1 ≤ s*L then
        letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le h⟩
        let T : {T : ℝ // 1 ≤ T} := ⟨max 1 (s*L), le_max_left _ _⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (s*L) (κ/2) x ∂
          (referenceUV_sumCoefficients (A T) (hA T) - referenceUV_sumCoefficients C hC).variation
        else 0) atTop (𝓝 0) := by
  intro A C
  let γe := ENNReal.ofReal γ
  let q := ‖u‖ₑ / γe
  have hγe : γe ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hγtop : γe ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq : q < 1 := by
    rw [show q = ‖u‖ₑ / γe from rfl, ENNReal.div_lt_iff (Or.inl hγe) (Or.inl hγtop), one_mul,
      ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 hu
  let m (r : ℕ) := q^r * B
  have hm : (∑' r, m r) ≠ ⊤ := by
    rw [show (fun r => m r) = (fun r => q^r * B) from rfl, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_geometric_lt_top.mpr hq).ne hB
  have hFactor r : q^r * γe^r = ‖u^r‖ₑ := by
    rw [← mul_pow, enorm_pow]
    congr 1
    exact ENNReal.div_mul_cancel hγe hγtop
  have hPlane r :
      γe^r * (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V r).variation) ≤ B :=
    (nativeUV_jointWord_steinerLimit_of_periodMass 1 κ zero_lt_one hκ
      (fun T => U T r) (V r) (γe^r) B (pow_ne_zero _ hγe)
      (ENNReal.pow_ne_top hγtop) hB (hLim r) (fun T => hMass T r)).1
  have hAw (T : {T : ℝ // 1 ≤ T}) r :
      letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
      (∫⁻ x, nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ x) ∂(A T r).variation) ≤ m r := by
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    simp only [A, VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖u^r‖ₑ * _ ≤ m r
    rw [← hFactor r, mul_assoc]
    exact mul_le_mul' le_rfl (hMass T r)
  have hAv T r : (A T r).variation univ ≤ m r := by
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    rw [← lintegral_one]
    exact (lintegral_mono (fun x => nativeUVWeight_one_le _ (by positivity : 0 ≤ 2*κ)
      (referenceUV_toSquareTorus T ∘ x))).trans (hAw T r)
  have hCv r : (C r).variation univ ≤ m r := by
    rw [← lintegral_one]
    refine (lintegral_mono (fun x => referencePlanar_steinerWeight_one_le κ hκ.le x)).trans ?_
    simp only [C, VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖u^r‖ₑ * _ ≤ m r
    rw [← hFactor r, mul_assoc]
    exact mul_le_mul' le_rfl (hPlane r)
  have hA T := ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum (hAv T))
  have hC := ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum hCv)
  have hDom : (∑' r, (m r + m r)) ≠ ⊤ := by
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hm, hm⟩
  have hTV := packet7C3SeedSeries_etvDist_tendsto_of_dominated atTop A C hA hC
    (fun r => m r + m r) hDom
    (Eventually.of_forall fun T r => by
      refine (VectorMeasure.etvDist_triangle (A T r) 0 (C r)).trans ?_
      simpa only [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_left] using
        add_le_add (hAv T r) (hCv r))
    (fun r => by
      simpa only [VectorMeasure.etvDist, A, C, ← smul_sub, VectorMeasure.variation_smul,
        Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_zero] using
        (ENNReal.Tendsto.const_mul (a := (‖u^r‖₊ : ℝ≥0∞)) (hLim r) (Or.inr ENNReal.coe_ne_top)))
  refine ⟨hA, hC, (nativeUV_jointWord_steinerLimit_of_periodMass s κ hs hκ
    (fun T => referenceUV_sumCoefficients (A T) (hA T)) (referenceUV_sumCoefficients C hC)
    1 (∑' r, m r) one_ne_zero ENNReal.one_ne_top hm hTV ?_).2⟩
  intro T
  let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
  rw [one_mul]
  refine (lintegral_mono' (referenceUV_sumCoefficients_variation_le _ _) le_rfl).trans ?_
  rw [lintegral_sum_measure]
  exact ENNReal.tsum_le_tsum (hAw T)

/-- On a compact width set, the evaluated positive-field joint UV words
retain the actual cutoff coefficients and converge to their summed plane
counterparts with both marks present. -/
theorem nativeUV_jointWords_cutoff_and_evaluatedSteinerLimit_on_compact_uniformTop
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    :
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧
      ∀ top : NativeUVC3TopDilation, ∃ (U : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → {T : ℝ // 1 ≤ T} → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ f hf χ α w (T : {T : ℝ // 1 ≤ T}) r,
        let hT := zero_lt_one.trans_le T.property
        letI : Fact (0 < T.val) := ⟨hT⟩
        Tendsto (fun N : ℕ => VectorMeasure.etvDist (U f hf χ α w T r)
          (nativeUVC3TopCoefficient T w hT (hpos w.property)
            top 0 N r χ α (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
      ∀ f (hf : 2 ≤ f ∧ Even f) χ α w (s : ℝ), 0 < s → ∀ u : ℂ, ‖u‖ < γ →
        let A T r := u^r • U f hf.1 χ α w T r
        let C r := u^r • V f hf.1 χ α w r
        ∃ (hA : ∀ T, (∑' r, (A T r).variation univ) ≠ ⊤)
          (hC : (∑' r, (C r).variation univ) ≠ ⊤),
          Tendsto (fun L : ℝ => if h : 1 ≤ s*L then
            letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le h⟩
            let T : {T : ℝ // 1 ≤ T} := ⟨max 1 (s*L), le_max_left _ _⟩
            ∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ x ∂
              (referenceUV_sumCoefficients (A T) (hA T) - referenceUV_sumCoefficients C hC).variation
            else 0) atTop (𝓝 0) := by
  classical
  obtain ⟨κ, γ, hκ, hγ, B, hB, hTop⟩ :=
    nativeUV_jointPeriodMass_and_planeLimits_on_compact_uniformTop K hK hpos a ha
  refine ⟨κ/2/2, γ, half_pos (half_pos hκ), hγ, ?_⟩
  intro top
  obtain ⟨U, V, hCut, hVol, hMass⟩ := hTop top
  refine ⟨U, V, ?_, ?_⟩
  · intro f hf χ α w T r
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hCut f hf χ α w T r) (fun _ => bot_le) fun N => ?_
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono fun x => nativeUVWeight_one_le _ hκ.le (referenceUV_toSquareTorus T ∘ x)
  · intro f hf χ α w s hs u hu
    let p := ENNReal.ofReal (a^f)
    have hp : p ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos ha f)).ne'
    refine nativeUV_jointWord_evaluatedSteinerLimit_of_orderMass s (κ/2) γ hs (half_pos hκ) hγ
      (U f hf.1 χ α w) (V f hf.1 χ α w) (p⁻¹ * B)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp) hB) (hVol f hf.1 χ α w) ?_ u hu
    intro T r
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    rw [show 2 * (κ/2) = κ by ring]
    let m (χ' : Fin 2 → Bool) (α' : Fin f → Bool × Bool) :=
      ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x) ∂(U f hf.1 χ' α' w T r).variation
    have hEntry : m χ α ≤ ∑ χ', ∑ α', m χ' α' :=
      (Finset.single_le_sum (f := m χ) (fun _ _ => bot_le) (Finset.mem_univ α)).trans
        (Finset.single_le_sum (f := fun χ' => ∑ α', m χ' α')
          (fun _ _ => bot_le) (Finset.mem_univ χ))
    have hOrder := (ENNReal.le_tsum r).trans (hMass w T)
    have hPaid : ENNReal.ofReal γ ^ r * (p * m χ α) ≤ B := by
      apply le_trans ?_ hOrder
      apply mul_le_mul' le_rfl
      refine (mul_le_mul' le_rfl hEntry).trans ?_
      simpa only [dite_eq_left hf, p, m] using
        (ENNReal.le_tsum (f := fun n => if hn : 2 ≤ n ∧ Even n then
          ENNReal.ofReal (a^n) * ∑ χ', ∑ α', ∫⁻ x,
            nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x) ∂(U n hn.1 χ' α' w T r).variation
          else 0) f)
    have hPay := mul_le_mul' (le_refl p⁻¹) hPaid
    rw [mul_left_comm (ENNReal.ofReal γ ^ r) p, ← mul_assoc (p⁻¹),
      ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top, one_mul] at hPay
    exact hPay

/-- Evaluate the joint period comparison for a fixed upper dilation. -/
theorem nativeUV_jointWords_cutoff_and_evaluatedSteinerLimit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) :
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧
      ∃ (U : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → {T : ℝ // 1 ≤ T} → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ f hf χ α w (T : {T : ℝ // 1 ≤ T}) r,
        let hT := zero_lt_one.trans_le T.property
        letI : Fact (0 < T.val) := ⟨hT⟩
        Tendsto (fun N : ℕ => VectorMeasure.etvDist (U f hf χ α w T r)
          (nativeUVC3TopCoefficient T w hT (hpos w.property)
            top 0 N r χ α (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
      ∀ f (hf : 2 ≤ f ∧ Even f) χ α w (s : ℝ), 0 < s → ∀ u : ℂ, ‖u‖ < γ →
        let A T r := u^r • U f hf.1 χ α w T r
        let C r := u^r • V f hf.1 χ α w r
        ∃ (hA : ∀ T, (∑' r, (A T r).variation univ) ≠ ⊤)
          (hC : (∑' r, (C r).variation univ) ≠ ⊤),
          Tendsto (fun L : ℝ => if h : 1 ≤ s*L then
            letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le h⟩
            let T : {T : ℝ // 1 ≤ T} := ⟨max 1 (s*L), le_max_left _ _⟩
            ∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ x ∂
              (referenceUV_sumCoefficients (A T) (hA T) - referenceUV_sumCoefficients C hC).variation
            else 0) atTop (𝓝 0) := by
  obtain ⟨κ, γ, hκ, hγ, hTop⟩ :=
    nativeUV_jointWords_cutoff_and_evaluatedSteinerLimit_on_compact_uniformTop K hK hpos a ha
  exact ⟨κ, γ, hκ, hγ, hTop top⟩

end TiltedIsing.Impl.Reference.Packet7R1
