-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointSpatialLimit
public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameFinite
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # Coupling-summed mass of the two-source UV seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The compact joint order budget pays for the actual series of two-source
words at a coupling in its disc, with the full field-degree weight. -/
theorem nativeUV_jointWords_summedMass_on_compact_uniformTop
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    :
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
    ∀ (top : NativeUVC3TopDilation),
    ∃ (U : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
        K → {T : ℝ // 1 ≤ T} → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
      (V : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
        K → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ f (hf : 2 ≤ f ∧ Even f) χ α w (T : {T : ℝ // 1 ≤ T}) r,
        let hT := zero_lt_one.trans_le T.property
        letI : Fact (0 < T.val) := ⟨hT⟩
        IsFiniteMeasure (U f hf.1 χ α w T r).variation ∧
        Tendsto (fun N : ℕ => VectorMeasure.etvDist (U f hf.1 χ α w T r)
          (nativeUVC3TopCoefficient T w hT (hpos w.property)
            top 0 N r χ α (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
      (∀ f (hf : 2 ≤ f ∧ Even f) χ α w r,
        (ENNReal.ofReal γ ^ r * ENNReal.ofReal (a^f)) *
          (∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂(V f hf.1 χ α w r).variation) ≤ B ∧
        ∀ s : ℝ, 0 < s → Tendsto (fun L : ℝ => if h : 1 ≤ s*L then
          letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le h⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (s*L) (κ/4) x ∂
            (U f hf.1 χ α w ⟨max 1 (s*L), le_max_left _ _⟩ r - V f hf.1 χ α w r).variation
          else 0) atTop (𝓝 0)) ∧
      ∀ w (T : {T : ℝ // 1 ≤ T}) (u : ℂ), ‖u‖ ≤ γ →
        letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
        let A f hf χ α r := u^r • U f hf χ α w T r
        ∃ hA : ∀ f (hf : 2 ≤ f ∧ Even f) χ α, (∑' r, (A f hf.1 χ α r).variation univ) ≠ ⊤,
          (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
              nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
                ∂(referenceUV_sumCoefficients (A f hf.1 χ α) (hA f hf χ α)).variation
            else 0) ≤ B ∧
          (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
              referenceUV_torusSteinerWeight T (κ/2) x
                ∂(referenceUV_sumCoefficients (A f hf.1 χ α) (hA f hf χ α)).variation
            else 0) ≤ B := by
  classical
  obtain ⟨κ, γ, hκ, hγ, B, hB, hTop⟩ :=
    nativeUV_jointPeriodMass_and_planeLimits_on_compact_uniformTop K hK hpos a ha
  refine ⟨κ, γ, hκ, hγ, B, hB, ?_⟩
  intro top
  obtain ⟨U, V, hCut, hVol, hMass⟩ := hTop top
  have hIndividual (f : ℕ) (hf : 2 ≤ f ∧ Even f) (χ : Fin 2 → Bool) (α : Fin f → Bool × Bool)
      (w : K) (T : {T : ℝ // 1 ≤ T}) (r : ℕ) :
      letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
      (ENNReal.ofReal γ ^ r * ENNReal.ofReal (a^f)) *
        (∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
          ∂(U f hf.1 χ α w T r).variation) ≤ B := by
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    let m (χ' : Fin 2 → Bool) (α' : Fin f → Bool × Bool) :=
      ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x) ∂(U f hf.1 χ' α' w T r).variation
    have hTerm : m χ α ≤ ∑ χ', ∑ α', m χ' α' :=
      (Finset.single_le_sum (f := m χ) (fun _ _ => bot_le) (Finset.mem_univ α)).trans
        (Finset.single_le_sum (f := fun χ' => ∑ α', m χ' α') (fun _ _ => bot_le)
          (Finset.mem_univ χ))
    refine (mul_le_mul' le_rfl hTerm).trans ?_
    rw [mul_assoc]
    have hTotal := (ENNReal.le_tsum r).trans (hMass w T)
    apply le_trans (mul_le_mul' le_rfl (ENNReal.le_tsum f)) at hTotal
    simpa only [m, dite_eq_left hf] using hTotal
  have hNonzero (f r : ℕ) : ENNReal.ofReal γ ^ r * ENNReal.ofReal (a^f) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne')
      (ENNReal.ofReal_pos.mpr (pow_pos ha _)).ne'
  have hFinite (f r : ℕ) : ENNReal.ofReal γ ^ r * ENNReal.ofReal (a^f) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro f hf χ α w T r
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    have hOne (x : (Fin f ⊕ Fin 2) → ℝ × ℝ) :
        1 ≤ nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x) :=
      nativeUVWeight_one_le _ hκ.le _
    refine ⟨⟨(referencePlanar_finiteVariation_of_weighted_bound _ _ hOne _ _
      (hNonzero f r) (hFinite f r) hB (hIndividual f hf χ α w T r)).lt_top⟩, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hCut f hf.1 χ α w T r) (fun _ => bot_le) fun N => ?_
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono hOne
  · intro f hf χ α w r
    have hSpatial (s : ℝ) (hs : 0 < s) :=
      nativeUV_jointWord_steinerLimit_of_periodMass s (κ/2) hs (half_pos hκ)
        (fun T => U f hf.1 χ α w T r) (V f hf.1 χ α w r) _ B
        (hNonzero f r) (hFinite f r) hB (hVol f hf.1 χ α w r)
        (fun T => by
          rw [show 2 * (κ/2) = κ by ring]
          exact hIndividual f hf χ α w T r)
    refine ⟨(hSpatial 1 zero_lt_one).1, fun s hs => ?_⟩
    simpa only [show κ / 2 / 2 = κ / 4 by ring] using (hSpatial s hs).2
  intro w T u hu
  let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
  intro A
  let wt {f : ℕ} (x : (Fin f ⊕ Fin 2) → ℝ × ℝ) :=
    nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
  let m (f : ℕ) (hf : 2 ≤ f) (χ : Fin 2 → Bool) (α : Fin f → Bool × Bool) (r : ℕ) :=
    ∫⁻ x, wt x ∂(A f hf χ α r).variation
  have hTerm (f : ℕ) (hf : 2 ≤ f) (χ : Fin 2 → Bool) (α : Fin f → Bool × Bool) (r : ℕ) :
      m f hf χ α r ≤ ENNReal.ofReal γ ^ r *
          ∫⁻ x, wt x ∂(U f hf χ α w T r).variation := by
    simp only [m, A, VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖u ^ r‖ₑ * _ ≤ _
    rw [enorm_pow, ← ofReal_norm]
    exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hu) _) le_rfl
  have hBudget :
      (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
        ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∑' r, m f hf.1 χ α r else 0) ≤ B := by
    have hSwap :
        (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∑' r, m f hf.1 χ α r else 0) =
          ∑' f : ℕ, ∑' r : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ χ, ∑ α, m f hf.1 χ α r else 0 := by
      apply tsum_congr
      intro f
      by_cases hf : 2 ≤ f ∧ Even f
      · simp only [dite_eq_left hf, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
          ENNReal.tsum_mul_left]
      · simp [hf]
    rw [hSwap, ENNReal.tsum_comm]
    refine (ENNReal.tsum_le_tsum fun r => ?_).trans (hMass w T)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun f => ?_
    by_cases hf : 2 ≤ f ∧ Even f
    · simp only [dite_eq_left hf]
      rw [mul_left_comm (ENNReal.ofReal γ ^ r)]
      apply mul_le_mul' le_rfl
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun χ _ => ?_
      exact Finset.sum_le_sum fun α _ => hTerm f hf.1 χ α r
    · simp [hf]
  have hA (f : ℕ) (hf : 2 ≤ f ∧ Even f) (χ : Fin 2 → Bool) (α : Fin f → Bool × Bool) :
      (∑' r, (A f hf.1 χ α r).variation univ) ≠ ⊤ := by
    have hDegree := (ENNReal.le_tsum (f := fun f => if h : 2 ≤ f ∧ Even f then
        ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∑' r, m f h.1 χ α r else 0) f).trans hBudget
    rw [dite_eq_left hf] at hDegree
    have hPrice : (∑ χ, ∑ α, ∑' r, m f hf.1 χ α r) ≠ ⊤ := by
      intro hTop
      have ha' := (ENNReal.ofReal_pos.mpr (pow_pos ha f)).ne'
      rw [hTop, ENNReal.mul_top ha'] at hDegree
      exact hB (top_unique hDegree)
    refine ne_top_of_le_ne_top hPrice (le_trans ?_ (Finset.single_le_sum
      (f := fun χ => ∑ α, ∑' r, m f hf.1 χ α r) (fun _ _ => zero_le) (Finset.mem_univ χ)))
    refine le_trans (ENNReal.tsum_le_tsum fun r => ?_)
      (Finset.single_le_sum (f := fun α => ∑' r, m f hf.1 χ α r)
        (fun _ _ => zero_le) (Finset.mem_univ α))
    rw [← lintegral_one]
    exact lintegral_mono fun x => nativeUVWeight_one_le _ hκ.le (referenceUV_toSquareTorus T ∘ x)
  refine ⟨hA, ?_⟩
  have hWeighted :
      (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then ENNReal.ofReal (a^f) * ∑ χ, ∑ α,
        ∫⁻ x, wt x ∂(referenceUV_sumCoefficients (A f hf.1 χ α) (hA f hf χ α)).variation
        else 0) ≤ B := by
    refine (ENNReal.tsum_le_tsum fun f => ?_).trans hBudget
    split_ifs with hf
    · apply mul_le_mul' le_rfl
      refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_
      refine (lintegral_mono' (referenceUV_sumCoefficients_variation_le _ _) le_rfl).trans ?_
      rw [lintegral_sum_measure]
    · exact le_rfl
  refine ⟨hWeighted, (ENNReal.tsum_le_tsum fun f => ?_).trans hWeighted⟩
  split_ifs with hf
  · apply mul_le_mul' le_rfl
    refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => lintegral_mono fun x => ?_
    have hx := referenceUV_torusSteinerWeight_le_nativeUVWeight T (κ/2) (half_pos hκ).le x
    rwa [show 2 * (κ/2) = κ by ring] at hx
  · exact le_rfl

/-- The compact joint order budget pays for the actual series of two-source
words at a coupling in its disc, with the full field-degree weight. -/
theorem nativeUV_jointWords_summedMass_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) :
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
    ∃ (U : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
        K → {T : ℝ // 1 ≤ T} → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
      (V : (f : ℕ) → 2 ≤ f → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
        K → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ f (hf : 2 ≤ f ∧ Even f) χ α w (T : {T : ℝ // 1 ≤ T}) r,
        let hT := zero_lt_one.trans_le T.property
        letI : Fact (0 < T.val) := ⟨hT⟩
        IsFiniteMeasure (U f hf.1 χ α w T r).variation ∧
        Tendsto (fun N : ℕ => VectorMeasure.etvDist (U f hf.1 χ α w T r)
          (nativeUVC3TopCoefficient T w hT (hpos w.property)
            top 0 N r χ α (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
      (∀ f (hf : 2 ≤ f ∧ Even f) χ α w r,
        (ENNReal.ofReal γ ^ r * ENNReal.ofReal (a^f)) *
          (∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂(V f hf.1 χ α w r).variation) ≤ B ∧
        ∀ s : ℝ, 0 < s → Tendsto (fun L : ℝ => if h : 1 ≤ s*L then
          letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le h⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (s*L) (κ/4) x ∂
            (U f hf.1 χ α w ⟨max 1 (s*L), le_max_left _ _⟩ r - V f hf.1 χ α w r).variation
          else 0) atTop (𝓝 0)) ∧
      ∀ w (T : {T : ℝ // 1 ≤ T}) (u : ℂ), ‖u‖ ≤ γ →
        letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
        let A f hf χ α r := u^r • U f hf χ α w T r
        ∃ hA : ∀ f (hf : 2 ≤ f ∧ Even f) χ α, (∑' r, (A f hf.1 χ α r).variation univ) ≠ ⊤,
          (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
              nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
                ∂(referenceUV_sumCoefficients (A f hf.1 χ α) (hA f hf χ α)).variation
            else 0) ≤ B ∧
          (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
              referenceUV_torusSteinerWeight T (κ/2) x
                ∂(referenceUV_sumCoefficients (A f hf.1 χ α) (hA f hf χ α)).variation
            else 0) ≤ B := by
  obtain ⟨κ, γ, hκ, hγ, B, hB, h⟩ :=
    nativeUV_jointWords_summedMass_on_compact_uniformTop K hK hpos a ha
  exact ⟨κ, γ, hκ, hγ, B, hB, h top⟩

end TiltedIsing.Impl.Reference.Packet7R1
