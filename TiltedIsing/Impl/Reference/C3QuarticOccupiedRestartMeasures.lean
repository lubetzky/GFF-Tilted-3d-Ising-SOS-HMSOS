-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVIncomingBudget
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # A common UV coefficient family for occupied shell tests -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem eq_of_etvDist_cutoffLimits
    {X : Type*} [MeasurableSpace X] (U V : VectorMeasure X ℂ)
    (W : ℕ → VectorMeasure X ℂ)
    (hU : Tendsto (fun M => VectorMeasure.etvDist U (W M)) atTop (𝓝 0))
    (hV : Tendsto (fun M => VectorMeasure.etvDist V (W M)) atTop (𝓝 0)) : U = V := by
  have hsum := hU.add hV
  rw [zero_add] at hsum
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  refine le_antisymm (ge_of_tendsto hsum (Eventually.of_forall fun M => ?_)) bot_le
  exact (VectorMeasure.etvDist_triangle U (W M) V).trans_eq (by
    rw [VectorMeasure.etvDist_comm (W M) V])

private theorem tendsto_etvDist_of_weightedCutoff {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X ℂ) (W : ℕ → VectorMeasure X ℂ) (w : X → ℝ≥0∞)
    (hw : ∀ x, 1 ≤ w x) (d C : ℝ≥0∞) (hd : d ≠ 0) (hd' : d ≠ ⊤)
    (hC : C ≠ ⊤)
    (hb : ∀ M : ℕ, d * (∫⁻ x, w x ∂(U - W M).variation) ≤ C * (3/4 : ℝ≥0∞)^M) :
    Tendsto (fun M => VectorMeasure.etvDist U (W M)) atTop (𝓝 0) := by
  have hθ : (3/4 : ℝ≥0∞) < 1 := by norm_num [ENNReal.div_lt_iff]
  have hK : d⁻¹ * C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hC
  have ht := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hK)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro M
  have hDist : VectorMeasure.etvDist U (W M) ≤ ∫⁻ x, w x ∂(U - W M).variation := by
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono hw
  have h := mul_le_mul' (le_refl (a := d⁻¹)) ((mul_le_mul' le_rfl hDist).trans (hb M))
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hd hd', one_mul, ← mul_assoc] at h

/-- One family of pinned ordinary coefficients carries the weighted
incoming budget, the UV limit at each period and the volume limit at
each fixed degree and coupling order. The equality between the two
constructions follows from uniqueness in total variation at fixed
period on the same upper dilation. -/
theorem packet7C3OrdinaryPinnedUV_measureFamily_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) :
    let Side := {L : ℝ // 1 ≤ L}
    let X (f : ℕ) := (Fin f ⊕ Fin 0) → ℝ × ℝ
    ∃ κ γ C : ℝ, 0 < κ ∧ 0 < γ ∧ 0 < C ∧
      ∃ (U : K → Side → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VectorMeasure (X f) ℂ)
        (V : K → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VectorMeasure (X f) ℂ),
        (∀ (w : K) (L : Side) f (hf : 2 ≤ f) β r,
          let hL := zero_lt_one.trans_le L.property
          letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L f hf β r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β
              (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
        (∀ (w : K) f (hf : 2 ≤ f) β r,
          Tendsto (fun L : Side => VectorMeasure.etvDist (U w L f hf β r) (V w f hf β r))
            atTop (𝓝 0)) ∧
        ∀ (w : K) (L : Side),
          let hL := zero_lt_one.trans_le L.property
          letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
          let mass (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            letI _nonemptySlots : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
            nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ)
              (fun (_ : Fin 0 → Bool) β => U w L f hf β r)
          else 0
          (∑' f : ℕ, ENNReal.ofReal (a^f) *
            ∑' r : ℕ, ENNReal.ofReal (γ^r) * mass f r) ≤ ENNReal.ofReal C ∧
          ∀ u : ℂ, ‖u‖ ≤ γ →
            (∑' f : ℕ, ENNReal.ofReal (a^f) *
              ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * mass f (r+1)) ≤
                ENNReal.ofReal (C/γ * ‖u‖) := by
  classical
  intro Side X
  obtain ⟨κ,b,γ,C,hκ,_,hγ,hC,HU⟩ :=
    packet7C3WardUVEndpoint_jointSteiner_on_compact K hK hpos a ha top
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ',hκ',δ,hδ,HP⟩ := nativeUVC3Top_planeDiagonal_on_compact K hK hpos ε hε hsmall top
  dsimp only at HU
  choose U hCut hMass using HU
  have hP (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) :
      ∃ P : K → ℕ → VectorMeasure (X f) ℂ, ∀ (w : K) (r : ℕ),
        Tendsto (fun L : Side => VectorMeasure.etvDist (U w L f 0 hf Fin.elim0 β r) (P w r))
          atTop (𝓝 0) := by
    let pin : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    obtain ⟨Q,P,B,hB,hQ,hVol,_⟩ := HP f 0 hf Fin.elim0 β pin
    refine ⟨P,fun w r => ?_⟩
    have hEq (L : Side) : U w L f 0 hf Fin.elim0 β r = Q w L r := by
      let hL := zero_lt_one.trans_le L.property
      let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
      let W M := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β pin
      have hLim := hCut w L f 0 hf Fin.elim0 β r
      refine eq_of_etvDist_cutoffLimits _ _ W hLim ?_
      refine tendsto_etvDist_of_weightedCutoff _ W
        (fun x => nativeUVWeight κ' (referenceUV_toSquareTorus L ∘ x))
        (fun _ => nativeUVWeight_one_le κ' hκ'.le _) (ENNReal.ofReal δ ^ r) B
        (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hB ?_
      intro M
      exact (ENNReal.le_tsum r).trans (hQ w L top M)
    simp_rw [hEq]
    apply ENNReal.tendsto_nhds_zero.mpr
    intro η hη
    filter_upwards [hVol r η hη] with L hL
    exact hL w
  choose V hV using hP
  refine ⟨κ,γ,C,hκ,hγ,hC,fun w L f hf β r => U w L f 0 hf Fin.elim0 β r,
    fun w f hf β r => V f hf β w r, ?_, ?_,?_⟩
  · intro w L f hf β r
    exact hCut w L f 0 hf Fin.elim0 β r
  · intro w f hf β r
    exact hV f hf β w r
  · intro w L hL mass
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    let M (f m r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      letI _nonemptySlots : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
      nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ) (fun χ β => U w L f m hf χ β r)
      else 0
    have hZero (f r : ℕ) : mass f r = M f 0 r := by
      by_cases hf : 2 ≤ f
      · simp only [mass,M,dite_eq_left hf]
        congr 1
        funext χ
        rw [Subsingleton.elim χ (Fin.elim0 : Fin 0 → Bool)]
      · simp only [mass,M,dite_eq_right hf]
    refine ⟨?_,?_⟩
    · refine (ENNReal.tsum_le_tsum fun f => ?_).trans (hMass w L).1
      simp only [hZero]
      simpa only [pow_zero,mul_one] using
        (ENNReal.le_tsum (f := fun m => ENNReal.ofReal (a^f*b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * M f m r) 0)
    · intro u hu
      refine (ENNReal.tsum_le_tsum fun f => ?_).trans ((hMass w L).2 u hu)
      simp only [hZero]
      simpa only [pow_zero,mul_one] using
        (ENNReal.le_tsum (f := fun m => ENNReal.ofReal (a^f*b^m) *
          ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * M f m (r+1)) 0)

end TiltedIsing.Impl.Reference
