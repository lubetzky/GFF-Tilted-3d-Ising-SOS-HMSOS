-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftSteinerAverage
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialSeedMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftKineticMass
import Mathlib.Tactic

/-! # Positive spatial price for the actual finite ordinary seed -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open MeasureTheory Filter Set
open scoped ENNReal
open TiltedIsing.Impl.Reference Packet7R1

/-- The dilated ordinary seed inherits one positive Steiner exponent on
the full physical cutoff-first tail, at every auxiliary period. The
spatial exponent precedes the native degree weight and normalized order. -/
theorem finiteWindow_ordinaryLiftSteinerMass_withSpatialReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∀ a : ℝ, 0 < a → ∃ γ > 0, ∃ C > 0,
      ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ K →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ (r k : ℕ), 0 < r → 0 < k →
          ∀ (β : Fin (2*k) → Bool × Bool) (o : Slots (2*k) 0) (T : ℝ) [Fact (0 < T)],
          let s := packet7InitialRadius D / 2
          let b := (packet7C3Parameters D).sqrtDisc
          let μ := (lift ⟨D,L,hL,N⟩ r Fin.elim0 β o).plane.map (fun x => s • x)
          ENNReal.ofReal (a^(2*k) * (s/b)^k * (γ*b^2)^r) *
            (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) ≤
            ENNReal.ofReal C * ENNReal.ofReal (s^2) := by
  obtain ⟨κ,hκ,Hseed⟩ := finiteWindow_ordinarySeedMass_withSpatialReserve_on_compact K hK hpos
  let F := 2 + 12288 / κ^4
  refine ⟨κ/8,by positivity,?_⟩
  intro a ha
  obtain ⟨γ,hγ,C,hC,H⟩ := Hseed a ha
  refine ⟨γ,hγ,F*C,by positivity,?_⟩
  intro D hWidth
  filter_upwards [H D hWidth, eventually_ge_atTop (1 : ℝ)] with L hL hLarge
  intro hLp
  filter_upwards [hL hLp] with N hSeed r k hr hk β o T hT
  intro s b μ
  let w : Window := ⟨D,L,hLp,N⟩
  let : Nonempty (Slots (2*k) 0) := ⟨o⟩
  have hs : 0 < s := hpos hWidth
  have hb : 0 < b := (packet7C3Parameters D).sqrtDisc_pos
  let : Fact (0 < L) := ⟨hLp⟩
  let : Fact (0 < s*L) := ⟨mul_pos hs hLp⟩
  by_cases hf : k ≤ 2*r
  · let e := ENNReal.ofReal (a^(2*k) * γ^r)
    let d := (-(s/b)) ^ ((4*r-2*k)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))
    let M := ‖d‖ₑ * ENNReal.ofReal C
    let e' := ENNReal.ofReal ((s/b)^k * (b^2)^r)
    have he₀ : e ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < a^(2*k) * γ^r)).ne'
    have heT : e ≠ ⊤ := ENNReal.ofReal_ne_top
    let E : Pos (2*k) 0 ≃ᵐ Pos (2*k) 0 :=
      (Homeomorph.smulOfNeZero s hs.ne').toMeasurableEquiv
    have hBudget (j : Slots (2*k) 0) :
        (∫⁻ x, referenceUV_torusSteinerWeight (s * L) κ (s • x)
          ∂(lift w r Fin.elim0 β j).torus.variation) ≤ M/e := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl he₀) (Or.inl heT)).mpr
      rw [mul_comm]
      have h := hSeed r (2*k) hr (by omega) (even_two_mul k) β j
      change e * (∫⁻ x, referenceUV_torusSteinerWeight (s * L) κ x
        ∂((lift w r Fin.elim0 β j).torus.map E).variation) ≤ M at h
      rwa [E.measurableEmbedding.variation_map,
        lintegral_map (referenceUV_torusSteinerWeight_measurable _ _) E.measurable] at h
    have hPrice := finiteWindowLift_auxiliarySteinerMass_le_of_torusMass w r hLarge
      (even_two_mul k) Fin.elim0 β o s T κ hs hκ (M/e) hBudget
    have hE : ENNReal.ofReal (a^(2*k) * (s/b)^k * (γ*b^2)^r) = e' * e := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (s/b)^k * (b^2)^r)]
      congr 1
      rw [mul_pow]
      ring
    rw [hE]
    calc
      _ ≤ (e' * e) * (ENNReal.ofReal F * (M/e)) := mul_le_mul' le_rfl hPrice
      _ = ENNReal.ofReal F * (e' * M) := by
        rw [show (e' * e) * (ENNReal.ofReal F * (M/e)) =
          ENNReal.ofReal F * (e' * ((M/e)*e)) from by ac_rfl, ENNReal.div_mul_cancel he₀ heT]
      _ = _ := by
        have hScale : e' * ‖d‖ₑ = ENNReal.ofReal (s^2) :=
          finiteWindow_ordinaryDilationFactor_weight hs hb hr hf
        rw [show e' * M = (e' * ‖d‖ₑ) * ENNReal.ofReal C from by unfold M; rw [mul_assoc],
          hScale, ENNReal.ofReal_mul (by positivity : 0 ≤ F)]
        ac_rfl
  · have hZero : (lift w r Fin.elim0 β o).plane = 0 :=
      finiteWindow_ordinaryLift_eq_zero_of_degree_gt w r (by omega) β o
    change ENNReal.ofReal _ * (∫⁻ x, referenceUV_torusSteinerWeight T _ x
      ∂((lift w r Fin.elim0 β o).plane.map (fun x => s • x)).variation) ≤ _
    simp only [hZero, VectorMeasure.map_zero, VectorMeasure.variation_zero, lintegral_zero_measure,
      mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
