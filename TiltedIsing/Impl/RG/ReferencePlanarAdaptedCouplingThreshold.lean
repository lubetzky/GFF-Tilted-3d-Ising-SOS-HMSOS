-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedInputsMargin
import Mathlib.Tactic

/-! # Quantitative coupling reserve

The fixed factors in the adapted endpoint estimate are finite. This lemma
selects a positive coupling radius after those factors and the budget are fixed.
-/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A geometric denominator and a linear coupling factor fit any positive
budget on a sufficiently small disc. -/
theorem referencePlanar_adapted_couplingReserve
    (P T b : ℝ≥0∞) (hP : P ≠ ⊤) (hT : T ≠ ⊤) (hb : 0 < b) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ x : ℝ≥0∞, x ≤ η →
      x * T < 1 ∧ P * x * (1 - x * T)⁻¹ ≤ b := by
  let η := min ((1 / 2 : ℝ≥0∞) / (T + 1)) (b / (2 * P + 1))
  have hη : 0 < η := by
    apply lt_min
    · exact ENNReal.div_pos_iff.mpr ⟨by norm_num, ENNReal.add_ne_top.mpr ⟨hT, by norm_num⟩⟩
    · exact ENNReal.div_pos_iff.mpr ⟨ne_of_gt hb, ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (by norm_num) hP, by norm_num⟩⟩
  refine ⟨η, hη, ?_⟩
  intro x hx
  have hxt : x * T ≤ 1 / 2 := by
    calc
      x * T ≤ ((1 / 2 : ℝ≥0∞) / (T + 1)) * (T + 1) :=
        mul_le_mul' (hx.trans (min_le_left _ _)) (le_add_right le_rfl)
      _ = 1 / 2 := by
        rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by simp)
          (ENNReal.add_ne_top.mpr ⟨hT, by norm_num⟩), mul_one]
  have hi : (1 - x * T)⁻¹ ≤ 2 := by
    have hs : (1 / 2 : ℝ≥0∞) ≤ 1 - x * T := by
      have h := tsub_le_tsub_left hxt (1 : ℝ≥0∞)
      norm_num at h ⊢
      exact h
    have h := ENNReal.inv_le_inv.mpr hs
    norm_num at h ⊢
    exact h
  refine ⟨lt_of_le_of_lt hxt (by norm_num), ?_⟩
  calc
    P * x * (1 - x * T)⁻¹ ≤ P * x * 2 := mul_le_mul' le_rfl hi
    _ ≤ (2 * P + 1) * (b / (2 * P + 1)) := by
      have hh := mul_le_mul' (show 2 * P ≤ 2 * P + 1 from le_add_right le_rfl)
        (hx.trans (min_le_right _ _))
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
    _ = b := by
      rw [mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by simp)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hP, by norm_num⟩), mul_one]

/-- Applying the reserve to the factorization occurring in the adapted
endpoint estimate. `K` is the external-leg and Jacobian factor, and `T`
is the rescaled coupling factor. -/
theorem referencePlanar_adapted_budget_threshold
    (A D E F K T b : ℝ≥0∞)
    (hA : A ≠ ⊤) (hD : D ≠ ⊤) (hE : E ≠ ⊤)
    (hF : F ≠ ⊤) (hK : K ≠ ⊤) (hT : T ≠ ⊤) (hb : 0 < b) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ x : ℝ≥0∞, x ≤ η →
      x * T < 1 ∧ A * (D * (E * (K * x) * (F * (1 - x * T)⁻¹))) ≤ b := by
  have hp : A * D * E * K * F ≠ ⊤ := by finiteness
  obtain ⟨η, hη, H⟩ := referencePlanar_adapted_couplingReserve
    (A * D * E * K * F) T b hp hT hb
  refine ⟨η, hη, ?_⟩
  intro x hx
  obtain ⟨ht, hbudget⟩ := H x hx
  refine ⟨ht, ?_⟩
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hbudget

/-- The quantitative adapted budget admits a positive coupling disc once the
fixed degree reserve has been selected. -/
theorem referencePlanar_adapted_physical_budget_threshold
    (D : InfraredShellData) (C : JetFlowConstants) (cS γ : ℝ)
    (B a : ℝ≥0∞) (J cm cp : ℂ) (budget : ℝ)
    (hγ : 0 < γ) (hB : B ≠ ⊤) (ha : 4 * a < 1)
    (hb : 0 < budget) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ g : ℂ, ‖g‖ₑ ≤ η →
      ‖g * J^2 * (cm * cp)‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 ∧
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/C.κ^4) *
        (ENNReal.ofReal ((infraredScale D 0)^(-2 : ℝ)) * ‖J*g*(cm*cp)‖ₑ *
          ((B+2*B*(1-3/4 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal γ)⁻¹ *
            (1-‖g*J^2*(cm*cp)‖ₑ*(ENNReal.ofReal γ)⁻¹)⁻¹ *
              (1-4*a)⁻¹))) ≤ ENNReal.ofReal budget := by
  have hi : (1 - 4*a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt ha))
  have hg : (ENNReal.ofReal γ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hγ))
  have hf : (B+2*B*(1-3/4 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal γ)⁻¹ * (1-4*a)⁻¹ ≠ ⊤ := by
    have h34 : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h34))
    finiteness
  obtain ⟨η, hη, H⟩ := referencePlanar_adapted_budget_threshold
    (ENNReal.ofReal (3*cS)) (ENNReal.ofReal (2+48/C.κ^4))
    (ENNReal.ofReal ((infraredScale D 0)^(-2 : ℝ)))
    ((B+2*B*(1-3/4 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal γ)⁻¹ * (1-4*a)⁻¹)
    (‖J‖ₑ * ‖cm*cp‖ₑ) (‖J^2‖ₑ * ‖cm*cp‖ₑ * (ENNReal.ofReal γ)⁻¹)
    (ENNReal.ofReal budget) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hf (by finiteness) (by finiteness) (ENNReal.ofReal_pos.mpr hb)
  refine ⟨η, hη, ?_⟩
  intro g hle
  obtain ⟨ht, hbudget⟩ := H ‖g‖ₑ hle
  constructor
  · simpa only [enorm_mul, mul_assoc] using ht
  · have he : ‖g * J^2 * (cm * cp)‖ₑ * (ENNReal.ofReal γ)⁻¹ =
        ‖g‖ₑ * (‖J^2‖ₑ * ‖cm*cp‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
      simp only [enorm_mul]
      ring
    rw [he]
    simp only [enorm_mul] at hbudget ⊢
    convert hbudget using 1 <;> ring

/-- At fixed compatible flow constants, the adapted endpoint inputs hold
throughout a sufficiently small disc of the physical coupling. -/
theorem referencePlanar_adaptedInputs_small_coupling [JetSamplingKernel] :
    ∃ cS c C₀ c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C₀ ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      2 * infraredScale D 0 ≤ 1 →
    ∀ (s Δ : ℝ), 0 < s → 0 < Δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants),
      C.κ ≤ c → 2 * C.κ * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (A : AdaptedInfraredCutoffData) (ch : Bool → ℂ), (∀ ω, ch ω ≠ 0) →
    ∀ budget : ℝ, 0 < budget → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ g : ℂ, ‖g‖ₑ ≤ η →
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      MeasureTheory.VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
    AdaptedIdentificationInputs D p C s Δ A ch g (fun f α =>
      ((((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
        (ch false * ch true) * (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) • W f α))
      W budget := by
  obtain ⟨cS, c, C₀, c₀, hcS, hc, hC₀, hc₀, H⟩ :=
    referencePlanar_adaptedInputs_of_width_margin
  refine ⟨cS, c, C₀, c₀, hcS, hc, hC₀, hc₀, ?_⟩
  intro D hD hd s Δ hs hΔ
  obtain ⟨κ, hκ, Hκ⟩ := H D hD hd s Δ hs hΔ
  refine ⟨κ, hκ, ?_⟩
  intro p C hCc hκs A ch hch budget hb
  obtain ⟨ε, hε, hsmall, hdegree⟩ := referencePlanar_adapted_degreeReserve D C c₀ C₀ ch
  obtain ⟨ρ, γ, B, hρ, hγ, hB, Hbound⟩ := Hκ ε hε hsmall
  let a := ENNReal.ofReal (2 * C.ρ * Real.sqrt (infraredScale D 0)) *
    ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt (infraredScale D 0) / 2)^4) * C₀) *
    max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ)
  let J : ℂ := ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
  obtain ⟨η, hη, Hη⟩ := referencePlanar_adapted_physical_budget_threshold D C cS γ B
    (a * ENNReal.ofReal ε) J (ch false) (ch true) budget hγ hB (by simpa [a, mul_assoc] using hdegree) hb
  refine ⟨η, hη, ?_⟩
  intro g hg
  obtain ⟨ht, hbudget⟩ := Hη g hg
  apply Hbound p C hCc hκs A ch g budget hch ht hdegree
  simpa only [J, a, mul_assoc] using hbudget

end TiltedIsing.Impl.RG
