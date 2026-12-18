-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointBridge
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedCouplingThreshold
import Mathlib.Tactic

/-! # The physical endpoint budget at fixed initial scale -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- At the prescribed initial scale and width, the ultraviolet limit of
the physical series has the specified arbitrarily small mark budget.
The decay ceiling is chosen before the flow constants and the coupling disc
is chosen after the desired budget. -/
theorem referencePlanar_p115_weightedEndpoint_smallCoupling
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff) :
    ∃ b : ℝ, 0 < b ∧ ∀ (C : JetFlowConstants), C.κ ≤ b →
    ∀ budget : ℝ, 0 < budget → ∃ η : ℝ≥0∞, 0 < η ∧
    ∀ g : ℂ, ‖g / ((|LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)‖ₑ ≤ η →
    ∃ ν, ReferencePlanarP115Endpoint D g ν ∧
      (referencePlanar_p115_initialMark D ν).IsIrrelevant ∧
      (referencePlanar_p115_initialMark D ν).normAt C.κ C.ρ (infraredScale D.shell 0) ≤
        ENNReal.ofReal budget := by
  let s := infraredScale D.shell 0
  let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
  let J : ℂ := ((s^2 / Δ : ℝ) : ℂ)
  let ch := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * J
  let e := referencePlanar_p115_positionInverse D
  let L := max 1 ‖e.toContinuousLinearMap‖
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hΔ : 0 < Δ := abs_pos.mpr (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero
  have hL : 1 ≤ L := le_max_left _ _
  have hsqrtS : 0 < √s := Real.sqrt_pos.2 hs
  have hsqrtL : 0 < √L := Real.sqrt_pos.2 (zero_lt_one.trans_le hL)
  let w := s / Real.sqrt Δ
  have hw : 0 < w := div_pos hs (Real.sqrt_pos.2 hΔ)
  obtain ⟨cS, c, C₀, c₀, _, hc, _, hc₀, HM⟩ :=
    referencePlanar_p115_initialMark_bound_of_variation D
  obtain ⟨κ', hκ', HW⟩ := referencePlanar_widthEndpoint_jointBounds_fixedExponent w hw
  let κ := min (c₀ * √s / 4) (κ' / √L)
  have hκ : 0 < κ := lt_min (by positivity) (div_pos hκ' hsqrtL)
  have hκL : √L * κ ≤ κ' := by
    rw [mul_comm]
    exact (le_div_iff₀ hsqrtL).mp (min_le_right _ _)
  let b := min c (κ / √s)
  refine ⟨b, lt_min hc (div_pos hκ hsqrtS), ?_⟩
  intro C hCb budget hb
  have hCκ : C.κ * √s ≤ κ := (le_div_iff₀ hsqrtS).mp (hCb.trans (min_le_right _ _))
  let a := ENNReal.ofReal (2 * C.ρ * √s) *
    ENNReal.ofReal ((2 + 48 / (c₀ * √s / 2)^4) * C₀)
  let m := max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ)
  have ham : a*m ≠ ⊤ := by dsimp [a, m]; finiteness
  obtain ⟨ε, hε, hsmall, ha⟩ := referencePlanar_degreeReserve_exists (a*m) ham
  obtain ⟨ρ, γ, B, hρ, hγ, hB, habs, hdiff⟩ := HW ε hε hsmall
  let Γ := ENNReal.ofReal γ
  have hΓ : Γ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hγ)
  have hΓt : Γ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hiΓ : Γ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hΓ
  let A := B+2*B*(1-3/4 : ℝ≥0∞)⁻¹
  let R := (1-4*(a*m)*ENNReal.ofReal ε)⁻¹
  have hA : A ≠ ⊤ := by
    have hgap : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hi : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr
      (ne_of_gt (tsub_pos_of_lt hgap))
    dsimp [A]
    finiteness
  have hR : R ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt ha))
  let P := ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/C.κ^4) *
    (ENNReal.ofReal (s^(-2 : ℝ)) * (ENNReal.ofReal (L^2) * (‖J‖ₑ * (A*Γ⁻¹*R)))))
  have hP : P ≠ ⊤ := by dsimp only [P]; finiteness
  obtain ⟨η, hη, Hη⟩ := referencePlanar_adapted_couplingReserve P Γ⁻¹
    (ENNReal.ofReal budget) hP hiΓ (ENNReal.ofReal_pos.mpr hb)
  refine ⟨η, hη, ?_⟩
  intro g hg
  let t := g / (Δ : ℂ)
  obtain ⟨ht, hbudget⟩ := Hη ‖t‖ₑ hg
  let hu (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (N : ℕ) :
      (∑' n, (t^n • referencePlanar_widthCoefficient (r := n+1) w
        Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
    rw [← referencePlanar_firstSlot_eq f hf.1]
    exact referencePlanar_widthSeries_of_jointBound w κ' ε ρ hw hκ'.le hε hsmall
      Γ B hΓ hΓt hB N (habs N) f hf α t ht
  obtain ⟨W, hW⟩ := referencePlanar_widthFrame_endpoint_all_of_jointBounds w κ' ε ρ
    hw hκ'.le hε hρ hsmall Γ B hΓ hΓt hB habs hdiff t ht
  let U := referencePlanar_retainedEndpoint W
  let ν := fun f α => referencePlanar_p115_frameScale D g α • U f α
  have hsupport := referencePlanar_widthFrame_converted_support_of_jointBounds w κ' ε ρ
    hw hκ'.le hε hρ hsmall Γ B hΓ hΓt hB habs hdiff t ht W hu hW
  have hU (n : ℕ) α : referenceTorus_uvLimitMarkMeasure U n α =
      referenceTorus_uvLimitMarkMeasure W n α := by
    unfold referenceTorus_uvLimitMarkMeasure
    split_ifs with h
    · simp [U, referencePlanar_retainedEndpoint, h]
    · rfl
  have hp := referencePlanar_adaptedMark_support_of_converted_frame U
    (fun _ α => referencePlanar_p115_frameScale D g α)
    (fun n α => by rw [hU]; exact hsupport n α)
  have hz : ∀ α, ν 0 α = 0 := by simp [ν, U, referencePlanar_retainedEndpoint]
  obtain ⟨hi, hn⟩ := HM e L hL (le_max_right _ _) κ κ' C.κ C.ρ hκ.le hκL
    (min_le_left _ _) C.κ_pos (hCb.trans (min_le_left _ _)) (by linarith [C.rho_ge_one])
    hCκ ν hz hp
  refine ⟨fun f α => (ν f α).map (fun x => e ∘ x),
    referencePlanar_p115_endpoint_of_frameLimit D hχ g W hu hW, hi, ?_⟩
  have hsum : (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ' x ∂(ν f α).variation) ≤
      ‖J‖ₑ * (A * (‖t‖ₑ*Γ⁻¹) * (1-‖t‖ₑ*Γ⁻¹)⁻¹ * R) := by
    by_cases ht0 : t = 0
    · have hν (f : ℕ) (α : Fin f → Bool × Bool) : ν f α = 0 := by
        change ((J*t*(∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) : ℂ) • U f α = 0
        simp [ht0]
      simp [hν]
    have hh := referencePlanar_widthFrame_weighted_of_jointBounds w κ' ε ρ hw hκ'.le
      hε hρ hsmall Γ B hΓ hΓt hB habs hdiff t ht0 ht (a*m) ha W hW
    have hfactor (f : ℕ) (α : Fin f → Bool × Bool) :
        ‖referencePlanar_p115_frameScale D g α‖ₑ ≤ ‖J*t‖ₑ * m^f := by
      change ‖J*t*(∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹‖ₑ ≤ _
      rw [enorm_mul, ← Finset.prod_inv_distrib]
      apply mul_le_mul' le_rfl
      simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.coe_finset_prod]
      have hpow : (∏ _ : Fin f, m) = m^f := by simp
      rw [← hpow]
      apply Finset.prod_le_prod'
      intro i _
      change ‖(if (α i).2 then ch (α i).1 else 1)⁻¹‖ₑ ≤ m
      split
      · cases (α i).1
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      · simpa only [inv_one, enorm_one] using (le_max_left (1 : ℝ≥0∞) _ : 1 ≤ m)
    have H' := referencePlanar_adapted_weightedDegree_bound_of_frame κ' a ‖J*t‖ₑ m
      _ U (fun _ α => referencePlanar_p115_frameScale D g α) hfactor hh
    refine H'.trans_eq ?_
    have hcanc : ‖t‖ₑ * ‖t⁻¹‖ₑ = 1 := by
      rw [mul_comm, enorm_inv ht0]
      exact ENNReal.inv_mul_cancel (enorm_ne_zero.mpr ht0) enorm_ne_top
    change ‖J*t‖ₑ * (‖t⁻¹‖ₑ * (A * (‖t‖ₑ*Γ⁻¹) * (1-‖t‖ₑ*Γ⁻¹)⁻¹ * R)) = _
    rw [enorm_mul]
    calc
      _ = (‖t‖ₑ * ‖t⁻¹‖ₑ) *
        (‖J‖ₑ * (A * (‖t‖ₑ*Γ⁻¹) * (1-‖t‖ₑ*Γ⁻¹)⁻¹ * R)) := by ac_rfl
      _ = _ := by rw [hcanc, one_mul]
  refine hn.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl hsum)))).trans ?_)
  calc
    _ = P * ‖t‖ₑ * (1-‖t‖ₑ*Γ⁻¹)⁻¹ := by dsimp only [P]; ac_rfl
    _ ≤ _ := hbudget

end TiltedIsing.Impl.RG
