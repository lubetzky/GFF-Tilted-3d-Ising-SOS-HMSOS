-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner

/-! # Lower bounds on fixed plane masses from expanding periods -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Recover the full weighted mass as a lower bound on the limit inferior
of the period masses. The measure family may have infinite plane mass. -/
theorem nativeJetPlaneFamilyMass_le_liminf_canonicalPeriod
    {I : Type*} {m : ℕ} (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (κ ρ s r : ℝ) (hκ : 0 ≤ κ) (hr : 0 < r)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetPlaneFamilyMass f κ ρ s r dirs U ≤
      liminf (fun n : ℕ => nativeJetFamilyMassAt f (referencePlanar_side n / r) κ ρ s r dirs U)
        atTop := by
  classical
  let c (a : I) := ENNReal.ofReal (ρ^(f a) * (Real.sqrt s)^(f a) *
    s^(ordinaryJetOrder (dirs a) + m) / s^2)
  let term (n : ℕ) (a : I) :=
    c a * ∫⁻ x, referencePlanar_torusSteinerWeight n κ (r • x) ∂(U a).variation
  have hEq (n : ℕ) :
      nativeJetFamilyMassAt f (referencePlanar_side n / r) κ ρ s r dirs U = ∑' a, term n a := by
    have hT : r * (referencePlanar_side n / r) = referencePlanar_side n := mul_div_cancel₀ _ hr.ne'
    have hp : 0 < r * (referencePlanar_side n / r) := by rw [hT]; exact referencePlanar_side_pos n
    let : Fact (0 < r * (referencePlanar_side n / r)) := ⟨hp⟩
    simp only [nativeJetFamilyMassAt, dite_eq_left hp, nativeJetFamilyMass, nativeJetMass,
      hT, term, c, referencePlanar_torusSteinerWeight]
    rfl
  simp only [hEq]
  refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) (referencePlanar_tsum_liminf_le term)
  let := hSlots a
  have hPoint (x : (Fin (f a) ⊕ Fin m) → ℝ × ℝ) :
      Tendsto (fun n => referencePlanar_torusSteinerWeight n κ (r • x)) atTop
        (𝓝 (referencePlanar_steinerWeight κ (r • x))) := by
    let y := r • x
    obtain ⟨B, hB⟩ := exists_nat_ge (∑ i, ‖y i‖)
    have hy : y ∈ univ.pi (fun _ => Metric.closedBall (0 : ℝ × ℝ) (B : ℝ)) := by
      refine Set.mem_pi.mpr fun i _ => mem_closedBall_zero_iff.mpr ?_
      exact (Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ i)).trans hB
    apply tendsto_const_nhds.congr'
    filter_upwards [referencePlanar_steinerWeight_eventually_le (I := Fin (f a) ⊕ Fin m) κ hκ B]
      with n hn
    let : Fact (0 < referencePlanar_side n) := ⟨referencePlanar_side_pos n⟩
    exact (hn y hy).antisymm (referencePlanar_torusSteinerWeight_le_planar _ κ hκ y)
  change c a * (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U a).variation) ≤
    liminf (fun n => term n a) atTop
  rw [show (fun n => term n a) = fun n => c a *
    (∫⁻ x, referencePlanar_torusSteinerWeight n κ (r • x) ∂(U a).variation) from rfl,
    ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  simpa only [(hPoint _).liminf_eq] using
    (lintegral_liminf_le (μ := (U a).variation)
      (f := fun n x => referencePlanar_torusSteinerWeight n κ (r • x))
      (u := atTop) (fun n => by
        let : Fact (0 < referencePlanar_side n) := ⟨referencePlanar_side_pos n⟩
        exact (referenceUV_torusSteinerWeight_measurable (referencePlanar_side n) κ).comp
          (measurable_const_smul r)))

/-- The outgoing plane input difference inherits a torus Lipschitz
bound along a positive rescaling of the period. -/
theorem nativeJetPlaneFamilyMass_sub_le_of_scaled_period_comparison
    {I : Type*} {m : ℕ} (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (t κ ρ s r : ℝ) (ht : 0 < t) (hκ : 0 ≤ κ) (hr : 0 < r)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (X Y : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞)
    (hX : Tendsto (fun L => nativeJetFamilyMassAt f (t*L) κ ρ s r dirs (X L - U)) atTop (𝓝 0))
    (hY : Tendsto (fun L => nativeJetFamilyMassAt f (t*L) κ ρ s r dirs (Y L - V)) atTop (𝓝 0))
    (hB : ∀ᶠ L in atTop, nativeJetFamilyMassAt f (t*L) κ ρ s r dirs (X L - Y L) ≤ B) :
    nativeJetPlaneFamilyMass f κ ρ s r dirs (U - V) ≤ B := by
  let L (n : ℕ) := referencePlanar_side n / r / t
  have hL : Tendsto L atTop atTop := (referencePlanar_side_tendsto.atTop_div_const hr).atTop_div_const ht
  have hT (n : ℕ) : t * L n = referencePlanar_side n / r := mul_div_cancel₀ _ ht.ne'
  let N (n : ℕ) := nativeJetFamilyMassAt (m := m) f (t * L n) κ ρ s r dirs
  have hlim := ((hX.comp hL).add (tendsto_const_nhds (x := B))).add (hY.comp hL)
  simp only [zero_add, add_zero] at hlim
  have hUpper : ∀ᶠ n in atTop, N n (U - V) ≤ (N n (X (L n) - U) + B) + N n (Y (L n) - V) := by
    filter_upwards [hL.eventually hB] with n hn
    have hp : 0 < r * (t * L n) := by rw [hT, mul_div_cancel₀ _ hr.ne']; exact referencePlanar_side_pos n
    let : Fact (0 < r * (t * L n)) := ⟨hp⟩
    have h₁ := nativeJetFamilyMass_sub_le f (t * L n) κ ρ s r dirs U (X (L n)) V
    have h₂ := nativeJetFamilyMass_sub_le f (t * L n) κ ρ s r dirs (X (L n)) (Y (L n)) V
    have hs : nativeJetFamilyMass f (t * L n) κ ρ s r dirs (U - X (L n)) =
        nativeJetFamilyMass f (t * L n) κ ρ s r dirs (X (L n) - U) := by
      unfold nativeJetFamilyMass nativeJetMass
      refine tsum_congr fun a => ?_
      simp only [Pi.sub_apply]
      rw [← neg_sub (X (L n) a) (U a), VectorMeasure.variation_neg]
    simp only [N, nativeJetFamilyMassAt, dite_eq_left hp] at hn ⊢
    rw [add_assoc]
    exact h₁.trans (add_le_add hs.le (h₂.trans (add_le_add hn le_rfl)))
  have hLow := nativeJetPlaneFamilyMass_le_liminf_canonicalPeriod f hSlots κ ρ s r hκ hr dirs (U - V)
  simp only [← hT] at hLow
  exact hLow.trans ((liminf_le_liminf hUpper (by isBoundedDefault) (by isBoundedDefault)).trans_eq
    hlim.liminf_eq)

end TiltedIsing.Impl.Reference.Packet7R1
