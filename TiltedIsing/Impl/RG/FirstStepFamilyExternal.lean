-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import Mathlib.Tactic

/-! # External convolution gains for periodic cutoff families

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. Periodic external multipliers use the actual fixed-chart
Fourier kernels; their constants are chosen before the scale and member.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- Centering a momentum is unchanged by an integer torus period. -/
theorem firstStepFamily_centered_periodic (k : ℝ × ℝ) (m n : ℤ) :
    physicalTorusChartDifference (k+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ))) 0 =
      physicalTorusChartDifference k 0 := by
  have h (x : ℝ) (a : ℤ) :
      (x+2*Real.pi*(a:ℝ)+Real.pi)/(2*Real.pi) =
        (x+Real.pi)/(2*Real.pi)+(a:ℝ) := by
    field_simp
    ring
  ext <;> simp only [physicalTorusChartDifference, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero, sub_zero, h, Int.floor_add_intCast] <;>
    push_cast <;> ring

/-- The extension really is a multiplier on the momentum torus. -/
theorem firstStepFamilyPeriodicExternal_periodic (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (k : ℝ × ℝ) (m n : ℤ) :
    firstStepFamilyPeriodicExternal w ζ d (k+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ))) =
      firstStepFamilyPeriodicExternal w ζ d k := by
  unfold firstStepFamilyPeriodicExternal
  rw [firstStepFamily_centered_periodic]

/-- A torus support inclusion in the bare balls gives the exact external
plateau, including every period translate. This is a geometric helper. -/
theorem firstStepFamilyPeriodicExternal_plateau_of_support {ι : Type*}
    (w : LiquidHoneycombWeights) (X : ι → ℝ × ℝ → ℂ)
    {ζ : ℝ × ℝ → ℂ} (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    {d : ℝ} (hd : 0 < d) (hsep : 3*d < ‖liquidRootPlus w-liquidRootMinus w‖)
    (hball : ∀ y k, X y k ≠ 0 →
      ‖physicalTorusChartDifference k 0-liquidRootPlus w‖ ≤ d ∨
      ‖physicalTorusChartDifference k 0-liquidRootMinus w‖ ≤ d) :
    ∀ y k, X y k ≠ 0 → firstStepFamilyPeriodicExternal w ζ d k = 1 := by
  intro y k hk
  exact firstIntegrationExternalCutoffSymbol_one w hp hs d hd hsep _ (hball y k hk)

/-- The same constants bound the ordinary and symbol-multiplied external
kernels at every sufficiently small scale. The Fourier equalities identify
both as kernels of the actual periodic external multiplier. -/
theorem firstStepFamilyPeriodicExternal_norms (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      d < firstIntegrationBoundaryScale w/2 →
      ∃ a : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ j : Fin 2,
        (∀ x, firstIntegrationExternalKernel w ζ (2*d) j x =
          normalizedFourierInverse (fun k => (kasteleynSymbol w k)^(j:ℕ)*
            firstStepFamilyPeriodicExternal w ζ (2*d) k) x) ∧
        Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖firstIntegrationExternalKernel w ζ (2*d) j x‖) ∧
        firstIntegrationExternalWeightedL1 a
          (firstIntegrationExternalKernel w ζ (2*d) j) ≤ C*d^(j:ℕ) := by
  obtain ⟨C,b,hC,hb,hdata⟩ := firstExternalNode w hζ hs hp
  refine ⟨C,b,hC,hb,?_⟩
  intro d hd hdhalf hboundary
  let a := b*Real.sqrt d/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hreserve : a < b*Real.sqrt d/2 := by
    dsimp [a]
    have hh : 0 < b*Real.sqrt d := by positivity
    linarith
  have hab : a ≤ b := by
    have hh : Real.sqrt d ≤ 1 := (Real.sqrt_le_one).2 (by linarith)
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hh hb.le]
  refine ⟨a,ha,hab,?_⟩
  intro j
  obtain ⟨_,hsum,hmass⟩ := (hdata d hd hdhalf).2.2.2 j a hreserve
  exact ⟨firstStepFamily_periodicExternal_fourier w hs (by positivity)
    (by linarith) j,hsum,hmass⟩

/-- Numerical exterior control chosen solely from the original weights and
one fixed profile, before the scale or any moving family is supplied. -/
structure FirstStepFamilyExternalControl (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) where
  mass : ℝ
  exponent : ℝ
  mass_pos : 0 < mass
  exponent_pos : 0 < exponent
  bounds : ∀ d : ℝ, 0 < d → d ≤ 1/2 →
    d < firstIntegrationBoundaryScale w/2 →
    ∃ a : ℝ, 0 < a ∧ a ≤ exponent ∧ ∀ j : Fin 2,
      (∀ x, firstIntegrationExternalKernel w ζ (2*d) j x =
        normalizedFourierInverse (fun k => (kasteleynSymbol w k)^(j:ℕ)*
          firstStepFamilyPeriodicExternal w ζ (2*d) k) x) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w ζ (2*d) j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w ζ (2*d) j) ≤ mass*d^(j:ℕ)

/-- Select the scale-independent exterior constants once. -/
noncomputable def firstStepFamilyExternalControl (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) : FirstStepFamilyExternalControl w ζ := by
  let H := firstStepFamilyPeriodicExternal_norms w hζ hs hp
  let mass := Classical.choose H
  let exponent := Classical.choose (Classical.choose_spec H)
  have h := Classical.choose_spec (Classical.choose_spec H)
  exact ⟨mass,exponent,h.1,h.2.1,h.2.2⟩

end TiltedIsing.Impl.RG
