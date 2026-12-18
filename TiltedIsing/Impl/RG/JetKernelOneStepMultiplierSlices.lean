-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
public import TiltedIsing.Impl.RG.JetKernelShellRealization
import Mathlib.Tactic

/-!
# Simultaneous low jets of a normalized multiplier

Each contracted pair has a black and a white
Fourier factor. Freezing either leg puts that factor, including its
translation phase, in a single spectral density for the other leg.
-/

public section
open Classical MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Real coordinates of a lattice site in the complex momentum pairing. -/
@[expose] def jetShellSite (x : ℤ × ℤ) : ℂ := ⟨(x.1 : ℝ), (x.2 : ℝ)⟩

/-- The signed plane wave of one leg. -/
@[expose] noncomputable def jetShellPhase (α : Fin 4) (q x : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ))

/-- The inverse-transform density, including the Fourier normalization and
an optional scalar field normalization. -/
@[expose] noncomputable def jetShellInverseDensity
    (c : ℂ) (f : ℝ × ℝ → ℂ) (q : ℂ) : ℂ :=
  c * (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * f (q.re, q.im)

/-- The sampled normalized shell with a signed Fourier derivative on
each leg, in black/white order. -/
@[expose] noncomputable def jetShellMultiplierJets
    (f : Fin 2 → ℂ → ℂ) (m m' : JetMultiIndex) (w : Fin 2) (x : ℤ × ℤ) : ℂ :=
  ∫ q : ℂ, jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
    (jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
      jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q)

/-- Two leg phases give the shell phase at the relative position. -/
theorem jetShellPhase_black_white (w : Fin 2) (q : ℂ) (x y : ℤ × ℤ) :
    jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
      jetShellPhase (jetWhiteLabel w) q (jetShellSite y) =
    jetShellPhase (jetBlackLabel w) q (jetShellSite (x - y)) := by
  have hsite : jetShellSite (x - y) = jetShellSite x - jetShellSite y := by
    apply Complex.ext <;> simp [jetShellSite]
  rw [hsite]
  simp only [jetShellPhase, ← Complex.exp_add, inner_sub_right]
  congr 1
  fin_cases w <;> simp [jetBlackLabel, jetWhiteLabel, jetLabelSign] <;> ring

/-- Fix one leg by inserting its derivative and its phase in the density. -/
@[expose] noncomputable def jetShellSliceDensity (f : Fin 2 → ℂ → ℂ)
    (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) (q : ℂ) : ℂ :=
  if α.val % 2 ≠ β.val % 2 ∧ infraredLabelFlavor α = infraredLabelFlavor β then
    jetShellPhase β q (jetShellSite y) *
      jetLegMultiplier β m' (q.re, q.im) * f (infraredLabelFlavor α) q
  else 0

/-- The normalized multiplier slice realizes the pairing in either orientation. -/
private theorem multiplier_pairing_low_value
    (R : ℝ) (S : Set ℂ) (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (f : Fin 2 → ℂ → ℂ) (hf : ∀ w, IntegrableOn (f w) S)
    (hsupp : ∀ w q, f w q ≠ 0 → q ∈ S)
    (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) :
    ∃ φ : JetLowFunction R α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ), (φ.jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)) ∧ φ.spectralMeasure = volume.restrict S := by
  let d := jetShellSliceDensity f α β m' y
  have hd : IntegrableOn d S := by
    unfold d jetShellSliceDensity
    split_ifs
    · let J (q : ℂ) := jetShellPhase β q (jetShellSite y) *
          jetLegMultiplier β m' (q.re, q.im)
      have hJ : Continuous J := by
        simp only [J, jetShellPhase, jetLegMultiplier, Fin.prod_univ_two]
        simp [jetMomentumCoordinate]
        fun_prop
      obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hJ.continuousOn
      exact (hf (infraredLabelFlavor α)).bdd_mul hJ.aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem (μ := volume) hS.measurableSet] with q hq
          exact hC q hq)
    · exact integrable_zero _ _ _
  have hdS (q : ℂ) (hq : d q ≠ 0) : q ∈ S := by
    apply hsupp (infraredLabelFlavor α) q
    intro hz
    exact hq (by simp [d, jetShellSliceDensity, hz])
  let φ : JetLowFunction R α :=
    { spectralMeasure := volume.restrict S
      finite := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
      density := d
      density_integrable := hd
      support := by
        filter_upwards [ae_restrict_mem hS.measurableSet] with q hq
        exact hSR q hq }
  have hjet (m : JetMultiIndex) (x : ℤ × ℤ) :
      (φ.jet m).value (jetShellSite x) =
        ∫ q : ℂ, jetShellPhase α q (jetShellSite x) *
          (jetLegMultiplier α m (q.re, q.im) * d q) := by
    rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum φ m).1]
    simp_rw [(jetKernelOneStep_jet_spectrum φ m).2]
    change (∫ q in S, _) = _
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have hz : d q = 0 := by
      by_contra hn
      exact hq (hdS q hn)
    change jetShellPhase α q (jetShellSite x) *
      (jetLegMultiplier α m (q.re, q.im) * d q) = 0
    rw [hz, mul_zero, mul_zero]
  have hv (m : JetMultiIndex) (x : ℤ × ℤ) :
      (φ.jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x) := by
    rw [hjet]
    fin_cases α <;> fin_cases β <;>
      simp [d, jetShellSliceDensity, jetKernelOneStepShellPairing, infraredLabelFlavor]
    all_goals
      unfold jetShellMultiplierJets
      apply integral_congr_ae
      filter_upwards with q
    · rw [← jetShellPhase_black_white (0 : Fin 2) q x y]
      simp only [show jetBlackLabel (0 : Fin 2) = 0 by decide,
        show jetWhiteLabel (0 : Fin 2) = 1 by decide,
        show jetBlackLabel (1 : Fin 2) = 2 by decide,
        show jetWhiteLabel (1 : Fin 2) = 3 by decide]
      ring
    · rw [← jetShellPhase_black_white (0 : Fin 2) q y x]
      simp only [show jetBlackLabel (0 : Fin 2) = 0 by decide,
        show jetWhiteLabel (0 : Fin 2) = 1 by decide,
        show jetBlackLabel (1 : Fin 2) = 2 by decide,
        show jetWhiteLabel (1 : Fin 2) = 3 by decide]
      ring
    · rw [← jetShellPhase_black_white (1 : Fin 2) q x y]
      simp only [show jetBlackLabel (0 : Fin 2) = 0 by decide,
        show jetWhiteLabel (0 : Fin 2) = 1 by decide,
        show jetBlackLabel (1 : Fin 2) = 2 by decide,
        show jetWhiteLabel (1 : Fin 2) = 3 by decide]
      ring
    · rw [← jetShellPhase_black_white (1 : Fin 2) q y x]
      simp only [show jetBlackLabel (0 : Fin 2) = 0 by decide,
        show jetWhiteLabel (0 : Fin 2) = 1 by decide,
        show jetBlackLabel (1 : Fin 2) = 2 by decide,
        show jetWhiteLabel (1 : Fin 2) = 3 by decide]
      ring
  exact ⟨φ, hv, rfl⟩

/-- A supported shell density supplies a single low function for all jet
indices. The unweighted lattice sums are the part of (G1) used here. -/
theorem jetKernelOneStep_multiplier_pairing_low_on_compact
    (R : ℝ) (S : Set ℂ) (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (f : Fin 2 → ℂ → ℂ) (hf : ∀ w, IntegrableOn (f w) S)
    (hsupp : ∀ w q, f w q ≠ 0 → q ∈ S)
    (hG1 : ∀ (m m' : JetMultiIndex) (w : Fin 2),
      Summable (fun x => ‖jetShellMultiplierJets f m m' w x‖))
    (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) :
    ∃ φ : JetLowFunction R α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ), (φ.jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)) ∧
      (∀ m : JetMultiIndex, Summable (fun x => ‖(φ.jet m).value (jetShellSite x)‖)) ∧ φ.spectralMeasure = volume.restrict S := by
  obtain ⟨φ, hv, hμ⟩ := multiplier_pairing_low_value R S hS hSR f hf hsupp α β m' y
  refine ⟨φ, hv, fun m => ?_, hμ⟩
  have hp (u v : JetMultiIndex) (w : Fin 2) :
      Summable (fun x => ‖jetShellMultiplierJets f u v w (x - y)‖) := by
    have hh := (hG1 u v w).comp_injective (Equiv.addRight (-y)).injective
    change Summable (fun x => ‖jetShellMultiplierJets f u v w (x + -y)‖) at hh
    simpa only [sub_eq_add_neg] using hh
  have hn (u v : JetMultiIndex) (w : Fin 2) :
      Summable (fun x => ‖jetShellMultiplierJets f u v w (y - x)‖) := by
    have hh := (hG1 u v w).comp_injective
      (((Equiv.neg (ℤ × ℤ)).trans (Equiv.addRight y)).injective)
    change Summable (fun x => ‖jetShellMultiplierJets f u v w (-x + y)‖) at hh
    simpa only [sub_eq_add_neg, add_comm] using hh
  simp_rw [hv]
  by_cases ha : α.val % 2 = 0
  · simp only [if_pos ha, jetKernelOneStepShellPairing]
    by_cases hc : α.val % 2 = 0 ∧ β.val % 2 = 1 ∧
        infraredLabelFlavor α = infraredLabelFlavor β
    · simpa only [ite_eq_left hc] using hp m m' (infraredLabelFlavor α)
    · simp only [ite_eq_right hc, norm_zero, summable_zero]
  · simp only [if_neg ha, jetKernelOneStepShellPairing]
    by_cases hc : β.val % 2 = 0 ∧ α.val % 2 = 1 ∧
        infraredLabelFlavor β = infraredLabelFlavor α
    · simpa only [ite_eq_left hc] using hn m' m (infraredLabelFlavor β)
    · simp only [ite_eq_right hc, norm_zero, summable_zero]

/-- In the Euclidean ball, integrability and G1–G3 suffice for the
one-function realization at all derivative orders. -/
theorem jetKernelOneStep_multiplier_pairing_low_of_integrable
    (R : ℝ) (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ w, IntegrableOn (f w) (Metric.closedBall 0 R))
    (hsupp : ∀ w q, f w q ≠ 0 → ‖q‖ ≤ R)
    (hG1 : ∀ (m m' : JetMultiIndex) (w : Fin 2),
      Summable (fun x => ‖jetShellMultiplierJets f m m' w x‖))
    (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) :
    ∃ φ : JetLowFunction R α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ), (φ.jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)) ∧
      (∀ m : JetMultiIndex, Summable (fun x => ‖(φ.jet m).value (jetShellSite x)‖)) := by
  obtain ⟨φ, hp, hm, _⟩ := jetKernelOneStep_multiplier_pairing_low_on_compact R
    (Metric.closedBall 0 R) (isCompact_closedBall _ _) (fun _ h => by simpa using h)
    f hf (fun w q h => by simpa using hsupp w q h) hG1 α β m' y
  exact ⟨φ, hp, hm⟩

/-- Smooth source multipliers in particular satisfy the integrability
required by the supported density realization. -/
theorem jetKernelOneStep_multiplier_pairing_low
    (R : ℝ) (f : Fin 2 → ℂ → ℂ) (hf : ∀ w, Continuous (f w))
    (hsupp : ∀ w q, f w q ≠ 0 → ‖q‖ ≤ R)
    (hG1 : ∀ (m m' : JetMultiIndex) (w : Fin 2),
      Summable (fun x => ‖jetShellMultiplierJets f m m' w x‖))
    (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) :
    ∃ φ : JetLowFunction R α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ), (φ.jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)) ∧
      (∀ m : JetMultiIndex, Summable (fun x => ‖(φ.jet m).value (jetShellSite x)‖)) :=
  jetKernelOneStep_multiplier_pairing_low_of_integrable R f
    (fun w => (hf w).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hsupp hG1 α β m' y

end TiltedIsing.Impl.RG
