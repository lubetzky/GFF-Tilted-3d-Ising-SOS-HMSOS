-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorProjectedVacuum
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetCarry
import Mathlib.Tactic

/-! # The vacuum bound from the same rooted diameter norm -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem taylorJetExpWeight_one_eq {D : Type*} (S : Finset D) :
    rootedTreeExpWeight 1 S = ENNReal.ofReal (Real.exp 1 ^ S.card) := by
  rw [rootedTreeExpWeight, one_mul, ← ENNReal.ofReal_natCast, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity), EReal.exp_coe, ← Real.exp_nat_mul, mul_one]

private theorem taylorJetDiameterWeight_one_le (L : ℝ) (N J : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (S : Finset (Fin (2 * taylorJetDim N))) :
    1 ≤ taylorJetDiameterWeight L N J κ S := by
  rw [taylorJetDiameterWeight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

private theorem valence_min_one_le (γ : ℝ) : 1 ≤ (1 + max 1 γ) * Real.exp 1 :=
  one_le_mul_of_one_le_of_one_le (by linarith [le_max_left (1 : ℝ) γ])
    (Real.one_le_exp (by norm_num))

private theorem expWeight_mass_le_of_diameter (L : ℝ) (N J : ℕ) {κ γ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : (1 + max 1 γ) * Real.exp 1 ≤ ρ)
    (Y : Algebra (taylorJetDim N)) (ε : ℝ)
    (hsmall : ∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ Y g ≤ ENNReal.ofReal (ε * (L / N)^2)) :
    ∀ g, (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr
        (siteScaleBy (taylorJetGeneratorScale N J) Y) S.1‖ * (1 + max 1 γ)^S.1.card) *
        rootedTreeExpWeight 1 S.1) ≤ ENNReal.ofReal (ε * ((L / N) / 2^J)^2) := by
  classical
  intro g
  let s := ((2 : ℝ)^J)⁻¹
  let W := siteScaleBy (taylorJetGeneratorScale N J) Y
  let w (S : Finset (Fin (2 * taylorJetDim N))) :=
    ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S‖ * ρ^S.card) *
      taylorJetDiameterWeight L N J κ S
  have hs : 0 < s := by dsimp [s]; positivity
  have hf : taylorJetDiameterPhysicalActivity L N J κ ρ Y g =
      ENNReal.ofReal (s^2)⁻¹ * ∑ S ∈ Finset.univ.filter (fun S => g ∈ S), w S := by
    unfold taylorJetDiameterPhysicalActivity
    rw [rootedJetActivity_eq_scaled hs]
    congr 1
    apply Finset.sum_congr rfl
    intro S _
    dsimp only [w]
    rw [ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
    rfl
  have hW : (∑ S ∈ Finset.univ.filter (fun S => g ∈ S), w S) ≤
      ENNReal.ofReal (ε * ((L / N) / 2^J)^2) := by
    have hh := mul_le_mul' (le_refl (ENNReal.ofReal (s^2))) (hsmall g)
    rw [hf, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg s),
      mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (sq_nonneg s)] at hh
    convert hh using 1
    dsimp [s]
    ring
  rw [tsum_fintype]
  refine le_trans ?_ hW
  rw [Finset.sum_subtype (p := fun S : Finset (Fin (2 * taylorJetDim N)) => g ∈ S)
    (Finset.univ.filter (fun S => g ∈ S)) (by simp) w]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [taylorJetExpWeight_one_eq, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow]
  refine (?_ : _ ≤ ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * ρ^S.1.card)).trans ?_
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hρ _) (norm_nonneg _))
  · exact le_mul_of_one_le_right' (taylorJetDiameterWeight_one_le L N J hκ S.1)

/-- Large valence base pays the exponential valence from the connected
vacuum bound. The smallness threshold is chosen before all shell indices. -/
theorem pureLocal_vacuum_ne_zero_of_diameterActivity (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ ρmin ε : ℝ, 1 ≤ ρmin ∧ 0 < ε ∧ ∀ ρ ≥ ρmin, ∀ κ ≥ 0,
      ∀ (t : ℝ) (J : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ‖P.pureLocalScalarRatio c0 t J‖ ≤ 1 / 2 →
      scalarPart (P.pureLocalPotential c0 t J L) = 0 →
      ∀ Y : Algebra (taylorJetDim N),
        restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
          restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
            (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
              (taylorJetProbe c0 L N true)) Y) →
        (monomialBasis (taylorJetDim N)).repr Y ∅ = 0 →
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card) →
        (∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ Y g ≤ ENNReal.ofReal (ε * (L / N)^2)) →
        scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 ∧
        scalarPart (P.pureLocalPotential c0 t (J + 1) L) = 0 := by
  obtain ⟨γ, ε, hε, hvac⟩ := P.pureLocal_vacuum_ne_zero_of_projectedTaylorActivity c0 hc
  let ρmin := (1 + max 1 γ) * Real.exp 1
  refine ⟨ρmin, ε, valence_min_one_le γ, hε, ?_⟩
  intro ρ hρ κ hκ t J L hL N hN hm hz hV Y hrep hY0 hYe hsmall
  apply hvac t J hL hN hm hz hV Y hrep hY0 hYe
  exact expWeight_mass_le_of_diameter L N J hκ hρ Y ε hsmall

/-- The small rooted physical activity implies absolute convergence of
every coordinate of the complete one-shell connected series. -/
theorem summable_taylorJet_log_of_diameterActivity (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ ρmin ε : ℝ, 1 ≤ ρmin ∧ 0 < ε ∧ ∀ ρ ≥ ρmin, ∀ κ ≥ 0,
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ J : ℕ, ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ Y : Algebra (taylorJetDim N),
        (monomialBasis (taylorJetDim N)).repr Y ∅ = 0 →
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card) →
        (∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ Y g ≤ ENNReal.ofReal (ε * (L / N)^2)) →
        ∀ S, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord S
          (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false)
            (taylorJetProbe c0 L N true) (P.shellCovariance c0 L J z)) Y n)‖ := by
  obtain ⟨γ, ε, hε, hSum⟩ := P.summable_taylorJet_log_of_rootedActivity c0 hc
  let ρmin := (1 + max 1 γ) * Real.exp 1
  refine ⟨ρmin, ε, valence_min_one_le γ, hε, ?_⟩
  intro ρ hρ κ hκ z hz J L hL N hN hm Y hY0 hYe hsmall
  exact hSum z hz J hL hN hm Y hY0 hYe (expWeight_mass_le_of_diameter L N J hκ hρ Y ε hsmall)

end TiltedIsing.Impl.Reference.GMT20Parameters
