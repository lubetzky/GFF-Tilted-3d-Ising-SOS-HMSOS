-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityStep
import Mathlib.Tactic

/-! # The trimmed first-order carry and connected tail -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem siteLogSum_eq_first_add_tail {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (Y : Algebra d) (hs : ∀ S, Summable fun n =>
      (monomialBasis d).coord S (siteLogCoefficient C Y n)) :
    siteLogSum C Y = siteLogCoefficient C Y 1 +
      basisTsum (monomialBasis d) (fun n => siteLogCoefficient C Y (n+2)) := by
  apply (monomialBasis d).ext_elem
  intro S
  change (monomialBasis d).coord S (siteLogSum C Y) = (monomialBasis d).coord S
    (siteLogCoefficient C Y 1 + basisTsum (monomialBasis d) (fun n => siteLogCoefficient C Y (n+2)))
  simp only [siteLogSum, map_add, coord_basisTsum]
  let f (n : ℕ) := (monomialBasis d).coord S (siteLogCoefficient C Y n)
  change (∑' n, f n) = f 1 + ∑' n, f (n+2)
  have h1 : Summable fun n => f (n+1) := (summable_nat_add_iff 1).mpr (hs S)
  rw [tsum_eq_zero_add' (f := f) h1]
  have h : Summable fun n => f (n+2) := (summable_nat_add_iff 2).mpr (hs S)
  rw [show f 0 = 0 by simp [f, siteLogCoefficient_zero], zero_add,
    tsum_eq_zero_add' (f := fun n => f (n+1)) (by simpa [Nat.add_assoc] using h)]

/-- On the prescribed quartic coupling history the order-one local
quartic disappears from the trimmed whole connected series. -/
theorem taylorTrimLinear_siteLogSum_eq_carry_add_tail_of_summable (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z u : ℂ)
    (V : Algebra (taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let Y := V + u • taylorJetQuartic N
    (∀ S, Summable fun n => (monomialBasis (taylorJetDim N)).coord S (siteLogCoefficient C Y n)) →
    taylorTrimLinear c0 L k false (siteLogSum C Y) =
      taylorTrimLinear c0 L k false
        (V + (siteLogCoefficient C Y 1 - Y +
          basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2)))) := by
  dsimp only
  intro hs
  rw [siteLogSum_eq_first_add_tail _ _ hs]
  simp only [map_add, map_sub, map_smul, taylorTrimLinear_taylorJetQuartic_eq_zero, smul_zero, add_zero]
  abel

/-- At first order the prescribed quartic contributes no contracted
term. Only the incoming remainder needs the covariance dilation. -/
theorem siteLogCoefficient_one_sub_taylorJetQuartic (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (z u : ℂ) (V : Algebra (taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let Y := V + u • taylorJetQuartic N
    siteLogCoefficient C Y 1 - Y = siteLogCoefficient C V 1 - V := by
  dsimp only
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  have hlin (F G : Algebra (taylorJetDim N)) :
      siteLogCoefficient C (F + u • G) 1 =
        siteLogCoefficient C F 1 + u • siteLogCoefficient C G 1 := by
    simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  change siteLogCoefficient C (V + u • taylorJetQuartic N) 1 - (V + u • taylorJetQuartic N) = _
  rw [hlin, P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN k z]
  abel

/-- Diagonal field scaling transports a complete higher-order tail
without altering the order index or the scalar normalization. -/
theorem siteScaleBy_taylorLogTail (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ)
    (z : ℂ) (Y : Algebra (taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let f := taylorJetGeneratorScale N k
    siteScaleBy f (basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2))) =
      basisTsum (monomialBasis (taylorJetDim N)) (fun n =>
        siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z) (siteScaleBy f Y) (n+2)) := by
  dsimp only
  apply (monomialBasis (taylorJetDim N)).ext_elem
  intro S
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]
  simp only [coord_siteScaleBy, coord_basisTsum, P.siteLogCoefficient_normalizedTaylorJet c0]
  rw [tsum_mul_left]

private theorem pinnedWeightedActivity_eq_tsum {d : ℕ} (ρ : ℝ)
    (sw : Finset (Fin (2 * d)) → ℝ≥0∞) (W : Algebra d) (g : Fin (2 * d)) :
    pinnedWeightedActivity ρ sw W g =
      ∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
        ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * ρ^S.1.card) * sw S.1 := by
  classical
  let f (S : Finset (Fin (2 * d))) := ENNReal.ofReal (‖(monomialBasis d).repr W S‖ * ρ^S.card) * sw S
  rw [tsum_fintype, ← Finset.sum_subtype (p := fun S : Finset (Fin (2 * d)) => g ∈ S)
    (Finset.univ.filter (fun S => g ∈ S)) (by simp) f, Finset.sum_filter]
  unfold pinnedWeightedActivity
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : g ∈ S <;> simp [h, f, Module.Basis.coord_apply]

/-- The physical activity and the normalized rooted bound use the
same coefficient norm, with the corresponding cell areas. -/
theorem taylorJetWeightedRootedBound_iff_diameterActivity (L : ℝ) (N k : ℕ) (κ ρ : ℝ)
    (Y : Algebra (taylorJetDim N)) (δ : ℝ) :
    TaylorJetWeightedRootedBound L N k ρ (taylorJetDiameterWeight L N k κ)
      (siteScaleBy (taylorJetGeneratorScale N k) Y) δ ↔
        ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (δ * (L/N)^2) := by
  let s := ((2 : ℝ)^k)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have harea : s^2 * (δ * (L/N)^2) = δ * ((L / N) / 2^k)^2 := by
    dsimp [s]
    rw [div_eq_mul_inv (L / N)]
    ring
  unfold TaylorJetWeightedRootedBound
  simp only [taylorJetDiameterPhysicalActivity_eq_pinned,
    pinnedWeightedActivity_eq_tsum]
  constructor
  · intro h g
    have hh := mul_le_mul' (le_refl (ENNReal.ofReal (s^2)⁻¹)) (h g)
    rw [← harea, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg s)),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul] at hh
    exact hh
  · intro h g
    have hh := mul_le_mul' (le_refl (ENNReal.ofReal (s^2))) (h g)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg s), mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (sq_nonneg s), harea] at hh
    exact hh

/-- The physical higher-order connected tail is bounded quadratically
with constants common to all steps. -/
theorem taylorJetDiameterPhysicalActivity_tail_le_of_small (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 1 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ k : ℕ, ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ Y : Algebra (taylorJetDim N),
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card) →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (δ * (L/N)^2)) →
        ∀ g,
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          let T := basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2))
          taylorJetDiameterPhysicalActivity L N k κ (7 * ρ/8) T g ≤
            ENNReal.ofReal (K * δ^2 * (L/N)^2) := by
  obtain ⟨κmax, ρmin, hκmax, hρmin, hb⟩ := P.taylorJetNonlinearDiameterActivity_le_of_rootedBound c0 hc
  refine ⟨κmax, ρmin, hκmax, hρmin, fun κ hκ ρ hρ => ?_⟩
  obtain ⟨ε, K, hε, hK, hb⟩ := hb κ hκ ρ hρ
  refine ⟨ε, K, hε, hK, ?_⟩
  intro z hz k L hL N hN hm Y hYe δ hδ hδs hY g
  dsimp only
  let f := taylorJetGeneratorScale N k
  let W := siteScaleBy f Y
  have hW (S) (hS : (monomialBasis (taylorJetDim N)).repr W S ≠ 0) : Even S.card := by
    apply hYe S
    intro he
    apply hS
    rw [← Module.Basis.coord_apply, show W = siteScaleBy f Y from rfl, coord_siteScaleBy,
      Module.Basis.coord_apply, he, mul_zero]
  have ht := hb z hz k hL hN hm W hW δ hδ hδs
    ((taylorJetWeightedRootedBound_iff_diameterActivity L N k κ ρ Y δ).mpr hY)
  refine (taylorJetWeightedRootedBound_iff_diameterActivity L N k κ (7*ρ/8) _ _).mp ?_ g
  rw [P.siteScaleBy_taylorLogTail c0 L N k z Y]
  exact ht

end TiltedIsing.Impl.Reference.GMT20Parameters
