-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusNonlinearShellDifferenceNorm
import Mathlib.Tactic

/-! # Cutoff differences of spatial torus shell increments -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
private theorem selectedIncrementDifference_point
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n n' : ℕ) (hM : h+(n : ℤ) ≤ M) (hM' : h+(n' : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hA : 0 < A)
    (hsmall : a/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → Prop) [DecidablePred allowed]
    (hReach : ∀ f, ¬allowed f → ∀ u : U, f-u.val.card < 2) :
    let C := ENNReal.ofReal (25 * (Real.sqrt (1000 * (2 : ℝ)^h)/A)^2)
    let W (f : ℕ) := if allowed f then referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0
    referenceUV_torusSelectedSteinerMass L δ a U
      (fun u χ α => (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j u)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j u))) ≤
      C * (∑' f, W f) + referenceUV_torusSelectedSteinerMass L δ a U
        (fun u χ α => referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j u) -
        referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n' v χ u.val α (j u)) := by
  classical
  intro C W
  have hM₁ : h ≤ M := by omega
  by_cases hp : 0 < r+q
  · haveI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
    let self (cut : ℕ) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 cut 1 v χ u.val α (j u) -
        referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 cut 1 v χ u.val α (j u)
    let nonlinear (cut : ℕ) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h cut v χ u.val α (j u)
    let K (u : U) χ α := self n u χ α - self n' u χ α
    let F (u : U) χ α := nonlinear n u χ α - nonlinear n' u χ α
    have hk (u : U) χ α :
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j u) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j u)) -
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j u) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j u)) =
          K u χ α + F u χ α := by
      rw [referenceUV_torusCoefficient_shellIncrement_eq L hL M h n hM v hv χ u.val α (j u),
        referenceUV_torusCoefficient_shellIncrement_eq L hL M h n' hM' v hv χ u.val α (j u)]
      change (self n u χ α + nonlinear n u χ α) - (self n' u χ α + nonlinear n' u χ α) =
        (self n u χ α - self n' u χ α) + (nonlinear n u χ α - nonlinear n' u χ α)
      abel
    have he :
        (fun (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) =>
          (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j u) -
            referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j u)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j u) -
            referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j u))) =
        (fun u χ α => K u χ α + F u χ α) := funext fun u => funext fun χ => funext (hk u χ)
    rw [he]
    have hS := referenceUV_torusShellSingleArity_cutoffDifference_steinerNorm_le (r := r) L hL hL₁
      M h hh hM₁ n n' v hv δ hδ (ENNReal.ofReal μ) hμbound a A ha hA hsmall (U) (hU)
      j allowed hReach
    change referenceUV_torusSelectedSteinerMass L δ a (U) K ≤ C * (∑' f, W f) at hS
    change _ ≤ _ + referenceUV_torusSelectedSteinerMass L δ a (U) F
    have htri := referenceUV_torusSelectedSteinerMass_add_le (q := q) (d := d) L δ a U K F
    refine le_trans htri ?_
    exact add_le_add_left hS (referenceUV_torusSelectedSteinerMass L δ a U F)
  · have hr : r = 0 := by omega
    have hq : q = 0 := by omega
    subst r q
    unfold referenceUV_torusSelectedSteinerMass
    simp [referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources]

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized pinned increment consists of the
single-input self-contraction and the nonlinear shell terms.
The reachable single-input degrees may be restricted in the incoming
linear norm, as needed for the irrelevant-sector estimate. -/
theorem referenceUV_torusShellIncrement_difference_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n n' : ℕ) (hM : h+(n : ℤ) ≤ M) (hM' : h+(n' : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hA : 0 < A)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hsmall : a/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ B₀ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → ℕ → Prop) [∀ q, DecidablePred (allowed q)]
    (hReach : ∀ r q f, ¬allowed q f → ∀ u : U r q, f-u.val.card < 2) :
    let Γ := 1000 * (2 : ℝ)^h
    let eta := ENNReal.ofReal (μ/Γ)
    let N (cut : ℕ) := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h cut δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f
    let N₁ := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if allowed q f then
      referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0)
    eta*B₀ ≤ 1 → N n ≤ B₀ → N n' ≤ B₀ →
    (∑' r, ∑' q, γ^r * ζ^q * referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j r q u)))) ≤
      ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2) * N₁ + eta*B₀*D := by
  classical
  intro Γ eta N D N₁ hB hn hn'
  let C := ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2)
  let W (r q f : ℕ) := if allowed q f then referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0
  let B (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j r q u) -
        referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n' v χ u.val α (j r q u))
  have hM₁ : h ≤ M := by omega
  have hpoint (r q : ℕ) : referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j r q u))) ≤
      C * (∑' f, W r q f) + B r q :=
    selectedIncrementDifference_point (r := r) L hL hL₁ M h hh n n' hM hM' v hv δ μ a A
      hδ ha hA hsmall hμbound (U r q) (hU r q) (j r q) (allowed q) (hReach r q)
  have hb : (∑' r, ∑' q, γ^r * ζ^q * B r q) ≤ eta*B₀*D :=
    referenceUV_torusNonlinearShell_difference_summedNorm_le L hL hL₁ M h hh hM₁ n n' v hv δ μ a A
      hδ hμ ha hreserve hμbound γ ζ d U hU j B₀ hB hn hn'
  calc
    _ ≤ ∑' r, ∑' q, γ^r * ζ^q * (C * (∑' f, W r q f) + B r q) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hpoint r q)
    _ = C*N₁ + ∑' r, ∑' q, γ^r * ζ^q * B r q := by
      simp_rw [mul_add, ENNReal.tsum_add]
      unfold N₁
      congr 1
      simp_rw [ENNReal.tsum_mul_left]
      calc
        _ = ∑' r, ∑' q, C * (γ^r * ζ^q * ∑' f, W r q f) :=
          tsum_congr fun r => tsum_congr fun q => by ac_rfl
        _ = _ := by simp_rw [ENNReal.tsum_mul_left, W]
    _ ≤ _ := add_le_add_right hb _

end TiltedIsing.Impl.RG
