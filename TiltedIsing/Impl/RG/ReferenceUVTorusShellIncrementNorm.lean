-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelfShellNorm
import Mathlib.Tactic

/-! # Spatial torus shell increments in the summed weighted norm -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The contribution of finitely many selected exterior degrees to
the norm of an actual pinned coefficient family, for one joint
coupling and source order. -/
@[expose] noncomputable def referenceUV_torusSelectedSteinerMass
    {q d : ℕ} (L : ℝ) [Fact (0 < L)] (δ a : ℝ)
    (U : Finset (Finset (Fin (2*d))))
    (K : ∀ u : U, (Fin q → Bool) → (Fin u.val.card → Bool × Bool) →
      VectorMeasure ((Fin u.val.card ⊕ Fin q) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∑ u : U, ENNReal.ofReal (a^u.val.card) *
    ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K u χ α).variation

/-- The weighted norm of a sum of pinned coefficient families
is bounded by the sum of the weighted norms. -/
theorem referenceUV_torusSelectedSteinerMass_add_le
    {q d : ℕ} (L : ℝ) [Fact (0 < L)] (δ a : ℝ)
    (U : Finset (Finset (Fin (2*d))))
    (K B : ∀ u : U, (Fin q → Bool) → (Fin u.val.card → Bool × Bool) →
      VectorMeasure ((Fin u.val.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
    referenceUV_torusSelectedSteinerMass L δ a U (fun u χ α => K u χ α + B u χ α) ≤
      referenceUV_torusSelectedSteinerMass L δ a U K +
        referenceUV_torusSelectedSteinerMass L δ a U B := by
  let A (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool)
      (μ : VectorMeasure ((Fin u.val.card ⊕ Fin q) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂μ.variation
  unfold referenceUV_torusSelectedSteinerMass
  calc
    _ ≤ ∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α,
        (A u χ α (K u χ α) + A u χ α (B u χ α)) := by
      refine Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl
        (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_)
      exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
        (lintegral_add_measure _ _ _)
    _ = _ := by
      simp only [Finset.sum_add_distrib, mul_add, A]

set_option backward.isDefEq.respectTransparency false in
private theorem selectedIncrement_point
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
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
    let W (f : ℕ) := if allowed f then referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0
    referenceUV_torusSelectedSteinerMass L δ a U
      (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j u)) ≤
      C * (∑' f, W f) + referenceUV_torusSelectedSteinerMass L δ a U
        (fun u χ α => referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j u)) := by
  classical
  intro C W
  have hM₁ : h ≤ M := by omega
  by_cases hp : 0 < r+q
  · haveI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
    let K (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u.val α (j u) -
        referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u.val α (j u)
    let F (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j u)
    have hk (u : U) χ α : referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j u) -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j u) = K u χ α + F u χ α :=
      referenceUV_torusCoefficient_shellIncrement_eq L hL M h n hM v hv χ u.val α (j u)
    have he :
        (fun (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) =>
          referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j u) -
            referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j u)) =
        (fun u χ α => K u χ α + F u χ α) := funext fun u => funext fun χ => funext (hk u χ)
    rw [he]
    have hS := referenceUV_torusShellSingleArity_steinerNorm_le (r := r) L hL hL₁
      M h hh hM₁ n v hv δ hδ (ENNReal.ofReal μ) hμbound a A ha hA hsmall (U) (hU)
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
theorem referenceUV_torusShellIncrement_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hA : 0 < A)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hsmall : a/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → ℕ → Prop) [∀ q, DecidablePred (allowed q)]
    (hReach : ∀ r q f, ¬allowed q f → ∀ u : U r q, f-u.val.card < 2) :
    let Γ := 1000 * (2 : ℝ)^h
    let eta := ENNReal.ofReal (μ/Γ)
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h n δ A r q f
    let N₁ := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if allowed q f then
      referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0)
    eta*N ≤ 1 →
    (∑' r, ∑' q, γ^r * ζ^q * referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u))) ≤
      ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2) * N₁ + eta*N^2/2 := by
  classical
  intro Γ eta N N₁ hN
  let C := ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2)
  let W (r q f : ℕ) := if allowed q f then referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0
  let B (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j r q u))
  have hM₁ : h ≤ M := by omega
  have hpoint (r q : ℕ) : referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u)) ≤
      C * (∑' f, W r q f) + B r q :=
    selectedIncrement_point (r := r) L hL hL₁ M h hh n hM v hv δ μ a A
      hδ ha hA hsmall hμbound (U r q) (hU r q) (j r q) (allowed q) (hReach r q)
  have hb : (∑' r, ∑' q, γ^r * ζ^q * B r q) ≤ eta*N^2/2 :=
    referenceUV_torusNonlinearShell_summedNorm_le L hL hL₁ M h hh hM₁ n v hv δ μ a A
      hδ hμ ha hreserve hμbound γ ζ d U hU j hN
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
