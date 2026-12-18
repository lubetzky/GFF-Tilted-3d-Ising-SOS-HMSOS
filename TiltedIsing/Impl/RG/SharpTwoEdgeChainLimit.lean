-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgePolarizedChain
public import TiltedIsing.Impl.RG.ReferenceDensityBubbleRadialIntegral
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # Ultraviolet limit of the two-source polarized coefficient

§5.7.2 [`sec:height-covariance`]. At fixed volume and fixed nonzero source transfer, the
order-`r` two-source polarized coefficient converges, as the ultraviolet
cutoff is removed, to the ordered chain of explicit bubbles. The non-paired
remainder of the exact finite identity vanishes in this limit.
-/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- A finite sum over functions into a finite set, as a series over all
integer transfer assignments restricted to that set. -/
theorem referenceDensity_sum_subtypePi_eq_tsum {r : ℕ} (DS : Finset (ℤ × ℤ))
    (F : (Fin r → ℤ × ℤ) → ℂ) :
    (∑ t : Fin r → {p // p ∈ DS}, F (fun j => (t j).val)) =
      ∑' t : Fin r → ℤ × ℤ, if (∀ j, t j ∈ DS) then F t else 0 := by
  rw [tsum_eq_sum (s := Fintype.piFinset (fun _ => DS)) (fun t ht => by
    rw [if_neg]
    exact fun h => ht (Fintype.mem_piFinset.mpr h))]
  rw [Finset.sum_congr rfl (fun t ht => if_pos (Fintype.mem_piFinset.mp ht))]
  apply Finset.sum_bij (fun t _ => fun j => (t j).val)
  · intro t _
    exact Fintype.mem_piFinset.mpr (fun j => (t j).property)
  · intro t _ t' _ h
    funext j
    exact Subtype.ext (congrFun h j)
  · intro u hu
    exact ⟨fun j => ⟨u j, Fintype.mem_piFinset.mp hu j⟩, Finset.mem_univ _, rfl⟩
  · intro t _
    rfl

/-- Rescaling the bubbles by `λ` and the interaction by `μ` multiplies the
order-`r` chain by `λ^(r+1) μ^r`: a chain has one more bubble than
interactions. This is the normalization dictionary between chain
conventions. -/
theorem referenceDensityAlternatingChain_smul (B : Bool → ℂ) (v lam mu : ℂ) (r : ℕ)
    (a b : Bool) :
    referenceDensityAlternatingChain (fun ω => lam * B ω) (mu * v) r a b =
      lam ^ (r + 1) * mu ^ r * referenceDensityAlternatingChain B v r a b := by
  induction r generalizing a with
  | zero =>
    simp only [referenceDensityAlternatingChain, zero_add, pow_one, pow_zero, mul_one]
    split_ifs <;> simp
  | succ r ih =>
    simp only [referenceDensityAlternatingChain, ih]
    ring

/-- The zero-transfer marks of the two-source encoding. -/
@[expose] def twoSourceZeroMark {r : ℕ} (k₀ k₁ : ℤ × ℤ) (t : Fin r → ℤ × ℤ)
    (v : Fin 2 ⊕ₗ Fin r) : Bool :=
  Sum.elim (fun x : Fin 2 => decide ((if x = 0 then k₀ else k₁) = 0))
    (fun j => decide (t j = 0)) (ofLex v)

/-- At fixed volume and fixed nonzero transfer of the first source, the
order-`r` two-source polarized coefficient converges, as the ultraviolet
cutoff is removed, to the ordered chain of explicit bubbles, with one
potential factor per interaction and the fixed Wick sign. -/
theorem referenceDensityTorusPolarizedCoefficient_twoSource_tendsto_chain
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (vHat : (ℤ × ℤ) → ℂ)
    (hvSum : Summable (fun x => ‖vHat x‖)) (r : ℕ) (a b : Bool)
    (k₀ k₁ : ℤ × ℤ) (hk₀ : k₀ ≠ 0) (hv : vHat (-k₀) = vHat k₀) :
    ∃ sign : ℂ, (sign = 1 ∨ sign = -1) ∧
      Tendsto (fun N => referenceDensityTorusPolarizedCoefficient L hL N vHat
          (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r) atTop
        (𝓝 (sign * (if k₀ + k₁ = 0 then
          referenceDensityAlternatingChain
            (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityExplicitBubble L ω k₀))
            ((L : ℂ)^2 * vHat k₀) r a b else 0))) := by
  obtain ⟨degree, hs, hi, hN⟩ :=
    referenceDensityTorusPolarizedCoefficient_twoSource_eq_chain_add_nonPaired
      L hL vHat r a b k₀ k₁ hv
  let e := Fintype.equivFin (Σ v, Fin (degree v))
  let owner : Fin (Fintype.card (Σ v, Fin (degree v))) → Fin 2 ⊕ₗ Fin r := fun i => (e.symm i).1
  let sign := (referenceDensityPairedOccurrenceFamily owner).wickSign
  have hsign : sign = 1 ∨ sign = -1 := by
    obtain ⟨ε, hε⟩ := GaussianOccurrenceFamily.wickSign_is_unit_sign
      (referenceDensityPairedOccurrenceFamily owner)
    change sign = (ε : ℂ) at hε
    rcases Int.units_eq_one_or ε with h | h
    · left
      rw [hε, h]
      simp
    · right
      rw [hε, h]
      simp
  refine ⟨sign, hsign, ?_⟩
  let χe : Fin (Fintype.card (Σ v, Fin (degree v))) → Bool :=
    fun i => TwoSourceChainPorts.twoSourceChirality degree a b (e.symm i).1 (e.symm i).2
  let Pe (t : Fin r → ℤ × ℤ) : Fin (Fintype.card (Σ v, Fin (degree v))) → ℤ × ℤ :=
    fun i => TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁ t (e.symm i).1 (e.symm i).2
  -- the non-paired remainder vanishes
  have hz (t : Fin r → ℤ × ℤ) (i : Fin (Fintype.card (Σ v, Fin (degree v)))) :
      twoSourceZeroMark k₀ k₁ t (owner i) = decide (Pe t i = 0) := by
    change twoSourceZeroMark k₀ k₁ t (e.symm i).1 =
      decide (TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁ t (e.symm i).1 (e.symm i).2 = 0)
    obtain ⟨v, k⟩ := e.symm i
    change Fin 2 ⊕ Fin r at v
    cases v with
    | inl x => rfl
    | inr j =>
      change decide (t j = 0) = decide ((if k.val = 0 then t j else -t j) = 0)
      split_ifs <;> simp
  let s₀ := e (TwoSourceChainPorts.encSrc degree hs 0)
  have hs₀ (t : Fin r → ℤ × ℤ) : Pe t s₀ ≠ 0 := by
    change TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁ t
      (e.symm (e (TwoSourceChainPorts.encSrc degree hs 0))).1
      (e.symm (e (TwoSourceChainPorts.encSrc degree hs 0))).2 ≠ 0
    rw [Equiv.symm_apply_apply]
    exact hk₀
  have hvL : Summable (fun x => ‖(L : ℂ)^2 * vHat x‖) := by
    simpa only [norm_mul] using hvSum.mul_left ‖(L : ℂ)^2‖
  have hrem := referenceDensityTorusNonPairedWickTransferSum_tendsto_zero L hL hL₁ owner χe Pe
    (twoSourceZeroMark k₀ k₁) hz s₀ hs₀ (fun x => (L : ℂ)^2 * vHat x) hvL
    (fun N t => decide (∀ j, t j ∈ referenceDensityTorusDifferenceSet L hL N))
  have hremEq (N : ℕ) :
      (∑ t : Fin r → {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
          (∏ j, (L : ℂ)^2 * vHat (t j).val) *
            referenceDensityTorusNonPairedWickWeight L hL N owner χe (Pe (fun j => (t j).val))) =
        ∑' t : Fin r → ℤ × ℤ, (∏ j, (L : ℂ)^2 * vHat (t j)) *
          (if decide (∀ j, t j ∈ referenceDensityTorusDifferenceSet L hL N) then
            referenceDensityTorusNonPairedWickWeight L hL N owner χe (Pe t) else 0) := by
    rw [referenceDensity_sum_subtypePi_eq_tsum (referenceDensityTorusDifferenceSet L hL N)
      (fun t => (∏ j, (L : ℂ)^2 * vHat (t j)) *
        referenceDensityTorusNonPairedWickWeight L hL N owner χe (Pe t))]
    apply tsum_congr
    intro t
    by_cases h : ∀ j, t j ∈ referenceDensityTorusDifferenceSet L hL N
    · simp [h]
    · simp [h]
  -- the paired chain converges
  have hchain : Tendsto (fun N => if k₀ + k₁ = 0 then
      referenceDensityAlternatingChain
        (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
        ((L : ℂ)^2 * vHat k₀) r a b else 0) atTop
      (𝓝 (if k₀ + k₁ = 0 then
        referenceDensityAlternatingChain
          (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityExplicitBubble L ω k₀))
          ((L : ℂ)^2 * vHat k₀) r a b else 0)) := by
    split_ifs
    · exact referenceDensityAlternatingChain_tendsto _ _ _ (fun ω =>
        ((referenceDensityTorusBubble_tendsto_explicit L hL ω k₀ hk₀).const_mul _).neg) r a b
    · exact tendsto_const_nhds
  have hlim := (hchain.add ((hrem.const_mul ((r.factorial : ℂ)⁻¹)))).const_mul sign
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr (fun N => ?_)
  rw [hN N, hremEq N]

end TiltedIsing.Impl.RG

/-!
## Statements (helpers for `lem:low-momentum-density-comparison#mixed-density-term`)

These are helper statements about the finite torus reference model; none is
a node declaration. They make internal the chain structure that the source
takes from the density Ward identities (§5.7.2 [`sec:height-covariance`], citing GMTH17
(5.11)): at each interaction order, the mixed two-density coefficient is the
alternating chain of bubbles, i.e. The order-`r` term of the Neumann series
`τ v̂ / (1 - τ² v̂²)`.

### `TwoSourceChainPorts.sum_connectedPairings_eq_sum_chainPairing` (`SharpTwoEdgeChainCount`)

```lean
theorem sum_connectedPairings_eq_sum_chainPairing {M: Type*} [AddCommMonoid M]
 (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c)
 (F: Equiv.Perm (Fin q) → M)
 (hF: ∀ σ : Equiv.Perm (Fin q),
 (diracWickContractionGraph C.owner C.owner σ).Connected →
 Function.Involutive σ → (∀ i, σ i ≠ i) → (∃ x, χ (σ x) ≠ χ x) → F σ = 0):
 (∑ σ ∈ (Finset.univ: Finset (Equiv.Perm (Fin q))).filter (fun σ =>
 (diracWickContractionGraph C.owner C.owner σ).Connected ∧
 Function.Involutive σ ∧ ∀ i, σ i ≠ i), F σ) =
 ∑ π : Equiv.Perm (Fin r), F (C.chainPairing (χ C.s₀) π)
```

- The chain count (§5.7.2 [`sec:height-covariance`]).
 `C: TwoSourceChainPorts V q r` is any occurrence encoding with two sources
 and `r` two-port vertices. A connected fixed-point-free pairing that
 preserves chirality is the chain of exactly one ordering `π`; incompatible
 pairings are excluded by `hF`. No other premise.
- Proof: the walk `g = σ * other` has a single orbit (connectedness), the
 second source is at half period, and the first `r` steps visit distinct
 vertices (`SharpTwoEdgeChainWalk`).

### `referenceDensityTorusPolarizedCoefficient_twoSource_eq_chain_add_nonPaired` (`SharpTwoEdgePolarizedChain`)

```lean
theorem referenceDensityTorusPolarizedCoefficient_twoSource_eq_chain_add_nonPaired
 (L: ℝ) (hL: 0 < L) (vHat: (ℤ × ℤ) → ℂ) (r: ℕ) (a b: Bool)
 (k₀ k₁ : ℤ × ℤ) (hv: vHat (-k₀) = vHat k₀):
 ∃ degree: Fin 2 ⊕ₗ Fin r → ℕ, (∀ x, degree (Sum.inl x) = 1) ∧
 (∀ j, degree (Sum.inr j) = 2) ∧ ∀ N: ℕ,
 referenceDensityTorusPolarizedCoefficient L hL N vHat
 (fun i: Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r =
 (referenceDensityPairedOccurrenceFamily
 (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)).wickSign *
 ((if k₀ + k₁ = 0 then
 referenceDensityAlternatingChain
 (fun ω => -(((L: ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
 ((L: ℂ)^2 * vHat k₀) r a b else 0) +
 (r.factorial: ℂ)⁻¹ *
 ∑ t: Fin r → {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
 (∏ j, (L: ℂ)^2 * vHat (t j).val) *
 referenceDensityTorusNonPairedWickWeight L hL N
 (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)
 (fun i => TwoSourceChainPorts.twoSourceChirality degree a b
 ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
 ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)
 (fun i => TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁
 (fun j => (t j).val)
 ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
 ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2))
```

- Exact finite identity at every cutoff `N`, every order `r`, unit sources of
 chiralities `a, b` and transfers `k₀, k₁`. The factor `1/r!` of the
 exponential (`referenceDensityTorusPolarizedCoefficient`) is cancelled by
 the `r!` chain orderings; each interaction carries `L² v̂(k₀)` and each of the
 `r+1` bubbles carries `-(L²)⁻¹`. The degree witness is the occurrence count
 of the polarized-coefficient encoding (one per source, two per interaction).
- `hv` (evenness of `v̂` at `k₀`) is used once: an interaction met in the
 opposite orientation carries `v̂(-k₀)`. General sources follow from
 `referenceDensityTorusPolarizedCoefficient_eq_characterSum`.

### `referenceDensityTorusPolarizedCoefficient_twoSource_tendsto_chain` (this file)

```lean
theorem referenceDensityTorusPolarizedCoefficient_twoSource_tendsto_chain
 (L: ℝ) (hL: 0 < L) (hL₁ : 1 ≤ L) (vHat: (ℤ × ℤ) → ℂ)
 (hvSum: Summable (fun x => ‖vHat x‖)) (r: ℕ) (a b: Bool)
 (k₀ k₁ : ℤ × ℤ) (hk₀ : k₀ ≠ 0) (hv: vHat (-k₀) = vHat k₀):
 ∃ sign: ℂ, (sign = 1 ∨ sign = -1) ∧
 Tendsto (fun N => referenceDensityTorusPolarizedCoefficient L hL N vHat
 (fun i: Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r) atTop
 (𝓝 (sign * (if k₀ + k₁ = 0 then
 referenceDensityAlternatingChain
 (fun ω => -(((L: ℂ)^2)⁻¹ * referenceDensityExplicitBubble L ω k₀))
 ((L: ℂ)^2 * vHat k₀) r a b else 0)))
```

- Fixed volume `L ≥ 1`, fixed order `r`, UV limit `N → ∞` (inner limit). Premises: `hk₀` (nonzero external transfer, the regime);
 `hvSum` (absolute summability of the Fourier potential, used for the
 non-paired transfer sum); `hv` as above. The sign is the fixed Wick sign of
 the encoding (`wickSign_is_unit_sign`), independent of `L, N, vHat`.
- The non-paired remainder vanishes by
 `referenceDensityTorusNonPairedWickTransferSum_tendsto_zero`; the bubbles
 converge by `referenceDensityTorusBubble_tendsto_explicit`.
- NOT covered: the identification of the GMT20 Ward-model transfer
 `referenceMixedDensityCutoffTransfer` (Taylor coefficients in the bare
 coupling, GMT20 field normalization `L²/(Z√Δ)`, position-to-Fourier
 densities) with these polarized coefficients; the uniform-in-`N`
 coefficient bounds (the pairwise variation inputs); the infinite-volume
 limit.

### `referenceDensityAlternatingChain_smul` (this file)

```lean
theorem referenceDensityAlternatingChain_smul (B: Bool → ℂ) (v lam mu: ℂ) (r: ℕ)
 (a b: Bool):
 referenceDensityAlternatingChain (fun ω => lam * B ω) (mu * v) r a b =
 lam ^ (r + 1) * mu ^ r * referenceDensityAlternatingChain B v r a b
```

- The normalization dictionary between chain conventions: an order-`r` chain
 has `r + 1` bubbles and `r` interactions. No premise.
-/
