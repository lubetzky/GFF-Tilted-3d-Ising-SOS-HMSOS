-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardTransfer
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardChain
import Mathlib.Tactic

/-! # `hSplit` and `hCut` for the actual GMT20 Ward transfer

§5.7.2 [`sec:height-covariance`]. The Taylor coefficients of the actual mixed-density cutoff
transfer `referenceMixedDensityCutoffTransfer` are
`gmt20WardTransferCoefficient` (`L²` times the coefficients of the connected Ward
series of `ρ̂_{!ω}(-k)` and `ρ̂_ω(k)`). This file proves:

* `hCut`: the transfer is the sum of its Taylor series at the actual coupling,
  whenever the reciprocal partition series converges absolutely there
  (`referenceMixedDensityCutoffTransfer_eq_tsum`);
* `hSplit` in remainder form: at every order, coefficient minus the ordered chain
  with exactly the consumer's multipliers is the transfer-summed non-paired Wick
  remainder, and that remainder tends to zero as `N → ∞`
  (`gmt20WardTransferCoefficient_sub_chain_tendsto_zero`);
* the UV limit of the transfer at fixed `L` (`referenceMixedDensityCutoffTransfer_tendsto_ward`),
  with the analytic inputs `hSize`, `hDiff`, `hInv` and the summability of the sampled
  potential as named hypotheses.
-/

@[expose] public section

open Classical Filter PowerSeries
open scoped Topology NNReal

namespace TiltedIsing.Impl.RG

/-- The order-`r` Taylor coefficient of the mixed-density cutoff transfer at transfer `k`. -/
noncomputable def gmt20WardTransferCoefficient (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (k : ℤ × ℤ) (ω : Bool) (r : ℕ) : ℂ :=
  let J : Fin 2 → ReferenceDensityTorusSource :=
    fun i => if i = 0 then {⟨!ω, -k, 1⟩} else {⟨ω, k, 1⟩}
  let w := gmt20WardTwoSourceSeries P L hL N J
  (L : ℂ) ^ 2 * coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2)

/-- **`hCut`.** The transfer is the sum of its Taylor series at the actual coupling,
when the reciprocal partition series converges absolutely there. -/
theorem referenceMixedDensityCutoffTransfer_eq_tsum (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (k : ℤ × ℤ) (ω : Bool)
    (hInv : PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ)) :
    HasSum (fun r => gmt20WardTransferCoefficient P L hL N k ω r * (P.bareQuartic : ℂ) ^ r)
      (referenceMixedDensityCutoffTransfer P L hL N k ω) := by
  rw [referenceMixedDensityCutoffTransfer_eq_fourier]
  have h := ((gmt20WardConnected_hasSum P L hL N (!ω) ω (-k) k hInv).2).mul_left ((L : ℂ) ^ 2)
  convert h using 1
  · funext r
    simp only [gmt20WardTransferCoefficient]
    ring
  · rfl

/-- **`hSplit`, remainder form.** At every order the transfer coefficient minus the ordered
chain with the consumer's multipliers tends to zero in the UV limit. -/
theorem gmt20WardTransferCoefficient_sub_chain_tendsto_zero (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool)
    (hv : Summable fun t => ‖gmt20WardPotentialSample P L t‖) (r : ℕ) :
    let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹
    let v : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) *
      P.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
    Tendsto (fun N => gmt20WardTransferCoefficient P L hL N k ω r *
        (P.bareQuartic : ℂ) ^ r -
      referenceDensityAlternatingChain (fun a => -σ * referenceDensityTorusBubble L hL N a k)
        v r (!ω) ω) atTop (𝓝 0) := by
  intro σ v
  have hsym : gmt20WardPotentialSample P L (-(-k)) = gmt20WardPotentialSample P L (-k) := by
    rw [neg_neg, gmt20WardPotentialSample_neg]
  obtain ⟨degree, hs, -, hN⟩ := gmt20WardConnectedSeries_coeff_eq_chain_add_nonPaired P L hL r
    (!ω) ω (-k) k hsym (P.bareQuartic : ℂ)
  set e := Fintype.equivFin (Σ v, Fin (degree v))
  set owner : Fin (Fintype.card (Σ v, Fin (degree v))) → Fin 2 ⊕ₗ Fin r := fun i => (e.symm i).1
  set χ := fun i => TwoSourceChainPorts.twoSourceChirality degree (!ω) ω (e.symm i).1 (e.symm i).2
  set p : (Fin r → ℤ × ℤ) → Fin (Fintype.card (Σ v, Fin (degree v))) → ℤ × ℤ :=
    fun t i => TwoSourceChainPorts.twoSourceTransfer degree (-k) k t (e.symm i).1 (e.symm i).2
  have hchain (N : ℕ) : referenceDensityAlternatingChain
      (fun ω' => -σ * referenceDensityTorusBubble L hL N ω' (-k))
      ((P.bareQuartic : ℂ) * (P.wavefunction.val : ℂ) ^ 2 * gmt20WardPotentialSample P L (-k))
      r (!ω) ω =
      referenceDensityAlternatingChain (fun a => -σ * referenceDensityTorusBubble L hL N a k)
        v r (!ω) ω := by
    rw [gmt20WardPotentialSample_neg]
    simp only [referenceDensityTorusBubble_neg]
    congr 1
    simp only [v, gmt20WardPotentialSample]
    push_cast
    ring
  -- the remainder as a transfer series
  let vL : (ℤ × ℤ) → ℂ := fun t => (L : ℂ) ^ 2 * gmt20WardPotentialSample P L t
  let allowed : ℕ → (Fin r → ℤ × ℤ) → Bool :=
    fun N t => decide (∀ j, t j ∈ referenceDensityTorusDifferenceSet L hL N)
  let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
  let const : ℂ := (L : ℂ) ^ 2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r *
    (P.bareQuartic : ℂ) ^ r * (r.factorial : ℂ)⁻¹
  have hrem (N : ℕ) : gmt20WardTransferCoefficient P L hL N k ω r * (P.bareQuartic : ℂ) ^ r -
      referenceDensityAlternatingChain (fun a => -σ * referenceDensityTorusBubble L hL N a k)
        v r (!ω) ω =
      const * ∑' t : Fin r → ℤ × ℤ, (∏ i, vL (t i)) *
        (if allowed N t then
          referenceDensityTorusNonPairedWickWeight L hL N owner χ (p t) else 0) := by
    have h := hN N
    simp only [referenceDensityPairedOccurrenceFamily_wickSign, one_mul, neg_add_cancel,
      ↓reduceIte] at h
    change _ = referenceDensityAlternatingChain
      (fun ω' => -σ * referenceDensityTorusBubble L hL N ω' (-k)) _ r (!ω) ω + _ at h
    have hsum := referenceDensity_sum_subtypePi_eq_tsum (r := r)
      (referenceDensityTorusDifferenceSet L hL N)
      (fun t => (∏ j, (L : ℂ) ^ 2 * gmt20WardPotentialSample P L (t j)) *
        referenceDensityTorusNonPairedWickWeight L hL N owner χ (p t))
    simp only at hsum
    unfold gmt20WardTransferCoefficient
    simp only at h ⊢
    rw [h, hchain N, hsum, add_sub_cancel_left]
    simp only [const, allowed, vL, mul_ite, mul_zero, decide_eq_true_eq]
    ring
  have hz0 : ∀ t (x : Σ v, Fin (degree v)), Sum.elim
      (fun x : Fin 2 => decide ((if x = 0 then -k else k) = 0))
      (fun j => decide (t j = 0)) (ofLex x.1) =
      decide (TwoSourceChainPorts.twoSourceTransfer degree (-k) k t x.1 x.2 = 0) := by
    intro t x
    unfold TwoSourceChainPorts.twoSourceTransfer
    cases h : ofLex x.1 with
    | inl y =>
      simp only [Sum.elim_inl]
      exact decide_eq_decide.mpr Iff.rfl
    | inr j =>
      simp only [Sum.elim_inr]
      split_ifs <;> simp
  have hdeg : 0 < degree (toLex (Sum.inl 0)) := by
    have h1 : degree (toLex (Sum.inl 0)) = 1 := hs 0
    omega
  let s0 : Fin (Fintype.card (Σ v, Fin (degree v))) := e ⟨toLex (Sum.inl 0), ⟨0, hdeg⟩⟩
  have hs0 : ∀ t, p t s0 ≠ 0 := by
    intro t
    simp only [p, s0, Equiv.symm_apply_apply, TwoSourceChainPorts.twoSourceTransfer]
    simpa using hk
  have hvL : Summable fun t => ‖vL t‖ := by
    exact (hv.mul_left (‖(L : ℂ) ^ 2‖)).congr fun t => by simp only [vL, norm_mul]
  have hlim := referenceDensityTorusNonPairedWickTransferSum_tendsto_zero L hL hL₁ owner χ p
    (fun t (u : Fin 2 ⊕ₗ Fin r) => Sum.elim
      (fun x : Fin 2 => decide ((if x = 0 then -k else k) = 0))
      (fun j => decide (t j = 0)) (ofLex u)) (fun t i => hz0 t (e.symm i)) s0 hs0 vL hvL allowed
  simpa only [hrem, mul_zero] using hlim.const_mul const

/-- **The UV limit of the actual mixed-density transfer at fixed volume.** The analytic
inputs are named: the pairwise coefficient bounds `hSize, hDiff`, eventual absolute
convergence of the reciprocal partition series at the coupling `hInv`, and absolute
summability of the sampled potential `hv` (true for the source's Gaussian potential). -/
theorem referenceMixedDensityCutoffTransfer_tendsto_ward
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) (R : ℝ≥0) (hR : 0 < R) (hg : |P.bareQuartic| < R)
    (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSize : ∀ N r, ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * (R : ℝ) ^ r ≤ A)
    (hDiff : ∀ N N' r, N ≤ N' → ‖gmt20WardTransferCoefficient P L hL N' k ω r -
      gmt20WardTransferCoefficient P L hL N k ω r‖ * (R : ℝ) ^ r ≤ A * θ ^ N)
    (hInv : ∀ᶠ N in atTop,
      PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ))
    (hv : Summable fun t => ‖gmt20WardPotentialSample P L t‖) :
    let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹
    let v : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) *
      P.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
    let d := σ / ((4 * Real.pi : ℝ) : ℂ)
    let τv := -(d * v)
    ‖d * v‖ < 1 →
    Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω)
      atTop (𝓝 (-(d * τv) / (1 - τv ^ 2))) := by
  intro σ v d τv hSmall
  exact referenceMixedDensity_cutoffTransfer_tendsto_of_orderRemainders P L hL k hk ω
    (fun N r => gmt20WardTransferCoefficient P L hL N k ω r) R hR hg A θ hθ₀ hθ₁ hSize hDiff
    (hInv.mono fun N hN =>
      (referenceMixedDensityCutoffTransfer_eq_tsum P L hL N k ω hN).tsum_eq.symm)
    hSmall
    (gmt20WardTransferCoefficient_sub_chain_tendsto_zero P L hL hL₁ k hk ω hv)

end TiltedIsing.Impl.RG

/-!
## Statements (helpers; no source node is closed by this file)

### `referenceMixedDensityCutoffTransfer_tendsto_ward`

```lean
theorem referenceMixedDensityCutoffTransfer_tendsto_ward
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) (R : ℝ≥0) (hR : 0 < R) (hg : |P.bareQuartic| < R)
    (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSize : ∀ N r, ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * (R : ℝ) ^ r ≤ A)
    (hDiff : ∀ N N' r, N ≤ N' → ‖gmt20WardTransferCoefficient P L hL N' k ω r -
      gmt20WardTransferCoefficient P L hL N k ω r‖ * (R : ℝ) ^ r ≤ A * θ ^ N)
    (hInv : ∀ᶠ N in atTop,
      PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ))
    (hv : Summable fun t => ‖gmt20WardPotentialSample P L t‖) :
    let σ := ((Z² Δ : ℝ) : ℂ)⁻¹; let v := ((g Z² : ℝ) : ℂ) * v̂((2π/L) k)
    let d := σ / (4π); let τv := -(d * v)
    ‖d * v‖ < 1 → Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω)
      atTop (𝓝 (-(d * τv) / (1 - τv ^ 2)))
```

- §5.7.2 [`sec:height-covariance`] (sharp two-edge, mixed density term), GMT20 (4.7), (4.9), (4.15).
  Fixed volume `L ≥ 1`, nonzero periodic transfer `k`, UV limit `N → ∞` (inner limit).
- Same conclusion as `referenceMixedDensity_cutoffTransfer_tendsto_of_wickDecomposition`,
  with its `hCut` and `hSplit` DISCHARGED: `hCut` by
  `referenceMixedDensityCutoffTransfer_eq_tsum` (needs `hInv`), `hSplit` by
  `gmt20WardTransferCoefficient_sub_chain_tendsto_zero` (needs `hv`). The coefficient family
  is no longer free: it is the actual Taylor coefficient `gmt20WardTransferCoefficient`.
- Named analytic hypotheses (NOT proved here): `hSize, hDiff` (uniform-in-`N` pairwise
  coefficient bounds on a disc of radius `R > |g|`; analytic-disc type input),
  `hInv` (eventually in `N`, the Taylor series of `1/W_{L,N}(1)` converges absolutely at
  the actual coupling; it implies `W_{L,N}(1) ≠ 0`), `hv` (absolute summability over `ℤ²` of
  the sampled Fourier potential; true for the source's Gaussian choice §5.7.2 [`sec:height-covariance`], not
  derived here for the general smooth potential of `GMT20WardTorusParameters`).
- Variant relative to the consumer: the order remainder is the transfer-summed non-paired
  Wick sum at the single second transfer `q' = k`; the other `q'` vanish identically by
  momentum conservation (`gmt20WardConnected_densityFourier_eq_zero`), so no `q'`-sum remains.

### `gmt20WardTransferCoefficient_sub_chain_tendsto_zero`

- For every order `r`: coefficient·gʳ minus the ordered chain
  `referenceDensityAlternatingChain (fun a => -σ * bubble_N(a, k)) v r (!ω) ω` tends to `0`.
  Uses the exact finite identity `gmt20WardConnectedSeries_coeff_eq_chain_add_nonPaired`,
  `referenceDensityPairedOccurrenceFamily_wickSign = 1`, evenness of bubble and `v̂`, and
  `referenceDensityTorusNonPairedWickTransferSum_tendsto_zero`. Premise `hv` only.

### `referenceMixedDensityCutoffTransfer_eq_tsum`

- At fixed `L, N, k, ω`: under `hInv` at `N`, the transfer is `∑ r, coeff_r gʳ` (HasSum).
  Proof: `referenceMixedDensityCutoffTransfer_eq_fourier` (exact: transfer =
  `L² κ_g(ρ̂_{!ω}(-k), ρ̂_ω(k))`) and `gmt20WardConnected_hasSum` (Cauchy products of the
  polynomial insertions with the reciprocal partition series).
-/
