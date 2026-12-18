-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardChain
import Mathlib.Tactic

/-!
# Ward and ultraviolet multiplier inputs per chirality pair

The file `WardInputs.lean` is unchanged. * The Ward and ultraviolet multiplier inputs are stated PER CHIRALITY PAIR `(ω₁, ω₂)`, with the labelled profile pair
 `packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂` and the right side
 `packet8PlanePairing ψ (packet8WardMultiplier D g κ ω₁ ω₂)` (`Packet8WardMultiplierInputPair`,
 `Packet8UVMultiplierInputPair`). The bilinearity of the plane scalars in the chirality
 coefficients, which the coefficient-vector form of `WardInputs.lean` smuggled into the
 input, is the separate statement `Packet8PlaneRunBilinear`. NOT PROVEN here (see below); the
 bridge theorems `packet8WardMultiplierInput_of_pairs` and `packet8UVMultiplierInput_of_pairs`
 (PROVEN) show that the pair forms plus `Packet8PlaneRunBilinear` give the coefficient forms used
 by the chain `packet8_edgeSpectralExpansion_of_inputs`.
* **W-2.** `U := packet8Refl '' ball 0 r`, the image of the height ball under the reflection
 `packet8ModeMomentum` read in native coordinates `(p 0, -(p 1))`, with the same `r` as `hdec`
 (`packet8NativeBall_eq_image`).
* **W-3.** The normalization choices are closed in the docstrings below.
* The shared-budget placeholder is not used: it is dropped; `eq:two-density-shell` enters the chain as
 `Packet8TwoDensityShell`, to be produced from the statement at the concrete run when that statement
 is settled.

Why `Packet8PlaneRunBilinear` is not proved here (PROVEN by reading
`SignedReferenceShells.lean`). For `a: Fin 2 → Bool → ℂ` the coupled sourced weight equals
the weight of the four-source labelled family at the sources `s_{i,ω} = t_i a_i(ω)` exactly (the
source term is linear in the profile data), so the coupled scalar is `t ↦ G_L(Ã t)` with a linear
`Ã : ℂ² → ℂ⁴` and `G_L` the four-source scalar of `gmt20SignedShellScalar`. Then
`gmt20MixedDerivative` of the coupled function is `∑ a₁(ω₁) a₂(ω₂) ∂_{1ω₁}∂_{2ω₂} G_L(0)` only
if `G_L` is twice differentiable at `0`, which requires the `N → ∞` limit inside
`gmt20SignedUVPotential` (a `limUnder`) to be analytic in the sources, and the `L → ∞` limits of
the four labelled mixed derivatives to exist. Neither is a consequence of the definitions
(`iteratedFDeriv` is `0` off differentiability, `limUnder` is a junk choice off convergence); both
belong to the existence statements of `lem:reference-terminal-tail` that the labelled producer
 owes.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap ComplexConjugate

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

noncomputable section

local notation "Plane" => HeightTestPlane

/-- **W-2.** The ball of native momenta is the image of the height ball under the reflection. -/
theorem packet8NativeBall_eq_image (r : ℝ) :
    packet8NativeBall r = packet8Refl '' ball (0 : Plane) r := by
  ext k
  constructor
  · intro hk
    exact ⟨packet8ReflInv k, hk, packet8Refl_packet8ReflInv k⟩
  · rintro ⟨p, hp, rfl⟩
    simpa [packet8NativeBall, packet8ReflInv_packet8Refl] using hp

/-- **(per chirality pair) The Ward multiplier of the plane reference run.**
For every labelled pair `(ω₁, ω₂)` and every test triple `(ψ, J₁, J₂)` of the proof of Proposition 5.50 [`thm:sharp-source-flow`] with
Fourier support in `U = packet8Refl '' ball 0 r` (`Packet8WardTestProfiles`): the plane shells of the
 run `packet9PlaneShell D g` of the labelled profile pair are absolutely summable and
shells plus integrated ultraviolet scalar `packet9PlaneUVScalar D g` equal the Ward pairing
`(2π)⁻² ∫ ψ(k) M_{ω₁ω₂}(k) dk` of `packet8WardMultiplier D g κ ω₁ ω₂`
(`eq:tested-density-ward`, the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]). The only existential
is the constant `κ ω` of the mixed multiplier, chosen before the tests; it is pinned by the
concrete left side for `0 < |τ| < 1` and is absorbed in the constant `C` for `τ = 0`.

Normalizations, all FORCED by the source and closed:
(a) the factor `(2π)⁻²` of `packet8PlanePairing` is the proof of Proposition 5.50 [`thm:sharp-source-flow`] and equals the `(4π²)⁻¹` of
the internal tested limit (`C3WardTestedLimit.lean`);
(b) the `n_ω⁻²` in `c_ω(g) = 1/(4πΔ n_ω(g)²)` is the proof of Proposition 5.50 [`thm:sharp-source-flow`]; it is not a double count of the `n_ω⁻¹`
in `packet9BareProfileFourier`, which is the normalization of the normalized reference flow in
which `S_j(J)` is defined (the proof of Proposition 5.50 [`thm:sharp-source-flow`]), the source's `n_ω⁻²` being the same two factors seen
through `Ĵ'_i` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]);
(c) the factor `d_ω/√Δ` of the proof of Proposition 5.50 [`thm:sharp-source-flow`] is absent from the native statement: it converts to GMTH17's
model (the proof of Proposition 5.50 [`thm:sharp-source-flow`]), its square cancels the `d_ω⁻²` that GMTH17's kinetic symbol puts on the
bubble, and its `1/Δ` is the `Δ` in `c_ω`.

Provenance. The same-chirality half is a theorem obligation ((3)--(4);
`ReferenceLatticeSeparatedPairDensityTransfer.lean`, 
`C3WardTestedLimit.lean`), GMTH17 (5.10)--(5.12), (C.16)--(C.25) being cited for the closed
form only. For the mixed half (GMTH17 (5.11), the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]) the framing is open: internal
via `ReferenceLatticeWardExplicitChain.lean`, or a GMT input of form (A). This statement is
the same for both (the mixed half is the pairs `ω₁ ≠ ω₂` with the existential `κ`).

Regime. No smallness of `g` is asserted; the consumers place `g = R.coupling
T.quarticLimit` in `|g| < 4πΔ` (the chain theorem has this hypothesis). Where a limit does not
exist `limUnder` is a junk value, which can make this statement false but not vacuous. -/
def Packet8WardMultiplierInputPair (D : AdaptedInfraredCutoffData) (g r : ℝ) : Prop :=
  ∃ κ : Bool → ℂ, ∀ (ω₁ ω₂ : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
      Summable (fun j => ‖packet9PlaneShell D g
        (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j‖) ∧
      (∑' j, packet9PlaneShell D g
        (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j) +
          packet9PlaneUVScalar D g
            (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) =
        packet8PlanePairing ψ (packet8WardMultiplier D g κ ω₁ ω₂)

/-- **(per chirality pair) The integrated ultraviolet scalar of the plane run**
(the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`] with `lem:gaussian-uv-input`: `Ŷ(p')/v̂(p')`, "its value at zero plus `O(|p|)`").
For every labelled pair the concrete `packet9PlaneUVScalar D g` is the pairing of a measurable
multiplier `UV ω₁ ω₂` with `ψ`, and `UV` is Lipschitz at zero on `U = packet8Refl '' ball 0 r`
with constant `K`. The existential `UV` is bound to the concrete scalar by the tie for every test, so it
cannot absorb the lattice side. -/
def Packet8UVMultiplierInputPair (D : AdaptedInfraredCutoffData) (g r : ℝ) : Prop :=
  ∃ (UV : Bool → Bool → ℝ × ℝ → ℂ) (K : ℝ), 0 ≤ K ∧ (∀ ω₁ ω₂, Measurable (UV ω₁ ω₂)) ∧
    (∀ (ω₁ ω₂ : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        packet9PlaneUVScalar D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) =
          packet8PlanePairing ψ (UV ω₁ ω₂)) ∧
    ∀ ω₁ ω₂, ∀ k ∈ packet8NativeBall r, ‖UV ω₁ ω₂ k - UV ω₁ ω₂ 0‖ ≤ K * ‖k‖

/-- **Bilinearity of the plane scalars in the chirality coefficients** (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`], the
linear part of the coupling by `c_{r,ω}`): the plane shells and the integrated ultraviolet scalar of
a coefficient-coupled profile pair are the bilinear combinations of those of the labelled pairs.
NOT PROVEN (see the module docstring): it needs the analytic dependence of the four-source scalar
on the sources and the existence of the labelled `L → ∞` limits. -/
def Packet8PlaneRunBilinear (D : AdaptedInfraredCutoffData) (g : ℝ) : Prop :=
  ∀ (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    (∀ j, packet9PlaneShell D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) j =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
        packet9PlaneShell D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j) ∧
    packet9PlaneUVScalar D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
        packet9PlaneUVScalar D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂)

/-! ### Bridge: pair forms and bilinearity give the coefficient forms -/

/-- The pairing is linear in the multiplier, for multipliers integrable against `ψ`. -/
theorem packet8PlanePairing_sum (ψ : ℝ × ℝ → ℝ) (M : Bool → Bool → ℝ × ℝ → ℂ) (a₁ a₂ : Bool → ℂ)
    (hint : ∀ ω₁ ω₂, Integrable fun k => (ψ k : ℂ) * M ω₁ ω₂ k) :
    packet8PlanePairing ψ (fun k => ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * M ω₁ ω₂ k) =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * packet8PlanePairing ψ (M ω₁ ω₂) := by
  unfold packet8PlanePairing
  have h1 : ∀ k, (ψ k : ℂ) * ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * M ω₁ ω₂ k =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * ((ψ k : ℂ) * M ω₁ ω₂ k) := fun k => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    ring
  have key : ∫ k, (ψ k : ℂ) * ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * M ω₁ ω₂ k =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * ∫ k, (ψ k : ℂ) * M ω₁ ω₂ k := by
    simp only [h1]
    rw [integral_finset_sum _ (fun ω₁ _ => integrable_finsetSum _
      fun ω₂ _ => (hint ω₁ ω₂).const_mul _)]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [integral_finset_sum _ (fun ω₂ _ => (hint ω₁ ω₂).const_mul _)]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [integral_const_mul]
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  ring

/-- A bounded measurable multiplier is integrable against a compactly supported continuous test. -/
theorem integrable_test_mul_bdd {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {M : ℝ × ℝ → ℂ} (hM : Measurable M) {B : ℝ} (hB : ∀ k, ‖M k‖ ≤ B) :
    Integrable fun k => (ψ k : ℂ) * M k := by
  have h1 : HasCompactSupport fun k => (ψ k : ℂ) := hc.comp_left Complex.ofReal_zero
  have h2 : Integrable fun k => (ψ k : ℂ) :=
    (Complex.continuous_ofReal.comp hψ).integrable_of_hasCompactSupport h1
  exact h2.mul_bdd hM.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- The Ward multiplier is bounded for `|τ| < 1`. -/
theorem packet8WardMultiplier_bdd (D : AdaptedInfraredCutoffData) (g : ℝ) (κ : Bool → ℂ)
    (hτ : |(packet7C3Parameters D).tau g| < 1) (ω₁ ω₂ : Bool) :
    ∃ B : ℝ, ∀ k, ‖packet8WardMultiplier D g κ ω₁ ω₂ k‖ ≤ B := by
  set P := packet7C3Parameters D with hP
  set τ : ℝ := P.tau g with hτdef
  have hτ2 : τ ^ 2 < 1 := by
    have := sq_lt_one_iff_abs_lt_one τ |>.2 hτ
    exact this
  have hden : ∀ k, 1 - τ ^ 2 ≤ 1 - τ ^ 2 * packet8WardGaussian P k ^ 2 := fun k => by
    have h0 := (packet8WardGaussian_pos P k).le
    have h1 := packet8WardGaussian_le_one P k
    have : packet8WardGaussian P k ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg τ]
  have hinv : ∀ k, 1 / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2) ≤ 1 / (1 - τ ^ 2) := fun k =>
    one_div_le_one_div_of_le (by linarith) (hden k)
  have hinv0 : ∀ k, 0 ≤ 1 / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2) := fun k =>
    one_div_nonneg.2 (by linarith [hden k])
  by_cases h : ω₁ = ω₂
  · subst h
    refine ⟨‖packet8WardConst D g ω₁‖ * (1 / (1 - τ ^ 2)), fun k => ?_⟩
    simp only [packet8WardMultiplier, ite_true, packet8WardSame_eq, norm_mul]
    rw [Complex.norm_real, Real.norm_of_nonneg (hinv0 k)]
    have := norm_conj_div_le_one (P.dispersion (packet8ChiralitySign ω₁) k)
    calc ‖packet8WardConst D g ω₁‖ * (1 / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2)) *
          ‖conj (P.dispersion (packet8ChiralitySign ω₁) k) /
            P.dispersion (packet8ChiralitySign ω₁) k‖
        ≤ ‖packet8WardConst D g ω₁‖ * (1 / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (norm_nonneg _) (hinv0 k))
      _ ≤ ‖packet8WardConst D g ω₁‖ * (1 / (1 - τ ^ 2)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (hinv k) (norm_nonneg _)
  · refine ⟨‖κ ω₁‖ * |τ| * (1 / (1 - τ ^ 2)), fun k => ?_⟩
    simp only [packet8WardMultiplier, h, if_false, packet8WardMixed_eq, norm_mul]
    rw [Complex.norm_real, Complex.norm_real]
    have hv0 := (packet8WardGaussian_pos P k).le
    have hv1 := packet8WardGaussian_le_one P k
    have hq : ‖packet8WardGaussian P k / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2)‖ ≤
        1 / (1 - τ ^ 2) := by
      rw [Real.norm_of_nonneg (div_nonneg hv0 (by linarith [hden k]))]
      calc packet8WardGaussian P k / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2)
          = packet8WardGaussian P k * (1 / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2)) := by ring
        _ ≤ 1 * (1 / (1 - τ ^ 2)) :=
          mul_le_mul hv1 (hinv k) (hinv0 k) zero_le_one
        _ = 1 / (1 - τ ^ 2) := one_mul _
    calc ‖κ ω₁‖ * ‖τ‖ * ‖packet8WardGaussian P k / (1 - τ ^ 2 * packet8WardGaussian P k ^ 2)‖
        ≤ ‖κ ω₁‖ * ‖τ‖ * (1 / (1 - τ ^ 2)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ‖κ ω₁‖ * |τ| * (1 / (1 - τ ^ 2)) := by rw [Real.norm_eq_abs]

/-- **Bridge (Ward).** The pair form of the Ward multiplier input and the bilinearity of the plane run give the
coefficient form `Packet8WardMultiplierInput` used by the chain, for `|τ| < 1`. -/
theorem packet8WardMultiplierInput_of_pairs {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hτ : |(packet7C3Parameters D).tau g| < 1) (hbil : Packet8PlaneRunBilinear D g)
    (hW : Packet8WardMultiplierInputPair D g r) :
    Packet8WardMultiplierInput D g (packet8NativeBall r) := by
  obtain ⟨κ, hκ⟩ := hW
  refine ⟨κ, fun a₁ a₂ ψ J₁ J₂ ht => ?_⟩
  obtain ⟨hshell, huv⟩ := hbil a₁ a₂ J₁ J₂
  have hpair := fun ω₁ ω₂ => hκ ω₁ ω₂ ψ J₁ J₂ ht
  have hint : ∀ ω₁ ω₂, Integrable fun k => (ψ k : ℂ) * packet8WardMultiplier D g κ ω₁ ω₂ k :=
    fun ω₁ ω₂ => by
      obtain ⟨B, hB⟩ := packet8WardMultiplier_bdd D g κ hτ ω₁ ω₂
      exact integrable_test_mul_bdd ht.1.continuous ht.2.1
        (measurable_packet8WardMultiplier D g κ ω₁ ω₂) hB
  have hsum : ∀ ω₁ ω₂, Summable fun j => ‖packet9PlaneShell D g
      (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j‖ :=
    fun ω₁ ω₂ => (hpair ω₁ ω₂).1
  refine ⟨?_, ?_⟩
  · have h1 : Summable fun j => ∑ ω₁, ∑ ω₂, ‖a₁ ω₁‖ * ‖a₂ ω₂‖ * ‖packet9PlaneShell D g
        (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j‖ :=
      summable_sum fun ω₁ _ => summable_sum fun ω₂ _ => (hsum ω₁ ω₂).mul_left _
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) h1
    rw [hshell j]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω₂ _ => ?_)
    rw [norm_mul, norm_mul]
  · have hs' : ∑' j, packet9PlaneShell D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) j =
        ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * ∑' j, packet9PlaneShell D g
          (packet8CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j := by
      simp only [hshell]
      rw [Summable.tsum_finsetSum fun ω₁ _ => summable_sum fun ω₂ _ =>
        ((hsum ω₁ ω₂).of_norm).mul_left _]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      rw [Summable.tsum_finsetSum fun ω₂ _ => ((hsum ω₁ ω₂).of_norm).mul_left _]
      refine Finset.sum_congr rfl fun ω₂ _ => ?_
      rw [tsum_mul_left]
    rw [hs', huv, packet8PlanePairing_sum ψ _ a₁ a₂ hint, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [← mul_add, (hpair ω₁ ω₂).2]

/-- **Bridge (ultraviolet).** The pair form of the ultraviolet multiplier input and the bilinearity of the plane run give the
coefficient form `Packet8UVMultiplierInput` used by the chain. -/
theorem packet8UVMultiplierInput_of_pairs {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hbil : Packet8PlaneRunBilinear D g) (hUV : Packet8UVMultiplierInputPair D g r) :
    Packet8UVMultiplierInput D g (packet8NativeBall r) := by
  obtain ⟨UV, K, hK, hm, htie, hlip⟩ := hUV
  refine ⟨UV, K, hK, hm, fun a₁ a₂ ψ J₁ J₂ ht => ?_, hlip⟩
  have hψc : Continuous ψ := ht.1.continuous
  have hint : ∀ ω₁ ω₂, Integrable fun k => (ψ k : ℂ) * UV ω₁ ω₂ k := fun ω₁ ω₂ => by
    set B : ℝ := ‖UV ω₁ ω₂ 0‖ + K * r with hBdef
    have hU : ∀ k, ψ k ≠ 0 → ‖UV ω₁ ω₂ k‖ ≤ B := fun k hk => by
      have hkU : k ∈ packet8NativeBall r := (ht.2.2.1 (subset_tsupport ψ hk)).1
      have hkr : ‖k‖ ≤ r := by
        have h1 := norm_packet8Refl_le (packet8ReflInv k)
        rw [packet8Refl_packet8ReflInv] at h1
        exact h1.trans (mem_ball_zero_iff.1 hkU).le
      calc ‖UV ω₁ ω₂ k‖ = ‖UV ω₁ ω₂ 0 + (UV ω₁ ω₂ k - UV ω₁ ω₂ 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖UV ω₁ ω₂ 0‖ + ‖UV ω₁ ω₂ k - UV ω₁ ω₂ 0‖ := norm_add_le _ _
        _ ≤ ‖UV ω₁ ω₂ 0‖ + K * ‖k‖ := add_le_add le_rfl (hlip ω₁ ω₂ k hkU)
        _ ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left hkr hK)
    have hψi : Integrable fun k => ‖ψ k‖ :=
      hψc.norm.integrable_of_hasCompactSupport ht.2.1.norm
    refine Integrable.mono' (g := fun k => ‖ψ k‖ * B) (hψi.mul_const B)
      ((Complex.measurable_ofReal.comp hψc.measurable).mul (hm ω₁ ω₂)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => ?_)
    by_cases h0 : ψ k = 0
    · simp [h0]
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hU k h0) (norm_nonneg _)
  rw [(hbil a₁ a₂ J₁ J₂).2, packet8PlanePairing_sum ψ UV a₁ a₂ hint]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [htie ω₁ ω₂ ψ J₁ J₂ ht]

/-- **T4 from the pair forms.** The chain `packet8_edgeSpectralExpansion_of_inputs` with the Ward and
ultraviolet multiplier inputs in the pair form, and the bilinearity of the plane run
(`Packet8PlaneRunBilinear`, NOT PROVEN) as the explicit extra hypothesis `hbil`. Hence this
theorem is PROVEN UNDER FURTHER ASSUMPTIONS: `hbil`, the pair inputs, the two-density shell, the plane shell multiplier, L1--L3. -/
theorem packet8_edgeSpectralExpansion_of_pairInputs
    {ν : StationaryErgodicLozengeLaw} {Fs : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hF : EdgeSpectralDensity ν Fs)
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    {T : Packet8NativeTrajectoryAt hb hx w d} (Mem : Packet8NativeSelectedMemberAt ν T)
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C)
    (hread : Packet9ReferenceRunReadsNative T.native R (R.coupling T.quarticLimit))
    {m : ℝ} (hm0 : 0 < m) (hm : ∀ r, m ≤ coefficientRgLiquidEdgeWeight w r) (hCd : C * d < m)
    (hg : |R.coupling T.quarticLimit| < 4 * Real.pi * (packet7C3Parameters T.native).discriminant)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hbil : Packet8PlaneRunBilinear T.native (R.coupling T.quarticLimit))
    (hW : Packet8WardMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    (hUV : Packet8UVMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    {Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hP5 : Packet8PlaneShellMultiplier T.native (R.coupling T.quarticLimit) (packet8NativeBall r)
      (packet9ChiralityTransport T.native Md.c) Dpl)
    (hP4 : Packet8TwoDensityShell T r Dpl)
    (hL1 : T.ShellSeries) (hL2 : T.ShellPointwise) (hL3 : T.UVPointwise) :
    EdgeSpectralExpansion (fun p a b => Fs a b (momentumTorusPoint p))
      (packet8HeightDispersionOfChart T.native) :=
  packet8_edgeSpectralExpansion_of_inputs hF Mem Md hread hm0 hm hCd hg hr hr1
    (packet8WardMultiplierInput_of_pairs (abs_tau_lt_one _ hg) hbil hW)
    (packet8UVMultiplierInput_of_pairs hbil hUV) hP5 hP4 hL1 hL2 hL3

end

end TiltedIsing.Impl.RG.Weak51

