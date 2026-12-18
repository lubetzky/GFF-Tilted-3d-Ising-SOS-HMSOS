-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# The pure-local beta functional of GMT17 (6.72)–(6.76) on the GMT20 reference model

GMT17 = A. Giuliani, V. Mastropietro, F. L. Toninelli, *Height fluctuations in interacting
dimers*, 2017, arXiv:1406.7710, §6.1 (6.36)–(6.53), §6.3.1 (6.72)–(6.76), Proposition 9.
GMT20 = the same authors, *Non-integrable dimers: universal fluctuations of tilted height
profiles*, 2020, arXiv:1904.07526, §4 and §6.2.3 (6.37)–(6.54), (6.96).
BM04 = G. Benfatto, V. Mastropietro, *Ward identities and vanishing of the beta function for
`d = 1` interacting Fermi systems*, J. Stat. Phys. 115 (2004), (2.32)–(2.40), Thm. 3.1.
BM05 = G. Benfatto, V. Mastropietro, *Ward identities and chiral anomaly in the Luttinger
liquid*, 2005, arXiv:cond-mat/0409049, Thm. 3.1 and (3.3).

Project closure: Mathlib and `Reference/GMT20FiniteModelParameters`,
`Reference/GMT17TwoBlockGrassmann` (both Mathlib-only).

## Construction (statement)

Fix the parameters `P` (velocities, `Z`, profile `χ`) of GMT20 §4 and the infrared radius
`c₀ > 0` of GMT20 (6.6). Scales are `h = -j`, `j ∈ ℕ`; the source's first integrated scale is
`h = 0`. In adapted momenta `q = M⁻¹k`:

* `irCutoff j q = χ̄_h(k) = χ̄(2^{-h}|q|)`, `χ̄(r) = χ(2r/c₀)` (one below `c₀/2`, zero above `c₀`),
 GMT20 (6.6); `irShell j = f_h = χ̄_h - χ̄_{h-1}`, GMT17 (2.35);
 `absorbedShell j z = f̃_h = f_h (1+z_h)/(1+z_h χ̄_h)`, GMT17 (6.45), GMT20 (6.44)–(6.45),
 BM04 (2.32)–(2.38);
* at volume `L`, the generator pairs are the antiperiodic modes with `|q| < c₀` and the two
 chiralities; the single-scale field has the relativistic covariance
 `∫ ξ̂^-_{k,ω} ξ̂^+_{k,ω} = L² f̃_h(k)/D̄_ω(k)` (GMT17 (6.72)–(6.73), GMT20 (6.39), in the
 normalization (4.3) with normalized fields `√Z_{h-1}ψ`);
* `localQuartic L = F(φ) = ∫_Λ dx φ^+_{x,+}φ^-_{x,+}φ^+_{x,-}φ^-_{x,-}` written in modes,
 `L^{-6} Σ_{n₁-n₂+n₃-n₄=0} φ̂^+_{n₁,+}φ̂^-_{n₂,+}φ̂^+_{n₃,-}φ̂^-_{n₄,-}` (GMT17 (6.47),
 GMT20 (6.48));
* the effective potential with prescribed local parts, `pureLocalPotential t j L` (`= V^{(h)}` at
 `h = -j`, in the normalized field), is defined by `V^{(0)} = 0` and
 `V^{(h-1)}(φ) = log ∫ P_{g^{(h)}}(dξ) exp V̂^{(h)}(φ + ξ)` with the constant removed, where
 `V̂^{(h)} = t F + R V^{(h)}(φ/√(1+z_h))` and `R = 1 - 𝓛`: only local quartic endpoints
 (the prescribed `λ_k = t` at every scale), no `ν, a, b` endpoints and no initial irrelevant
 part (GMT20, definition of `B^{λ,R}_h` before (6.96); GMT17 Remark 17);
* `𝓛` uses the infinite-volume local values, as in GMT20 (6.37): `ŵ^{(h),∞}_2(0)`,
 `∂_k ŵ^{(h),∞}_2(0)` and `ŵ^{(h),∞}_4(0,0,0)`; they are read as limits `L → ∞` of the
 finite-volume kernels at the four modes `q = (±π/L, ±π/L)` closest to the origin (value,
 centered differences) and, for the quartic, at `q = (π/L, π/L)` (`limitReadout`);
* the scalar ratio is `z_h = -ω ∂_{q₂}ŵ^{(h),∞}_{2,ω}(0)/√Δ` at `ω = +` (GMT20 (6.42):
 `k·∂_kŵ^R_2(0) = -z_h D̄_ω(k) = -z_h √Δ(-iq₁ + ωq₂)`), recomputed on the prescribed history,
 with initial normalization `Z_0 = 1` (GMT17 Proposition 9: `Z̄_0 = 1`);
* `pureLocalBeta t j = λ_{h-1} - t` with `λ_{h-1} = ŵ_4/(1+z_{h-1})²`, GMT17 (6.49), (6.53):
 the relativistic beta function `β^λ_{h,R}((t, Z̄_i(t))_{i=h}^0)` at `h = -j`.

The finite-volume readout at the four modes `q = (±π/L, ±π/L)` is, coefficient by coefficient,
the finite-volume localization of BM05 (2.8)–(2.9); the passage to the
infinite-volume local parts `ŵ^{(h),∞}` is GMT20 (6.37) and App. B. That these `L → ∞` limits
exist is not proved here: it is asserted by input (a) (its first conjunct), see disclosure (1)
below.

## Proved checks of the construction

* `quarticKernel_localQuartic`: the quartic readout of `F` is `1`, so the prescribed endpoint
 `t F` has local quartic value exactly `t` (normalization of GMT17 (6.47), (6.49)).
* `twoPointKernel_localQuadratic`, `finiteLocalValues_localQuadratic`,
 `quarticKernel_localQuadratic`, `twoPointKernel_localQuartic`, and their combination
 `finiteLocalValues_local`: for `L` large (`minimalModes_mem`) the finite-volume readouts of
 `𝓛V = L₂[ν, G] + l F` return exactly `(ν, G, l)`; the localization is a projection and the
 sign conventions of the readouts are those of GMT20 (6.37).
* `pureLocalPotential_zero`, `pureLocalBeta_zero`: on the zero history every effective potential
 and the beta function vanish.
* In `GMT17TwoBlockGrassmann`: `partialWick_one`, `partialWick_xi_pair` (the propagator),
 `basis_pair`, `basis_quad`, `phi_quad_eq_basis`, `repr_torus`.

## Input (a), `GMT17PureLocalCancellationInput`

```lean
def GMT17PureLocalCancellationInput: Prop :=
 ∀ (P: GMT20Parameters) (c0 : ℝ), 0 < c0 → P.GMT17PureLocalCancellation c0

def GMT17PureLocalCancellation: Prop := -- in namespace `GMT20Parameters`, at `P`, `c0`
 ∃ ε C: ℝ, 0 < ε ∧ 0 < C ∧ ∀ t: ℝ, |t| < ε →
 (∀ j: ℕ, LocalValuesConverge c0 (P.pureLocalPotential c0 t j)) ∧
 ∀ j: ℕ, ‖P.pureLocalBeta c0 t (j + 1)‖ ≤ C * t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ): ℝ) / 2)
```

* The frozen form is `GMT17PureLocalCancellationInput`. The per-`(P, c0)` predicate
 `GMT17PureLocalCancellation` is FALSE for every `c0 ≤ 0`; the sources have
 `c0 > 0` (GMT20).
* Premises: `0 < c0` (the infrared radius of GMT20 (6.6)). Parameters: every
 `P: GMT20Parameters` (real velocities with `Δ > 0`, `Z > 0`, a radial, nonincreasing,
 Gevrey-2 profile equal to `1` on `[0,1]` and `0` on `[2,∞)`); the record is inhabited
 (`GMT20AdmissibleProfileInstance.gmt20Parameters_nonempty`).
* Quantifier order and constants: `∀ P c0, 0 < c0 → ∃ ε C, ∀ t, |t| < ε → ∀ j`; `ε, C`
 depend only on `(P, c0)`, not on `t`, `j`, `L`; as in (6.76) and (6.96).
* Sources: GMT17 Proposition 9, Eq. (6.76), at `θ = 1/2` (the functional: (6.40)–(6.53),
 (6.72)–(6.73), Remarks 16–17); GMT20 Eq. (6.96) (general `D̄_ω`, `θ = 1/2`), (6.37) and
 App. B (localization); BM05 Theorem 3.1 and Eq. (3.3) (model (1.2)–(1.5), shell (2.19),
 finite-volume localization (2.8)–(2.9)); underlying theorem BM04 Theorem 3.1. Manuscript: eq. (5.17) [`eq:reference-constant-history`].
* Disclosures:
 1. The first conjunct asserts that, for every `|t| < ε` and every scale `j`, the BM05
 finite-volume local values of the exact finite-torus recursion converge as `L → ∞`. The
 sources assert this in prose only (G20 Remark 10(1), App. B; G17; BM05 after
 (2.14)), for their own recursions; the identification of the limits with the sources'
 `ŵ^{(h),∞}(0)`, `∂ŵ^{(h),∞}(0)`, `ŵ_4^{(h),∞}(0,0,0)` is not a displayed source statement.
 2. The absorbed shell `f̃_h = f_h (1+z_h)/(1+z_h χ̄_h)` follows GMT17 (6.45), (6.73) and BM05
 (2.19), (2.22); the literal GMT20 (6.39) prints `f_h`.
 3. `θ = 1/2` is the value of GMT17 Proposition 9 and GMT20 (6.96); BM05 (3.3) has an
 unspecified exponent.
* Scale dictionary: the shell with index `J` is supported in `c0 2^{-J-2} ≤ |q| ≤ c0 2^{-J}`;
 `pureLocalBeta t J` is `β_h` with `h = -J` in GMT17's indexing (first integrated shell
 `h = 0`) and `h = -1-J` in GMT20's (first relativistic shell `h = -1`). The input bounds every
 `J ≥ 1` by `C t² 2^{-J/2}`: in GMT17's indexing this is (6.76) for all `h < 0`, literally; in
 GMT20's it is (6.96) for `h ≤ -2` with `C` replaced by `√2 C` (the shell `J = 0` is not
 covered). The transfer to the project uses `h = -1-j`.
* Not proved; not a hypothesis of the main theorems. Nothing imports it as a
 hypothesis except the conditional transfers in `GMT17PureLocalBetaTransfer`, whose
 identification premise is the internal obligation.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TwoBlock

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### Scales -/

/-- The infrared profile `χ̄(r) = χ(2r/c₀)` of GMT20 (6.6). -/
noncomputable def irProfile (r : ℝ) : ℝ := P.chi (2 * r / c0)

/-- `χ̄_h` at adapted momentum `q`, `h = -j`: `χ̄(2^{j}|q|)`. -/
noncomputable def irCutoff (j : ℕ) (q : ℝ × ℝ) : ℝ := P.irProfile c0 ((2 : ℝ) ^ j * planeNorm q)

/-- The single-scale cutoff `f_h = χ̄_h - χ̄_{h-1}`, `h = -j`. -/
noncomputable def irShell (j : ℕ) (q : ℝ × ℝ) : ℝ := P.irCutoff c0 j q - P.irCutoff c0 (j + 1) q

/-- The absorbed single-scale cutoff `f̃_h = f_h (1+z)/(1+z χ̄_h)`, GMT17 (6.45). -/
noncomputable def absorbedShell (j : ℕ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  (P.irShell c0 j q : ℂ) * (1 + z) / (1 + z * (P.irCutoff c0 j q : ℂ))

/-! ### Finite volume -/

/-- Radius of the integer box containing the infrared modes. -/
noncomputable def irBoxRadius (L : ℝ) : ℤ := ⌈c0 * L / (2 * Real.pi)⌉ + 1

/-- The antiperiodic modes with `|q| < c₀`; they contain the support of `χ̄_0`. -/
noncomputable def irModes (L : ℝ) : Finset (ℤ × ℤ) := by
  classical
  exact (Finset.Icc (-(irBoxRadius c0 L)) (irBoxRadius c0 L) ×ˢ
      Finset.Icc (-(irBoxRadius c0 L)) (irBoxRadius c0 L)).filter
    (fun n => planeNorm (adaptedMode L n) < c0)

/-- Generator pairs: an infrared mode and a chirality. -/
abbrev IRPair (L : ℝ) : Type := {n : ℤ × ℤ // n ∈ irModes c0 L} × ℤˣ

/-- Number of generator pairs. -/
noncomputable def irDim (L : ℝ) : ℕ := Fintype.card (IRPair c0 L)

/-- A fixed enumeration of the generator pairs. -/
noncomputable def irEquiv (L : ℝ) : IRPair c0 L ≃ Fin (irDim c0 L) := Fintype.equivFin _

/-- The relativistic single-scale covariance `L² f̃_h(k)/D̄_ω(k)` of the pair `i`. -/
noncomputable def shellCovariance (L : ℝ) (j : ℕ) (z : ℂ) (i : Fin (irDim c0 L)) : ℂ :=
  ((L : ℂ) ^ 2) * P.absorbedShell c0 j z (adaptedMode L ((irEquiv c0 L).symm i).1.1) /
    P.dispersion ((irEquiv c0 L).symm i).2 (P.modeMomentum L ((irEquiv c0 L).symm i).1.1)

/-- The external generator `φ̂^∓_{n,ω}`; zero off the infrared modes. -/
noncomputable def phiMode (L : ℝ) (plus : Bool) (n : ℤ × ℤ) (w : ℤˣ) : Alg (irDim c0 L) := by
  classical
  exact if h : n ∈ irModes c0 L then phi plus (irEquiv c0 L (⟨n, h⟩, w)) else 0

/-- The local quartic `F(φ) = ∫_Λ φ^+_{x,+}φ^-_{x,+}φ^+_{x,-}φ^-_{x,-}` in modes. -/
noncomputable def localQuartic (L : ℝ) : Alg (irDim c0 L) :=
  ((L : ℂ) ^ 6)⁻¹ • ∑ n₁ ∈ irModes c0 L, ∑ n₂ ∈ irModes c0 L, ∑ n₃ ∈ irModes c0 L,
    phiMode c0 L true n₁ 1 * phiMode c0 L false n₂ 1 * phiMode c0 L true n₃ (-1) *
      phiMode c0 L false (n₁ - n₂ + n₃) (-1)

/-- The local quadratic `L^{-2} Σ_{k,ω} φ̂^+_{k,ω}[ν_ω + q·G_ω]φ̂^-_{k,ω}` of GMT20 (6.37). -/
noncomputable def localQuadratic (L : ℝ) (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    Alg (irDim c0 L) :=
  ((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ irModes c0 L, ∑ w : ℤˣ,
    (nu w + ((adaptedMode L n).1 : ℂ) * (grad w).1 + ((adaptedMode L n).2 : ℂ) * (grad w).2) •
      (phiMode c0 L true n w * phiMode c0 L false n w)

/-! ### Readouts -/

/-- The coefficient of `φ̂^+_a φ̂^-_a`; the ordered monomial is `φ̂^-_a φ̂^+_a` (`basis_pair`). -/
noncomputable def pairCoeff {m : ℕ} (V : Alg m) (a : Fin m) : ℂ :=
  -(basis m).repr V {phiIdx a false, phiIdx a true}

/-- The finite-volume two-point kernel `ŵ_{2,ω}(k)`: `V ∋ L^{-2} φ̂^+_{k,ω} ŵ φ̂^-_{k,ω}`. -/
noncomputable def twoPointKernel (L : ℝ) (V : Alg (irDim c0 L)) (n : ℤ × ℤ) (w : ℤˣ) : ℂ := by
  classical
  exact if h : n ∈ irModes c0 L then (L : ℂ) ^ 2 * pairCoeff V (irEquiv c0 L (⟨n, h⟩, w)) else 0

/-- The finite-volume local quartic coefficient: `V ∋ L^{-6} ŵ_4 φ̂^+_{k,+}φ̂^-_{k,+}φ̂^+_{k,-}φ̂^-_{k,-}`
at the mode `k = M(π/L, π/L)`. -/
noncomputable def quarticKernel (L : ℝ) (V : Alg (irDim c0 L)) : ℂ := by
  classical
  exact if h : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L then
    let A := irEquiv c0 L (⟨(0, 0), h⟩, 1)
    let B := irEquiv c0 L (⟨(0, 0), h⟩, -1)
    (L : ℂ) ^ 6 * (basis _).repr V {phiIdx A false, phiIdx A true, phiIdx B false, phiIdx B true}
  else 0

/-- Local values of an effective potential. -/
structure LocalValues where
  /-- `ŵ_{2,ω}(0)`. -/
  nu : ℤˣ → ℂ
  /-- `∂_q ŵ_{2,ω}(0)` in adapted coordinates. -/
  grad : ℤˣ → ℂ × ℂ
  /-- `ŵ_4(0,0,0)`. -/
  quartic : ℂ

/-- Finite-volume local values from the four modes `q = (±π/L, ±π/L)`. -/
noncomputable def finiteLocalValues (L : ℝ) (V : Alg (irDim c0 L)) : LocalValues where
  nu w := (twoPointKernel c0 L V (0, 0) w + twoPointKernel c0 L V (-1, 0) w +
    twoPointKernel c0 L V (0, -1) w + twoPointKernel c0 L V (-1, -1) w) / 4
  grad w :=
    (((L : ℂ) / (4 * Real.pi)) * (twoPointKernel c0 L V (0, 0) w - twoPointKernel c0 L V (-1, 0) w +
        twoPointKernel c0 L V (0, -1) w - twoPointKernel c0 L V (-1, -1) w),
      ((L : ℂ) / (4 * Real.pi)) * (twoPointKernel c0 L V (0, 0) w - twoPointKernel c0 L V (0, -1) w +
        twoPointKernel c0 L V (-1, 0) w - twoPointKernel c0 L V (-1, -1) w))
  quartic := quarticKernel c0 L V

/-- Infinite-volume local values of a family of finite-volume potentials. -/
noncomputable def limitLocalValues (V : (L : ℝ) → Alg (irDim c0 L)) : LocalValues where
  nu w := limUnder atTop fun L => (finiteLocalValues c0 L (V L)).nu w
  grad w := (limUnder atTop fun L => ((finiteLocalValues c0 L (V L)).grad w).1,
    limUnder atTop fun L => ((finiteLocalValues c0 L (V L)).grad w).2)
  quartic := limUnder atTop fun L => (finiteLocalValues c0 L (V L)).quartic

/-- The local values exist as infinite-volume limits. -/
def LocalValuesConverge (V : (L : ℝ) → Alg (irDim c0 L)) : Prop :=
  (∀ w, ∃ x, Tendsto (fun L => (finiteLocalValues c0 L (V L)).nu w) atTop (𝓝 x)) ∧
  (∀ w, ∃ x, Tendsto (fun L => ((finiteLocalValues c0 L (V L)).grad w).1) atTop (𝓝 x)) ∧
  (∀ w, ∃ x, Tendsto (fun L => ((finiteLocalValues c0 L (V L)).grad w).2) atTop (𝓝 x)) ∧
  ∃ x, Tendsto (fun L => (finiteLocalValues c0 L (V L)).quartic) atTop (𝓝 x)

/-- `z_h = -∂_{q₂} ŵ_{2,+}(0)/√Δ`, from `k·∂_kŵ^R_2(0) = -z_h D̄_ω(k)` (GMT20 (6.42)). -/
noncomputable def scalarRatio (r : LocalValues) : ℂ := -(r.grad 1).2 / (P.sqrtDisc : ℂ)

/-! ### Normalization of the readouts -/

private theorem repr_phi_pair (m : ℕ) (a b : Fin m) :
    (basis m).repr (phi true b * phi false b) {phiIdx a false, phiIdx a true} =
      if b = a then -1 else 0 := by
  have hac : phi true b * phi false b = -(phi false b * phi true b) := gen_anticomm _ _
  rw [hac, phi_pair_eq_basis, map_neg, Module.Basis.repr_self, Finsupp.neg_apply]
  by_cases h : b = a
  · subst h; simp
  · rw [if_neg h, Finsupp.single_apply, if_neg, neg_zero]
    intro hset
    have hmem : phiIdx b false ∈ ({phiIdx a false, phiIdx a true} : Finset (Fin (4 * m))) := by
      rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, phiIdx_inj] at hmem
    rcases hmem with h' | h'
    · exact h h'.1
    · exact absurd h'.2 (by simp)

/-- The pair coefficient reads `φ̂^+_b φ̂^-_b` with weight one. -/
theorem pairCoeff_phi_pair (m : ℕ) (a b : Fin m) :
    pairCoeff (phi true b * phi false b) a = if b = a then 1 else 0 := by
  rw [pairCoeff, repr_phi_pair]
  split_ifs <;> simp

/-- The finite-volume two-point kernel inverts the local quadratic of GMT20 (6.37) exactly:
`ŵ_{2,ω}(k) = ν_ω + q(k)·G_ω` at every infrared mode. -/
theorem twoPointKernel_localQuadratic {L : ℝ} (hL : 0 < L) (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ)
    {n : ℤ × ℤ} (hn : n ∈ irModes c0 L) (w : ℤˣ) :
    twoPointKernel c0 L (localQuadratic c0 L nu grad) n w =
      nu w + ((adaptedMode L n).1 : ℂ) * (grad w).1 + ((adaptedMode L n).2 : ℂ) * (grad w).2 := by
  classical
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hlin : ∀ (V : Alg (irDim c0 L)) (c : ℂ) a, pairCoeff (c • V) a =
      c * pairCoeff V a := by
    intro V c a; simp [pairCoeff]
  have hadd : ∀ (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → Alg (irDim c0 L)) a,
      pairCoeff (∑ x ∈ S, f x) a = ∑ x ∈ S, pairCoeff (f x) a := by
    intro S f a; simp [pairCoeff, Finset.sum_neg_distrib]
  have hadd' : ∀ (f : ℤˣ → Alg (irDim c0 L)) a,
      pairCoeff (∑ x : ℤˣ, f x) a = ∑ x : ℤˣ, pairCoeff (f x) a := by
    intro f a; simp [pairCoeff, map_sum, Finsupp.finsetSum_apply, Finset.sum_neg_distrib]
  rw [twoPointKernel, dif_pos hn, localQuadratic, hlin, hadd]
  simp_rw [hadd', hlin]
  have hterm : ∀ n' ∈ irModes c0 L, ∀ w' : ℤˣ,
      pairCoeff (phiMode c0 L true n' w' * phiMode c0 L false n' w') (irEquiv c0 L (⟨n, hn⟩, w)) =
        if (n', w') = (n, w) then 1 else 0 := by
    intro n' hn' w'
    rw [phiMode, phiMode, dif_pos hn', dif_pos hn', pairCoeff_phi_pair]
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Subtype.mk.injEq]
  rw [Finset.sum_congr rfl fun n' hn' => Finset.sum_congr rfl fun w' _ => by
    rw [hterm n' hn' w']]
  simp only [mul_ite, mul_one, mul_zero, Prod.mk.injEq]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single w]
    · simp only [and_self, if_true]
      field_simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ w) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun x _ => by simp [hb]
  · intro h; exact absurd hn h

/-- The four-mode readouts recover the local values of a local quadratic exactly: the local
projection of GMT20 (6.37) is read back by `finiteLocalValues` (value and gradient). -/
theorem finiteLocalValues_localQuadratic {L : ℝ} (hL : 0 < L) (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ)
    (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L)
    (w : ℤˣ) :
    (finiteLocalValues c0 L (localQuadratic c0 L nu grad)).nu w = nu w ∧
      (finiteLocalValues c0 L (localQuadratic c0 L nu grad)).grad w = grad w := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  simp only [finiteLocalValues, twoPointKernel_localQuadratic c0 hL nu grad h00,
    twoPointKernel_localQuadratic c0 hL nu grad h10, twoPointKernel_localQuadratic c0 hL nu grad h01,
    twoPointKernel_localQuadratic c0 hL nu grad h11, adaptedMode]
  push_cast
  refine ⟨by ring, ?_⟩
  ext
  · simp only
    field_simp
    ring
  · simp only
    field_simp
    ring

/-- The local quartic coefficient reads `F` with weight one: `𝓛_4 F = F`, so the prescribed
endpoint `t F` has local quartic value `t` (the normalization of GMT17 (6.47), (6.49)). -/
theorem quarticKernel_localQuartic {L : ℝ} (hL : 0 < L)
    (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) :
    quarticKernel c0 L (localQuartic c0 L) = 1 := by
  classical
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set A := irEquiv c0 L (⟨(0, 0), h00⟩, 1) with hA
  set B := irEquiv c0 L (⟨(0, 0), h00⟩, -1) with hB
  set T : Finset (Fin (4 * irDim c0 L)) :=
    {phiIdx A false, phiIdx A true, phiIdx B false, phiIdx B true} with hT
  have hAB : A ≠ B := by
    rw [hA, hB]; intro h
    have h' : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c0 L).injective h)
    exact absurd h' (by decide)
  have hnotT : ∀ (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) (w : ℤˣ) (p : Bool), n ≠ (0, 0) →
      phiIdx (irEquiv c0 L (⟨n, hn⟩, w)) p ∉ T := by
    intro n hn w p hne hmem
    simp only [hT, Finset.mem_insert, Finset.mem_singleton, phiIdx_inj, hA, hB,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Subtype.mk.injEq] at hmem
    rcases hmem with h | h | h | h <;> exact hne h.1.1
  -- the killed factor
  have hkill : ∀ (n : ℤ × ℤ) (w : ℤˣ) (p : Bool), n ≠ (0, 0) →
      ∃ lam : Fin (4 * irDim c0 L) → ℂ, torus lam (phiMode c0 L p n w) = 0 ∧
        ∏ i ∈ T, lam i ≠ 0 := by
    intro n w p hne
    by_cases hn : n ∈ irModes c0 L
    · refine ⟨killAt (phiIdx (irEquiv c0 L (⟨n, hn⟩, w)) p), ?_,
        prod_killAt_ne_zero (hnotT n hn w p hne)⟩
      rw [phiMode, dif_pos hn]
      exact torus_killAt_gen _
    · exact ⟨fun _ => 1, by rw [phiMode, dif_neg hn, map_zero], by simp⟩
  let term : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → Alg (irDim c0 L) := fun n₁ n₂ n₃ =>
    phiMode c0 L true n₁ 1 * phiMode c0 L false n₂ 1 * phiMode c0 L true n₃ (-1) *
      phiMode c0 L false (n₁ - n₂ + n₃) (-1)
  have hv1 : ∀ n₁ n₂ n₃, n₁ ≠ (0, 0) → (basis _).repr (term n₁ n₂ n₃) T = 0 := by
    intro n₁ n₂ n₃ h
    obtain ⟨lam, h1, h2⟩ := hkill n₁ 1 true h
    exact repr_eq_zero_of_torus lam (by simp [term, map_mul, h1]) h2
  have hv2 : ∀ n₂ n₃, n₂ ≠ (0, 0) → (basis _).repr (term (0, 0) n₂ n₃) T = 0 := by
    intro n₂ n₃ h
    obtain ⟨lam, h1, h2⟩ := hkill n₂ 1 false h
    exact repr_eq_zero_of_torus lam (by simp [term, map_mul, h1]) h2
  have hv3 : ∀ n₃, n₃ ≠ (0, 0) → (basis _).repr (term (0, 0) (0, 0) n₃) T = 0 := by
    intro n₃ h
    obtain ⟨lam, h1, h2⟩ := hkill n₃ (-1) true h
    exact repr_eq_zero_of_torus lam (by simp [term, map_mul, h1]) h2
  have htarget : (basis _).repr (term (0, 0) (0, 0) (0, 0)) T = 1 := by
    have h0 : ((0 : ℤ), (0 : ℤ)) - (0, 0) + (0, 0) = (0, 0) := by simp
    simp only [term, h0, phiMode, dif_pos h00]
    rw [phi_quad_eq_basis hAB, Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [quarticKernel, dif_pos h00]
  dsimp only
  rw [localQuartic, map_smul, Finsupp.smul_apply, smul_eq_mul]
  change (L : ℂ) ^ 6 * (((L : ℂ) ^ 6)⁻¹ * (basis _).repr
    (∑ n₁ ∈ irModes c0 L, ∑ n₂ ∈ irModes c0 L, ∑ n₃ ∈ irModes c0 L, term n₁ n₂ n₃) T) = 1
  have hsum : (basis _).repr (∑ n₁ ∈ irModes c0 L, ∑ n₂ ∈ irModes c0 L,
      ∑ n₃ ∈ irModes c0 L, term n₁ n₂ n₃) T = 1 := by
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (0, 0) (fun n₁ _ h => Finset.sum_eq_zero fun n₂ _ =>
      Finset.sum_eq_zero fun n₃ _ => hv1 n₁ n₂ n₃ h) (fun h => absurd h00 h)]
    rw [Finset.sum_eq_single (0, 0) (fun n₂ _ h => Finset.sum_eq_zero fun n₃ _ => hv2 n₂ n₃ h)
      (fun h => absurd h00 h)]
    rw [Finset.sum_eq_single (0, 0) (fun n₃ _ h => hv3 n₃ h) (fun h => absurd h00 h)]
    exact htarget
  rw [hsum, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hL0)]

private theorem torus_two_phiMode (L : ℝ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    torus (fun _ => (2 : ℂ)) (phiMode c0 L p n w) = (2 : ℂ) • phiMode c0 L p n w := by
  classical
  unfold phiMode
  split_ifs
  · exact torus_gen _ _
  · simp

private theorem prod_two_card {m : ℕ} (T : Finset (Fin (4 * m))) :
    ∏ _i ∈ T, (2 : ℂ) = 2 ^ T.card := Finset.prod_const _

/-- The local quadratic has no quartic local value. -/
theorem quarticKernel_localQuadratic (L : ℝ) (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    quarticKernel c0 L (localQuadratic c0 L nu grad) = 0 := by
  classical
  rw [quarticKernel]
  split_ifs with h00
  · dsimp only
    set T : Finset (Fin (4 * irDim c0 L)) := {phiIdx (irEquiv c0 L (⟨(0, 0), h00⟩, 1)) false,
      phiIdx (irEquiv c0 L (⟨(0, 0), h00⟩, 1)) true, phiIdx (irEquiv c0 L (⟨(0, 0), h00⟩, -1)) false,
      phiIdx (irEquiv c0 L (⟨(0, 0), h00⟩, -1)) true}
    have hcard : T.card = 4 := by
      have hAB : irEquiv c0 L (⟨(0, 0), h00⟩, 1) ≠ irEquiv c0 L (⟨(0, 0), h00⟩, -1) := by
        intro h
        have h' : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c0 L).injective h)
        exact absurd h' (by decide)
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · simp [phiIdx_inj]
      · simp [phiIdx_inj, hAB]
      · simp [phiIdx_inj, hAB]
    have hsc : torus (fun _ => (2 : ℂ)) (localQuadratic c0 L nu grad) =
        (4 : ℂ) • localQuadratic c0 L nu grad := by
      unfold localQuadratic
      rw [map_smul, smul_comm (4 : ℂ)]
      congr 1
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, map_mul, torus_two_phiMode, torus_two_phiMode, smul_mul_smul_comm,
        smul_comm (4 : ℂ)]
      norm_num
    have h := repr_torus (fun _ => (2 : ℂ)) (localQuadratic c0 L nu grad) T
    rw [hsc, prod_two_card, hcard, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have h3 : (12 : ℂ) * (basis _).repr (localQuadratic c0 L nu grad) T = 0 := by
      linear_combination -h
    rw [mul_eq_zero.mp h3 |>.resolve_left (by norm_num), mul_zero]
  · rfl

/-- The local quartic has no two-point local values. -/
theorem twoPointKernel_localQuartic (L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) :
    twoPointKernel c0 L (localQuartic c0 L) n w = 0 := by
  classical
  rw [twoPointKernel]
  split_ifs with hn
  · set a := irEquiv c0 L (⟨n, hn⟩, w)
    set T : Finset (Fin (4 * irDim c0 L)) := {phiIdx a false, phiIdx a true}
    have hcard : T.card = 2 := Finset.card_pair (phiIdx_false_lt_true a).ne
    have hsc : torus (fun _ => (2 : ℂ)) (localQuartic c0 L) = (16 : ℂ) • localQuartic c0 L := by
      unfold localQuartic
      rw [map_smul, smul_comm (16 : ℂ)]
      congr 1
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n₃ _ => ?_
      rw [map_mul, map_mul, map_mul, torus_two_phiMode, torus_two_phiMode, torus_two_phiMode,
        torus_two_phiMode, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
      norm_num
    have h := repr_torus (fun _ => (2 : ℂ)) (localQuartic c0 L) T
    rw [hsc, prod_two_card, hcard, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have h3 : (12 : ℂ) * (basis _).repr (localQuartic c0 L) T = 0 := by
      linear_combination h
    have hz : (basis _).repr (localQuartic c0 L) T = 0 :=
      (mul_eq_zero.mp h3).resolve_left (by norm_num)
    simp only [pairCoeff]
    rw [show ({phiIdx a false, phiIdx a true} : Finset _) = T from rfl, hz, neg_zero, mul_zero]
  · rfl

theorem twoPointKernel_add_smul (L : ℝ) (V W : Alg (irDim c0 L)) (c : ℂ) (n : ℤ × ℤ)
    (w : ℤˣ) : twoPointKernel c0 L (V + c • W) n w =
      twoPointKernel c0 L V n w + c * twoPointKernel c0 L W n w := by
  classical
  unfold twoPointKernel pairCoeff
  split_ifs
  · simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  · simp

theorem quarticKernel_add_smul (L : ℝ) (V W : Alg (irDim c0 L)) (c : ℂ) :
    quarticKernel c0 L (V + c • W) = quarticKernel c0 L V + c * quarticKernel c0 L W := by
  classical
  unfold quarticKernel
  split_ifs
  · simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  · simp

/-- The finite-volume local values of a local potential `L₂[ν, G] + l F` are `(ν, G, l)`:
the localization of GMT20 (6.37), read through `finiteLocalValues`, is a projection. -/
theorem finiteLocalValues_local {L : ℝ} (hL : 0 < L) (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ)
    (l : ℂ) (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) :
    finiteLocalValues c0 L (localQuadratic c0 L nu grad + l • localQuartic c0 L) =
      ⟨nu, grad, l⟩ := by
  have hq := finiteLocalValues_localQuadratic c0 hL nu grad h00 h10 h01 h11
  have hk : ∀ n w, twoPointKernel c0 L (localQuadratic c0 L nu grad + l • localQuartic c0 L) n w =
      twoPointKernel c0 L (localQuadratic c0 L nu grad) n w := by
    intro n w
    rw [twoPointKernel_add_smul, twoPointKernel_localQuartic, mul_zero, add_zero]
  have hquart : quarticKernel c0 L (localQuadratic c0 L nu grad + l • localQuartic c0 L) = l := by
    rw [quarticKernel_add_smul, quarticKernel_localQuadratic, quarticKernel_localQuartic c0 hL h00,
      mul_one, zero_add]
  have hnu : ∀ w, (finiteLocalValues c0 L
      (localQuadratic c0 L nu grad + l • localQuartic c0 L)).nu w = nu w := by
    intro w
    rw [← (hq w).1]
    simp only [finiteLocalValues, hk]
  have hgrad : ∀ w, (finiteLocalValues c0 L
      (localQuadratic c0 L nu grad + l • localQuartic c0 L)).grad w = grad w := by
    intro w
    rw [← (hq w).2]
    simp only [finiteLocalValues, hk]
  cases hV : finiteLocalValues c0 L (localQuadratic c0 L nu grad + l • localQuartic c0 L) with
  | mk nu' grad' l' =>
    rw [hV] at hnu hgrad
    have hl : l' = l := by
      have := congrArg LocalValues.quartic hV
      simp only [finiteLocalValues] at this
      rw [← this, hquart]
    have h1 : nu' = nu := funext hnu
    have h2 : grad' = grad := funext hgrad
    subst h1 h2 hl
    rfl

/-- For `L` large the four modes closest to zero momentum are infrared modes. -/
theorem minimalModes_mem {L : ℝ} (hL : 0 < L) (hc : 0 < c0)
    (hLc : 2 * (Real.pi / L) ^ 2 < c0 ^ 2) (n : ℤ × ℤ)
    (hn : n = (0, 0) ∨ n = (-1, 0) ∨ n = (0, -1) ∨ n = (-1, -1)) : n ∈ irModes c0 L := by
  classical
  have hR : (1 : ℤ) ≤ irBoxRadius c0 L := by
    unfold irBoxRadius
    have : (0 : ℝ) ≤ c0 * L / (2 * Real.pi) := by positivity
    have h0 : (0 : ℤ) ≤ ⌈c0 * L / (2 * Real.pi)⌉ := Int.ceil_nonneg this
    omega
  have hnorm : planeNorm (adaptedMode L n) < c0 := by
    have hsq : (adaptedMode L n).1 ^ 2 + (adaptedMode L n).2 ^ 2 = 2 * (Real.pi / L) ^ 2 := by
      rcases hn with rfl | rfl | rfl | rfl <;> simp [adaptedMode] <;> field_simp <;> ring
    unfold planeNorm
    rw [hsq, Real.sqrt_lt' hc]
    exact hLc
  unfold irModes
  rw [Finset.mem_filter]
  refine ⟨?_, hnorm⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  rcases hn with rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### The recursion with prescribed local quartic endpoints -/

/-- One integration on scale `h = -j` with prescribed endpoint `t` and local values `r` of
`V^{(h)}`: `V^{(h-1)} = log ∫P_{g^{(h)}}(dξ) exp(t F + R V^{(h)}(φ/√(1+z_h)))(φ + ξ)`. -/
noncomputable def pureLocalStep (t : ℝ) (j : ℕ) (r : LocalValues) (L : ℝ)
    (V : Alg (irDim c0 L)) : Alg (irDim c0 L) :=
  let z := P.scalarRatio r
  let RV := V - localQuadratic c0 L r.nu r.grad - r.quartic • localQuartic c0 L
  let Vhat := (t : ℂ) • localQuartic c0 L + rescaleEven ((1 + z)⁻¹) RV
  logNormalized (partialWick (P.shellCovariance c0 L j z) (expTrunc (substitute Vhat)))

/-- The effective potentials `V^{(-j)}` at every volume, on the constant history `t`. -/
noncomputable def pureLocalPotential (t : ℝ) : ℕ → (L : ℝ) → Alg (irDim c0 L)
  | 0 => fun _ => 0
  | j + 1 => fun L => P.pureLocalStep c0 t j
      (limitLocalValues c0 (pureLocalPotential t j)) L (pureLocalPotential t j L)

/-- The scalar ratio history `z_h(t)` (`Z̄_{h-1}/Z̄_h = 1 + z_h`, `Z̄_0 = 1`), `h = -j`. -/
noncomputable def pureLocalScalarRatio (t : ℝ) (j : ℕ) : ℂ :=
  P.scalarRatio (limitLocalValues c0 (P.pureLocalPotential c0 t j))

/-- The relativistic beta function `β^λ_{h,R}((t, Z̄_i(t))_{i=h}^0)` at `h = -j`:
`λ_{h-1} - t`, `λ_{h-1} = ŵ^{(h-1)}_4(0)/(1 + z_{h-1})²`. -/
noncomputable def pureLocalBeta (t : ℝ) (j : ℕ) : ℂ :=
  (limitLocalValues c0 (P.pureLocalPotential c0 t (j + 1))).quartic /
      (1 + P.pureLocalScalarRatio c0 t (j + 1)) ^ 2 - t

/-! ### Input (a): GMT17 Proposition 9 at `θ = 1/2` -/

/-- The predicate of input (a) at one parameter record `P` and infrared radius `c0`: GMT17
Proposition 9, (6.76), at `θ = 1/2` (GMT20 (6.96)), for `h = -(j+1) < 0`. It is false for
`c0 ≤ 0`; the stated form, with the premise `0 < c0`, is
`GMT17PureLocalCancellationInput`. -/
def GMT17PureLocalCancellation : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| < ε →
    (∀ j : ℕ, LocalValuesConverge c0 (P.pureLocalPotential c0 t j)) ∧
    ∀ j : ℕ, ‖P.pureLocalBeta c0 t (j + 1)‖ ≤ C * t ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)

/-! ### The zero history -/

private theorem localQuadratic_zero (L : ℝ) : localQuadratic c0 L 0 0 = 0 := by
  unfold localQuadratic
  simp

private theorem finiteLocalValues_zero (L : ℝ) : finiteLocalValues c0 L 0 = ⟨0, 0, 0⟩ := by
  classical
  have h2 : ∀ n w, twoPointKernel c0 L 0 n w = 0 := by
    intro n w; unfold twoPointKernel pairCoeff; split_ifs <;> simp
  have h4 : quarticKernel c0 L 0 = 0 := by
    unfold quarticKernel; split_ifs <;> simp
  simp only [finiteLocalValues, h2, h4]
  congr 1
  · funext w; simp
  · funext w; simp

private theorem limitLocalValues_zero : limitLocalValues c0 (fun _ => 0) = ⟨0, 0, 0⟩ := by
  simp only [limitLocalValues, finiteLocalValues_zero]
  congr 1
  · funext w; exact tendsto_const_nhds.limUnder_eq
  · funext w
    exact Prod.ext tendsto_const_nhds.limUnder_eq tendsto_const_nhds.limUnder_eq
  · exact tendsto_const_nhds.limUnder_eq

/-- At `t = 0` every effective potential vanishes. -/
theorem pureLocalPotential_zero (j : ℕ) : P.pureLocalPotential c0 0 j = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext L
    simp only [pureLocalPotential]
    rw [ih, limitLocalValues_zero]
    simp only [pureLocalStep, scalarRatio, localQuadratic_zero]
    simp only [Complex.ofReal_zero, zero_smul, zero_add, sub_zero, sub_self, map_zero,
      expTrunc_zero, partialWick_one, logNormalized_one]

/-- The relativistic beta function vanishes on the zero history. -/
theorem pureLocalBeta_zero (j : ℕ) : P.pureLocalBeta c0 0 j = 0 := by
  simp only [pureLocalBeta, pureLocalScalarRatio, pureLocalPotential_zero, limitLocalValues_zero,
    scalarRatio]
  simp

end GMT20Parameters

/-- Statement (a), not a hypothesis of the main theorems: GMT17 Proposition 9, (6.76), at `θ = 1/2` (GMT20 (6.96)), for every parameter record and every
infrared radius `c0 > 0`. The premise `0 < c0` is necessary: at `c0 ≤ 0` the mode set is empty
and the predicate is false. See the statement in the module docstring. -/
def GMT17PureLocalCancellationInput : Prop :=
  ∀ (P : GMT20Parameters) (c0 : ℝ), 0 < c0 → P.GMT17PureLocalCancellation c0

end TiltedIsing.Impl.Reference
