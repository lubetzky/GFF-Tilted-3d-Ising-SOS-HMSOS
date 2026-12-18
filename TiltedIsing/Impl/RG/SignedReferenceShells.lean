-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceR1Candidate
import Mathlib.Tactic

/-! # The plane scalar shells of the signed reference recursion (definition)

An `m`-source, scalar-retaining version of `gmt20NativePotential`
(`RG/O4ReferenceR1Candidate.lean`), written for the scalar shells
`ΔS_j^{ref}` and the integrated ultraviolet scalar `S_UV^{ref}` of `lem:reference-terminal-tail`
(§5.7.1 [`sec:sharp-source-flow`]): "the UV-first, then plane, limit of `K_{m,L,M}` equals the integrated ultraviolet
scalar plus the sum of the plane scalar shells of the signed reference recursion on these
profiles" (Lemma 5.51 [`lem:reference-terminal-tail`]); `K_{m,L,M}(g; J)` is the mixed derivative at `t = 0` of
`log [Z_{L,M}(g, ∑_i t_i J_i) / Z_{L,M}(g, 0)]` (§5.7.1 [`sec:sharp-source-flow`]).
-/

@[expose] public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock

/-! ### The source insertion and the mixed derivative -/

/-- The mixed derivative `∂_{t_1} ⋯ ∂_{t_m} f` at `t = 0` of `f : (Fin m → ℂ) → ℂ`
(§5.7.1 [`sec:sharp-source-flow`]: "the mixed derivative at `t = 0`"; repeated profiles are allowed, §5.7.1 [`sec:sharp-source-flow`]). -/
noncomputable def gmt20MixedDerivative {m : ℕ} (f : (Fin m → ℂ) → ℂ) : ℂ :=
  iteratedFDeriv ℂ m f 0 (fun i : Fin m => Pi.single i (1 : ℂ))

/-- The bare density source of GMT20 (4.9)--(4.10) with an arbitrary position profile, in the
Fourier form of the interaction `gmt20NativeUVVertex` (same fields, same cutoff and the same
`1/Z`, as in `gmt20NativeUVInsertion`):
`(Z L⁴)⁻¹ ∑_{a,d,ω} Ĵ_ω(k_d - k_a) φ^+_{a,ω} φ^-_{d,ω}` on the modes with nonzero ultraviolet
cutoff, where `k_n = P.modeMomentum L n` is the physical momentum of the mode `n` and `Ĵ_ω(k) =
∫ J_ω(x) e^{-i k·x} dx`. With `ψ^±_{x,ω} = L^{-2} ∑_k e^{±ikx} ψ̂^±_{k,ω}` (GMT20 (4.7),
`GMT20Parameters.field`) and `ρ_{x,ω} = ψ^+_{x,ω} ψ^-_{x,ω}` (4.10), this is `∫_Λ J_ω ρ_ω` for the
profile `J_ω` periodized on `Λ`, in the variables `√Z ψ` (hence `1/Z`). For `Ĵ_ω(k) = L² δ_{k,0}`
(the constant profile) it is the zero-transfer `gmt20NativeUVInsertion`
(`gmt20NativeProfileInsertion_const`). -/
noncomputable def gmt20NativeProfileInsertion (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (Jhat : ℤˣ → ℝ × ℝ → ℂ) : Alg (irDim (gmt20NativeUVRadius N) L) :=
  let b := gmt20NativeUVRadius N
  let field := fun p n w => if χUV.cutoff P L N n = 0 then 0 else phiMode b L p n w
  (((P.Z : ℂ) * (L : ℂ) ^ 4)⁻¹) •
    ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ w : ℤˣ,
      Jhat w (P.modeMomentum L d - P.modeMomentum L a) • (field true a w * field false d w)

/-- The source term `∑_i t_i ∫ J_i ρ` of the formal source variables `t : Fin m → ℂ`. -/
noncomputable def gmt20SignedUVSourceTerm (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ) :
    Alg (irDim (gmt20NativeUVRadius N) L) :=
  ∑ i : Fin m, t i • gmt20NativeProfileInsertion P χUV L N (Jhat i)

/-- The momentum difference of two antiperiodic modes vanishes iff the modes coincide. -/
theorem gmt20_modeMomentum_sub_eq_zero_iff (P : GMT20Parameters) {L : ℝ} (hL : 0 < L)
    (a d : ℤ × ℤ) : P.modeMomentum L d - P.modeMomentum L a = 0 ↔ d = a := by
  constructor
  · intro h
    have h1 : P.modeMomentum L d = P.modeMomentum L a := sub_eq_zero.mp h
    have h2 : adaptedMode L d = adaptedMode L a := by
      rw [← P.chartInv_modeMomentum L d, ← P.chartInv_modeMomentum L a, h1]
    have hc : (2 * Real.pi / L) ≠ 0 := by positivity
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    simp only [adaptedMode] at e1 e2
    have f1 : ((d.1 : ℝ) + 1 / 2) = (a.1 : ℝ) + 1 / 2 := mul_left_cancel₀ hc e1
    have f2 : ((d.2 : ℝ) + 1 / 2) = (a.2 : ℝ) + 1 / 2 := mul_left_cancel₀ hc e2
    exact Prod.ext (by exact_mod_cast (by linarith : (d.1 : ℝ) = a.1))
      (by exact_mod_cast (by linarith : (d.2 : ℝ) = a.2))
  · rintro rfl
    simp

/-- Sanity check of the profile insertion: for the constant profile (`Ĵ_ω(k) = L² δ_{k,0}`) it is the
sum over the two chiralities of the zero-transfer density insertion `gmt20NativeUVInsertion` of
GMT20 (4.10) (same normalization `1/Z`). -/
theorem gmt20NativeProfileInsertion_const (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    {L : ℝ} (hL : 0 < L) (N : ℤ) :
    gmt20NativeProfileInsertion P χUV L N (fun _ k => if k = 0 then (L : ℂ) ^ 2 else 0) =
      ∑ w : ℤˣ, gmt20NativeUVInsertion P χUV L N w w := by
  classical
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hZ : (P.Z : ℂ) ≠ 0 := by exact_mod_cast P.Z_pos.ne'
  unfold gmt20NativeProfileInsertion gmt20NativeUVInsertion
  simp only [gmt20_modeMomentum_sub_eq_zero_iff P hL, ite_smul, zero_smul]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_eq_single d]
  · simp only [ite_true]
    by_cases hc : χUV.cutoff P L N d = 0
    · simp [hc]
    · simp only [hc, ite_false, smul_smul]
      congr 1
      field_simp
  · intro a _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd hd h

/-! ### The ultraviolet step -/

/-- The sourced analogue of `gmt20NativeUVWeight`: the integral over the ultraviolet band of
the exponential of the vertex plus the source term, restricted to the scale-zero modes. At
`t = 0` it is `gmt20NativeUVWeight` (`gmt20SignedUVWeight_zero`). -/
noncomputable def gmt20SignedUVWeight (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (N : ℤ) (t : Fin m → ℂ) : Alg (irDim c L) :=
  gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
    (partialWick (gmt20NativeUVCovariance P χUV c L N)
      (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N +
        gmt20SignedUVSourceTerm P χUV L N Jhat t))))

/-- The field-dependent output `V_0(t)` of the ultraviolet step, the sourced analogue of
`gmt20NativeUVRestart`: the coefficients of `logNormalized` of the sourced weight, `N → ∞` at fixed
period and fixed `t` (Lemma 5.51 [`lem:reference-terminal-tail`]: "UV-first"). -/
noncomputable def gmt20SignedUVPotential (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (t : Fin m → ℂ) : Alg (irDim c L) :=
  ∑ S : Finset (Fin (4 * irDim c L)),
    (limUnder atTop fun N : ℤ =>
      (basis _).repr (logNormalized (gmt20SignedUVWeight P χUV c v u Jhat L N t)) S) • basis _ S

/-- The scalar output `S_UV(t)` of the ultraviolet step: the logarithm of the sourced
ultraviolet partition value over the unsourced one,
`log [Z^{UV}_{L,N}(g, ∑_i t_i J_i) / Z^{UV}_{L,N}(g, 0)]` (§5.7.1 [`sec:sharp-source-flow`]), `N → ∞`
at fixed period and fixed `t`. -/
noncomputable def gmt20SignedUVScalar (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (t : Fin m → ℂ) : ℂ :=
  limUnder atTop fun N : ℤ =>
    Complex.log (scalarPart (gmt20SignedUVWeight P χUV c v u Jhat L N t) /
      scalarPart (gmt20SignedUVWeight P χUV c v u Jhat L N 0))

/-! ### The shell steps -/

/-- The field-normalization sequence of the zero-source flow in GMT20's convention (6.42): the
scalar ratio `z_j` of the FULL local quadratic output of `gmt20NativePotential` at step `j`, as
used inside `gmt20NativePotential` itself. This is the source's `z^R` of the reference shells:
the reference model absorbs the ENTIRE scalar jet at every step, including the starting jet
(the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). NB. The velocity
convention of §5.4.1 [`sec:infrared-scales`] (`z_{j+1}` as the reference part only, the rest of the linear jet in
a velocity) is that of the physical flow, not of the reference shells. `gmt20SignedPotential` still
takes the sequence as a parameter. -/
noncomputable def gmt20NativeScalarRatios (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (j : ℕ) : ℂ :=
  P.scalarRatio (limitLocalValues c (gmt20NativePotential P χUV c v u j))

/-- The signed reference recursion with `m` formal sources and the normalization sequence
`z : ℕ → ℂ`, on the torus of period `L`: the field-dependent output `V_j(t)` at scale `h = -j`.
Step `0` is the ultraviolet step `gmt20SignedUVPotential`. Step `j → j + 1` is that of
`gmt20NativePotential` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): the input is rescaled
by `(1 + z_j)⁻¹` and its kinetic jet is removed (`gmt20NativeShellInput`), one absorbed shell
`shellCovariance c L j z_j` is integrated, and the field-dependent part of the logarithm is
kept (`logNormalized`). The sequence `z` is a parameter: the sources are formal perturbations and
the field normalization is that of the zero-source flow (§5.7.1 [`sec:sharp-source-flow`]). The convention is settled:
the reference shells absorb the entire scalar jet at every step (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]), so the instance is
`gmt20NativeScalarRatios` (GMT20 (6.42), the ratio of the full local quadratic output), the source's
`z^R`. The velocity convention of §5.4.1 [`sec:infrared-scales`] belongs to the physical flow and is not used
here. -/
noncomputable def gmt20SignedPotential (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (z : ℕ → ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) : ℕ → (L : ℝ) → (Fin m → ℂ) → Alg (irDim c L)
  | 0 => fun L t => gmt20SignedUVPotential P χUV c v u Jhat L t
  | j + 1 => fun L t =>
    logNormalized (partialWick (P.shellCovariance c L j (z j))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z j)
        (gmt20SignedPotential P χUV c v u z Jhat j L t)))))

/-- The scalar shell `ΔS_j(t)` of the step `j → j + 1` on the torus of period `L`: the
field-free part of the logarithm of the Gaussian expectation of the exponential of the shell input
`U_j(t)`, taken as the ratio to its value at `t = 0` exactly as in `gmt20SignedUVScalar` (so the
logarithm is that of a function equal to `1` at `t = 0`, with no branch ambiguity there), less the
scalar part of `U_j(t)` itself. The shell covariance is normalized
(`partialWick 1 = 1`), so the Gaussian vacuum normalization of the shell is not in this scalar
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: "the Gaussian vacuum normalization goes into the scalar separately"; it does not
depend on the sources). The subtracted scalar part of `U_j(t)` is the scalar carried over from the
previous scales, which is zero because the field-dependent outputs are normalized
(`logNormalized`). -/
noncomputable def gmt20SignedShellScalar (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (z : ℕ → ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (j : ℕ) (L : ℝ) (t : Fin m → ℂ) : ℂ :=
  let U := gmt20NativeShellInput P c L (z j) (gmt20SignedPotential P χUV c v u z Jhat j L t)
  let U₀ := gmt20NativeShellInput P c L (z j) (gmt20SignedPotential P χUV c v u z Jhat j L 0)
  Complex.log (scalarPart (partialWick (P.shellCovariance c L j (z j))
    (expTrunc (substitute U))) /
      scalarPart (partialWick (P.shellCovariance c L j (z j))
        (expTrunc (substitute U₀)))) - scalarPart U

/-! ### The plane scalars -/

/-- The plane scalar shell `ΔS_j^{ref}(J)` of the signed reference recursion on the profiles
with Fourier data `Jhat`: the mixed derivative at `t = 0` of the scalar shell on the torus of
period `L`, `L → ∞` (Lemma 5.51 [`lem:reference-terminal-tail`]: "the plane scalar shells of the signed reference
recursion"; order of limits "UV-first, then plane", `N → ∞` inside `gmt20SignedUVPotential`). -/
noncomputable def gmt20PlaneShellScalar (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (z : ℕ → ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (j : ℕ) : ℂ :=
  limUnder atTop fun L : ℝ =>
    gmt20MixedDerivative fun t => gmt20SignedShellScalar P χUV c v u z Jhat j L t

/-- The integrated ultraviolet scalar `S_UV^{ref}(J)`: the mixed derivative at `t = 0` of
`gmt20SignedUVScalar`, `L → ∞`. -/
noncomputable def gmt20PlaneUVScalar (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) : ℂ :=
  limUnder atTop fun L : ℝ =>
    gmt20MixedDerivative fun t => gmt20SignedUVScalar P χUV c v u Jhat L t

/-! ### Consistency with the zero-source recursion -/

theorem gmt20SignedUVSourceTerm_zero (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) :
    gmt20SignedUVSourceTerm P χUV L N Jhat 0 = 0 := by
  simp [gmt20SignedUVSourceTerm]

/-- At `t = 0` the sourced weight is the weight of `gmt20NativeUVWeight`. -/
theorem gmt20SignedUVWeight_zero (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (N : ℤ) :
    gmt20SignedUVWeight P χUV c v u Jhat L N 0 = gmt20NativeUVWeight P χUV c v u L N := by
  simp [gmt20SignedUVWeight, gmt20NativeUVWeight, gmt20SignedUVSourceTerm_zero]

/-- At `t = 0` the ultraviolet step is `gmt20NativeUVRestart`. -/
theorem gmt20SignedUVPotential_zero (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) :
    gmt20SignedUVPotential P χUV c v u Jhat L 0 = gmt20NativeUVRestart P χUV c v u L := by
  simp [gmt20SignedUVPotential, gmt20NativeUVRestart, gmt20SignedUVWeight_zero]

/-- With the normalization sequence of the zero-source flow, the signed recursion at `t = 0`
is `gmt20NativePotential`: the sources are formal perturbations of the zero-source flow. -/
theorem gmt20SignedPotential_zero (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (j : ℕ) (L : ℝ) :
    gmt20SignedPotential P χUV c v u (gmt20NativeScalarRatios P χUV c v u) Jhat j L 0 =
      gmt20NativePotential P χUV c v u j L := by
  induction j generalizing L with
  | zero => exact gmt20SignedUVPotential_zero P χUV c v u Jhat L
  | succ j ih =>
    have h : ∀ L' : ℝ, gmt20SignedPotential P χUV c v u (gmt20NativeScalarRatios P χUV c v u)
        Jhat j L' 0 = gmt20NativePotential P χUV c v u j L' := ih
    simp only [gmt20SignedPotential, gmt20NativePotential, h, gmt20NativeScalarRatios]

end TiltedIsing.Impl.Reference
