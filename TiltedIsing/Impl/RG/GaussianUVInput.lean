-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputsPairs
import Mathlib.Tactic

/-!
# `lem:gaussian-uv-input` at the concrete objects of the run (statement layer)

Statement only (no proof). `lem:gaussian-uv-input` (statement Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.49 [`lem:gaussian-uv-input`]), at the native reference run of `D: AdaptedInfraredCutoffData`: the
parameters `P = packet7C3Parameters D`, the UV profile `packet7C3UVProfile`, the scale-zero
radius `c₀ = packet7InitialRadius D`, the potential `packet7Gaussian` and the finite-cutoff UV
weight `gmt20SignedUVWeight` of `SignedReferenceShells.lean`.

## What is stated here, and what is not

The printed lemma bounds position-space ORDERED KERNELS `W^{h,M,L}_{f,m}` of the logarithm on an
UNRESTRICTED background Grassmann field. For `f = 0` the kernel is determined by the source
derivatives (the objects have no background ambiguity); for `f ≥ 2` a position-space kernel
is not determined by the restricted-mode `Alg` coefficients, and no such kernel exists at
the objects. The `f = 0, m = 2` kernel convolved with `v` is the matrix `Y` of the proof
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]: `Y = v_L * ∂_J² V(0,0)`); `Ŷ/v̂` is what consumes (the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]). This file states, at the objects, exactly the clauses on `Y`:

* `Packet8UVYBoundAt` -- the uniform weighted bound of the majorant `∑_r γ^r ‖[u^r] Y‖_w` with the
 weight `(1 + diam X)² exp(c ℓ₁(X))` (eq. (5.65) [`eq:reference-uv-endpoint`] and the norm Lemma 5.49 [`lem:gaussian-uv-input`]), which the
 proof gives for `Y` at `h = 0` (`Y(0)` via the smoothed bubble, the proof of Lemma 5.49 [`lem:gaussian-uv-input`]; coupling-order
 induction, the proof of Lemma 5.49 [`lem:gaussian-uv-input`]);
* `Packet8UVYLimits` -- convergence of `Y` first as `M → ∞`, then locally as `L → ∞`, in a smaller
 weighted norm (Lemma 5.49 [`lem:gaussian-uv-input`]: "The quadratic scalar at the starting scale obeys the same
 convergence after convolution in one variable with `v`").

## Conventions (HEURISTIC readings)

(a) *Coordinates.* The lemma is in canonical coordinates `x' = 𝓜ᵀ x`, `p' = 𝓜⁻¹ p` on the SQUARE
antiperiodic torus `ℝ² / L ℤ²` (§5.7.1 [`sec:sharp-source-flow`]: "square antiperiodic reference tori in `x'`"); the
 modes are `adaptedMode L n = (2π/L)(n + (1/2,1/2))` (`GMT20FiniteModelParameters.lean`),
the physical momentum is `k = 𝓜 p'` (`modeMomentum`). Positions below are canonical positions, the
transfer momenta are `(2π/L) n`, `n ∈ ℤ²`; the physical transfer momentum of the sources is
`P.chart ((2π/L) n)` (`packet8UVTransfer`). This is the adapted torus `Λ = (𝓜ᵀ)⁻¹ L ℤ²` of the (D1), with no square periodization in physical coordinates.
(b) *Length unit.* The lemma's units put the first infrared cutoff at one (§5.7.1 [`sec:sharp-source-flow`]). Its
plateau radius in the run is `s₀ / √Δ = d⋆ / √Δ` (`packet9_irCutoff_alignment`); the lemma's
length is therefore `ς` times the canonical length, `ς = packet8UVLengthUnit D`, and the lemma's
`L ≥ 8` is `8 ≤ ς L` (`packet8UVTorusSize`). The weight `(1 + diam X)² exp(c ℓ₁(X))` of a pair
`{0, z}` has `diam = ς |z|` and `ℓ₁ = √(ς |z|)` (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]; on the centered cell
`[-L/2, L/2)²` the Euclidean norm of `z` is the shortest torus distance). The Gaussian width of the
lemma ranging in a compact set (§5.7.1 [`sec:sharp-source-flow`]) is the fixed width of `packet7Gaussian` at the fixed
`D`; the constants below depend on `D`.
(c) *Normalization.* The source data are the insertion `gmt20NativeProfileInsertion`
(`(Z L⁴)⁻¹ ∑ Ĵ(k_d - k_a) φ⁺_a φ⁻_d`), a plane wave `e^{i k₀·x}` being `Ĵ(k) = L² δ_{k,k₀}`
(`gmt20NativeProfileInsertion_const`). Fixed positive `D`-dependent factors (`Z`, `Δ`-powers of
§5.7.1 [`sec:sharp-source-flow`]) change `C` but no clause.
(d) *Cutoff grid.* The UV cutoff is `χ_N = χ(2^{-N} |·|)` with radius `2^{N+1}`; the lemma's
scale `M` has plateau `2^M` relative to the unit first cutoff. The bounds are stated for all
integers `N` with `c₀ ≤ 2^{N+1}` (the band is nonempty); this is the lemma's `0 ≤ M` when `ς` is a
power of two, and otherwise one extra partial shell, which the scale induction absorbs (HEURISTIC).
(e) *Coupling.* The kernels are the coefficients `[u^r]` of the finite-cutoff functions of the
complex coupling `u` at `u = 0`, `[u^r] f = (r!)⁻¹ f^{(r)}(0)`; at finite `(L, N)` the dependence
on `u` is analytic near `0` (the zero-coupling weight is `1`). `‖·‖_γ` is the majorant
`∑_r γ^r ‖[u^r] ·‖_w` (eq. (5.65) [`eq:reference-uv-endpoint`]). The bound is in `ℝ≥0∞` (a non-integrable kernel has norm
`⊤`, never the junk value `0`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock

noncomputable section

/-! ### The length unit, the torus size, the weight -/

/-- The lemma's length unit `ς = d⋆ / √Δ`: the plateau radius of the first infrared cutoff in the
canonical momentum of the run (convention (b)). -/
def packet8UVLengthUnit (D : AdaptedInfraredCutoffData) : ℝ :=
  D.shell.dStar.val / Real.sqrt (referenceLatticeOrientedMatrix D).det

/-- The torus size `ς L` in the lemma's units; the lemma assumes `L ≥ 8` (Lemma 5.49 [`lem:gaussian-uv-input`]). -/
def packet8UVTorusSize (D : AdaptedInfraredCutoffData) (L : ℝ) : ℝ :=
  packet8UVLengthUnit D * L

/-- The weight `(1 + diam X)² exp(c ℓ₁(X))` of the pair `X = {0, z}` of canonical positions on
the centered cell (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]): `diam = ς |z|`, `ℓ₁ = √(ς |z|)`. -/
def packet8UVPairWeight (D : AdaptedInfraredCutoffData) (c : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + packet8UVLengthUnit D * GMT20Parameters.planeNorm z) ^ 2 *
    Real.exp (c * Real.sqrt (packet8UVLengthUnit D * GMT20Parameters.planeNorm z)))

/-- The weighted total variation per unit translation volume of a two-point kernel `Y` on the
torus of side `L`: the integral over the relative position `z` in the centered cell
(Lemma 5.49 [`lem:gaussian-uv-input`]: "the integral in the relative field and source positions with one occurrence
fixed"). -/
def packet8UVPairNorm (D : AdaptedInfraredCutoffData) (c L : ℝ) (Y : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in Set.Ico (-(L / 2)) (L / 2) ×ˢ Set.Ico (-(L / 2)) (L / 2),
    ‖Y z‖ₑ * packet8UVPairWeight D c z

/-! ### The finite-cutoff reference objects -/

/-- The physical transfer momentum `P.chart ((2π/L) n)` of the torus label `n ∈ ℤ²`: the
difference `modeMomentum L d - modeMomentum L a` of two antiperiodic modes with `d - a = n`. -/
def packet8UVTransfer (D : AdaptedInfraredCutoffData) (L : ℝ) (n : ℤ × ℤ) : ℝ × ℝ :=
  (packet7C3Parameters D).chart (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ))

/-- The Fourier data `L² δ_{w,w₀} δ_{k,k₀}` of the plane-wave density profile `e^{i k₀·x}` of
chirality `w₀` (convention (c)). -/
def packet8UVPlaneWave (L : ℝ) (w₀ : ℤˣ) (k₀ : ℝ × ℝ) : ℤˣ → ℝ × ℝ → ℂ :=
  fun w k => if w = w₀ ∧ k = k₀ then (L : ℂ) ^ 2 else 0

/-- The finite-cutoff logarithm `t ↦ log [Z^{UV}_{L,N}(u, ∑ t_i J_i) / Z^{UV}_{L,N}(u, 0)]` of the
UV step of the native reference run of `D` at the coupling `u` (the term under the `limUnder` of
`gmt20SignedUVScalar`, `packet8UVScalarN_limUnder`), for the sources with Fourier data `Jhat`. -/
def packet8UVScalarN (D : AdaptedInfraredCutoffData) (u : ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (N : ℤ) : (Fin m → ℂ) → ℂ :=
  fun t => Complex.log
    (scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian u Jhat L N t) /
      scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian u Jhat L N 0))

/-- `gmt20SignedUVScalar` at the native run is the `N → ∞` value (`limUnder`) of
`packet8UVScalarN`. -/
theorem packet8UVScalarN_limUnder (D : AdaptedInfraredCutoffData) (u : ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (t : Fin m → ℂ) :
    gmt20SignedUVScalar (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian u Jhat L t =
      limUnder atTop (fun N : ℤ => packet8UVScalarN D u Jhat L N t) := rfl

/-- The Fourier coefficient at the transfer momentum `(2π/L) n` of the finite-cutoff UV
two-density function `W^{0,N,L}_{0,2}` of chiralities `(ω₁, ω₂)`: `L⁻²` times the mixed
derivative at `t = 0` of `packet8UVScalarN` for the plane-wave sources `e^{-i k_n·x}` (chirality
`ω₁`) and `e^{+i k_n·x}` (chirality `ω₂`), `k_n = packet8UVTransfer D L n`. In position space it is
`Ŵ(q) = ∫_cell W(z) e^{-i q·z} dz` with `W(x - y) = ⟨ρ_{ω₁}(x); ρ_{ω₂}(y)⟩` the connected
two-density function of the UV band at the coupling `u` (this includes the free bubble and, in the
plane limit, the contact term). -/
def packet8UVTwoDensity (D : AdaptedInfraredCutoffData) (u : ℂ) (L : ℝ) (N : ℤ) (ω₁ ω₂ : ℤˣ)
    (n : ℤ × ℤ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ * gmt20MixedDerivative
    (packet8UVScalarN D u
      ![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
        packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)] L N)

/-- The matrix entry `Ŷ_{ω₁ω₂}(q) = v̂(q) Ŵ_{ω₁ω₂}(q)` at the canonical transfer momentum
`q = (2π/L) n`, with `v̂ = packet7Gaussian.fourier` (the Gaussian `π⁻¹ e^{-|y|²}` of the adapted
coordinates, `v̂(q) = e^{-|q|²/4}`): the Fourier coefficient of `Y = v_L * W_{0,2}`, the matrix of
the proof (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). Its inverse `Ŵ = Ŷ / v̂` is the quadratic UV scalar of the lemma
(the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]). -/
def packet8UVYhat (D : AdaptedInfraredCutoffData) (u : ℂ) (L : ℝ) (N : ℤ) (ω₁ ω₂ : ℤˣ)
    (n : ℤ × ℤ) : ℂ :=
  packet7Gaussian.fourier (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ)) *
    packet8UVTwoDensity D u L N ω₁ ω₂ n

/-- The coefficient `[u^r] Ŷ_{ω₁ω₂}(q_n) = (r!)⁻¹ ∂_u^r Ŷ|_{u=0}` (convention (e)). -/
def packet8UVYcoeff (D : AdaptedInfraredCutoffData) (r : ℕ) (L : ℝ) (N : ℤ) (ω₁ ω₂ : ℤˣ)
    (n : ℤ × ℤ) : ℂ :=
  ((r.factorial : ℂ))⁻¹ * iteratedDeriv r (fun u : ℂ => packet8UVYhat D u L N ω₁ ω₂ n) 0

/-- A box of torus labels containing every transfer `n = d - a` of two active modes of the UV
cutoff `N`: the active modes have `|(2π/L)(a_i + 1/2)| ≤ 2^{N+1}` (`gmt20NativeUVRadius`), so
`|n_i| ≤ L 2^{N+1}/π + 1 ≤ ⌈L 2^{N+2}⌉ + 1`. The Fourier coefficients of every two-density
function vanish outside the box; the finite sum over the box replaces a `tsum` (which could be a
junk `0` if the coefficients were not summable). -/
def packet8UVBox (L : ℝ) (N : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(⌈L * (2 : ℝ) ^ (N + 2)⌉ + 1)) (⌈L * (2 : ℝ) ^ (N + 2)⌉ + 1) ×ˢ
    Finset.Icc (-(⌈L * (2 : ℝ) ^ (N + 2)⌉ + 1)) (⌈L * (2 : ℝ) ^ (N + 2)⌉ + 1)

/-- The kernel `[u^r] Y^{0,N,L}_{ω₁ω₂}(z) = L⁻² ∑_n [u^r] Ŷ(q_n) e^{i q_n·z}` on the torus, as a
function of the canonical relative position `z` (Fourier series on the square torus of side `L`,
the sum over `packet8UVBox`). -/
def packet8UVYkernel (D : AdaptedInfraredCutoffData) (r : ℕ) (L : ℝ) (N : ℤ) (ω₁ ω₂ : ℤˣ)
    (z : ℝ × ℝ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ * ∑ n ∈ packet8UVBox L N, packet8UVYcoeff D r L N ω₁ ω₂ n *
    Complex.exp (Complex.I *
      ((2 * Real.pi / L * ((n.1 : ℝ) * z.1 + (n.2 : ℝ) * z.2) : ℝ) : ℂ))

/-- The majorant `‖Y^{0,N,L}_{ω₁ω₂}‖_γ = ∑_r γ^r ‖[u^r] Y^{0,N,L}_{ω₁ω₂}‖_w` (eq. (5.65) [`eq:reference-uv-endpoint`]) of
the weight exponent `c`. -/
def packet8UVYMajorant (D : AdaptedInfraredCutoffData) (c γ L : ℝ) (N : ℤ) (ω₁ ω₂ : ℤˣ) :
    ℝ≥0∞ :=
  ∑' r : ℕ, ENNReal.ofReal γ ^ r * packet8UVPairNorm D c L (packet8UVYkernel D r L N ω₁ ω₂)

/-! ### The clauses on `Y` -/

/-- **Formal bridge (not printed).** At every `(L, N)` and torus label the finite-cutoff
logarithm of the two plane-wave sources is jointly analytic in the coupling and the two source
variables at `0`. It holds because the weight is polynomial in `(u, t)` and equals `1` at `0`; it
makes the iterated derivatives of `packet8UVYcoeff` and `gmt20MixedDerivative` honest (a
non-differentiable function would give the junk value `0`, and the bounds below could then hold
vacuously). -/
def Packet8UVScalarJointAnalytic (D : AdaptedInfraredCutoffData) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (N : ℤ) (ω₁ ω₂ : ℤˣ) (n : ℤ × ℤ),
    AnalyticAt ℂ (fun p : ℂ × (Fin 2 → ℂ) => packet8UVScalarN D p.1
      ![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
        packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)] L N p.2) 0

/-- **Uniform weighted bound on `Y` with the constants `c, γ, C`** (Lemma 5.49 [`lem:gaussian-uv-input`], with the
proof's smoothed-bubble estimate at `u = 0` (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]) and coupling-order induction
the proof of Lemma 5.49 [`lem:gaussian-uv-input`], giving `y ≤ C' 2^{-2h}` at `h = 0`): for every torus of size `ς L ≥ 8`
and every UV cutoff `N` with `c₀ ≤ 2^{N+1}` the majorant of every entry of `Y^{0,N,L}` is at most
`C`. The bound for `Y` is read from the PROOF (the printed estimate `eq:reference-uv-endpoint` is
for `f ≥ 2`; `Y` is the convolved `f = 0, m = 2` kernel). -/
def Packet8UVYBoundAt (D : AdaptedInfraredCutoffData) (c γ C : ℝ) : Prop :=
  ∀ L : ℝ, 8 ≤ packet8UVTorusSize D L → ∀ N : ℤ,
    packet7InitialRadius D ≤ gmt20NativeUVRadius N → ∀ ω₁ ω₂ : ℤˣ,
      packet8UVYMajorant D c γ L N ω₁ ω₂ ≤ ENNReal.ofReal C

/-- **Limits of `Y`** (Lemma 5.49 [`lem:gaussian-uv-input`]): with the weight exponent `c` of the bound, for a
smaller exponent `c' ∈ (0, c)` the coefficient kernels `[u^r] Y^{0,N,L}_{ω₁ω₂}` converge, first as
`N → ∞` at fixed `L` (to `YL`, in the `c'`-norm on the torus), and then locally as `L → ∞`
(`YL` to a plane kernel `Yinf`, in the `c'`-norm on every disc `|z| ≤ R`). The limit kernels are
pinned by the two `Tendsto` clauses. Stated for the coefficients `[u^r]` (the evaluation at an
actual coupling is a consumer step). -/
def Packet8UVYLimits (D : AdaptedInfraredCutoffData) (c : ℝ) : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ c' < c ∧
    ∃ (YL : ℝ → ℤˣ → ℤˣ → ℕ → ℝ × ℝ → ℂ) (Yinf : ℤˣ → ℤˣ → ℕ → ℝ × ℝ → ℂ),
      (∀ L : ℝ, 8 ≤ packet8UVTorusSize D L → ∀ (ω₁ ω₂ : ℤˣ) (r : ℕ),
        Tendsto (fun N : ℤ => packet8UVPairNorm D c' L
          (fun z => packet8UVYkernel D r L N ω₁ ω₂ z - YL L ω₁ ω₂ r z)) atTop (𝓝 0)) ∧
      ∀ (ω₁ ω₂ : ℤˣ) (r : ℕ) (R : ℝ), 0 < R →
        Tendsto (fun L : ℝ => ∫⁻ z in {z : ℝ × ℝ | GMT20Parameters.planeNorm z ≤ R},
          ‖YL L ω₁ ω₂ r z - Yinf ω₁ ω₂ r z‖ₑ * packet8UVPairWeight D c' z) atTop (𝓝 0)

/-- **`lem:gaussian-uv-input`, the clauses on `Y = v * W_{0,2}`, at the native reference run of
`D`** (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]; conventions (a)--(e) of the module docstring): the formal analyticity
bridge, the uniform weighted bound and the two-step limit, with the SAME weight exponent `c`.
NOT PROVEN. The other clauses of the lemma are not stated here (module docstring). -/
def Packet8GaussianUVInput (D : AdaptedInfraredCutoffData) : Prop :=
  Packet8UVScalarJointAnalytic D ∧
    ∃ c γ C : ℝ, 0 < c ∧ 0 < γ ∧ 0 < C ∧ Packet8UVYBoundAt D c γ C ∧ Packet8UVYLimits D c

/-- **The lemma on a family of reference runs with the constants before the run**
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]: "The Gaussian weighted norms and the chart matrices are bounded on the fixed
compact parameter set, so the resulting coupling threshold is uniform there"): one `c, γ, C` for
every run `D i`, `i ∈ S`. This is what the large-`β` placement needs (the native run depends on
`β, x, y, w`); the printed statement is per run, the uniformity is the last sentence of the
PROOF. NOT PROVEN. -/
def Packet8GaussianUVInputOn {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (S : Set ι) : Prop :=
  (∀ i ∈ S, Packet8UVScalarJointAnalytic (D i)) ∧
    ∃ c γ C : ℝ, 0 < c ∧ 0 < γ ∧ 0 < C ∧
      ∀ i ∈ S, Packet8UVYBoundAt (D i) c γ C ∧ Packet8UVYLimits (D i) c

theorem Packet8GaussianUVInputOn.input {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {S : Set ι}
    (h : Packet8GaussianUVInputOn D S) {i : ι} (hi : i ∈ S) : Packet8GaussianUVInput (D i) := by
  obtain ⟨hA, c, γ, C, hc, hγ, hC, hb⟩ := h
  exact ⟨hA i hi, c, γ, C, hc, hγ, hC, hb i hi⟩

end

end TiltedIsing.Impl.RG.Weak51
