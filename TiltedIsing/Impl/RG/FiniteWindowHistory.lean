-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
public import TiltedIsing.Impl.RG.SignedReferenceShells
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
import Mathlib.Tactic

/-! # Finite-window history and telescope

This module formalizes the zero-source finite-window history, sourced recursion, scalar telescope,
and UV-first bridge. The regularity conditions
needed to interpret the displayed derivatives are conclusions of the finite statement. Source: the proof of Lemma 5.51 [`lem:reference-terminal-tail`], and the proof of Proposition 5.56 [`prop:smooth-source-cumulants`].
-/

@[expose] public section

open Classical Filter MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped BigOperators MvPowerSeries SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The native continuum field at auxiliary period `B`, chirality `a.2`, and plane point `x`.
The physical window `(w.L,w.M)` remains fixed in the coefficient measure. -/
@[expose] noncomputable def field (c B : ℝ) (a : Bool × Bool) (x : ℝ × ℝ) :
    Alg (irDim c B) :=
  (B : ℂ)⁻¹ ^ 2 • ∑ n ∈ irModes c B,
    Complex.exp ((if a.2 then -Complex.I else Complex.I) * (dot (adaptedMode B n) x : ℂ)) •
      phiMode c B (!a.2) n (if a.1 then 1 else -1)

/-- One coefficient of the auxiliary-period seed, obtained by integrating the product of native
fields against the lifted finite-window coefficient measure. -/
@[expose] noncomputable def seedCoeff (w : Window) (B : ℝ) (r : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) : ℂ :=
  let c := packet7InitialRadius w.D
  if h : 0 < S.card then
    let o : Fin S.card := ⟨0,h⟩
    ∑ β : Fin S.card → Bool × Bool, ∫ y in Set.Ioc (-(B/2)) (B/2),
      ∫ z in Set.Ioc (-(B/2)) (B/2), ∫ᵛ x, (basis _).repr
        ((List.ofFn fun i => field c B (β i) (x (.inl i) + (y,z))).prod) S
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl o)).plane]
  else 0

/-- The seed interaction at auxiliary period `B`, with coefficients supplied by the one fixed
finite-window lift. -/
@[expose] noncomputable def seed (w : Window) (g B : ℝ) :
    Alg (irDim (packet7InitialRadius w.D) B) :=
  ∑ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)),
    (∑' r : ℕ, (g : ℂ)^r * seedCoeff w B r S) • basis _ S

/-- One finite Grassmann Gaussian integration step. -/
@[expose] noncomputable def integrate {n : ℕ} (C : Fin n → ℂ) (V : Alg n) : Alg n :=
  partialWick C (expTrunc (substitute V))

/-- The native absorbed shell integration at scale `j` with scalar jet `z`. -/
@[expose] noncomputable def step (w : Window) (B : ℝ) (j : ℕ) (z : ℂ)
    (V : Alg (irDim (packet7InitialRadius w.D) B)) : Alg (irDim (packet7InitialRadius w.D) B) :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  integrate (P.shellCovariance c B j z) (gmt20NativeShellInput P c B z V)

/-- The zero-source auxiliary-period history, whose local values select its own scalar ratios.
Only the auxiliary period `B` is sent to infinity to evaluate those values; the physical window is
retained by the seed lift. -/
@[expose] noncomputable def ordinary (w : Window) (g : ℝ) :
    ℕ → (B : ℝ) → Alg (irDim (packet7InitialRadius w.D) B)
  | 0 => seed w g
  | j+1 => fun B =>
      let P := packet7C3Parameters w.D
      let c := packet7InitialRadius w.D
      let V := ordinary w g j
      logNormalized (step w B j (P.scalarRatio (limitLocalValues c V)) (V B))

/-- The limiting local readouts of the zero-source history at scale `j`. -/
@[expose] noncomputable def localAt (w : Window) (g : ℝ) (j : ℕ) :=
  limitLocalValues (packet7InitialRadius w.D) (ordinary w g j)

/-- The finite-window scalar ratio selected from the full local quadratic jet. -/
@[expose] noncomputable def zAt (w : Window) (g : ℝ) (j : ℕ) : ℂ :=
  (packet7C3Parameters w.D).scalarRatio (localAt w g j)

abbrev Fourier (m : ℕ) := Fin m → ℤˣ → ℝ × ℝ → ℂ

/-- The finite-window sourced history: the finite-`M` UV integral followed by the shell steps with
the ratios selected by the same finite-window zero-source history. -/
@[expose] noncomputable def W (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) :
    ℕ → (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)
  | 0 => fun t => gmt20SignedUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
      (packet7InitialRadius w.D) packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) t
  | j+1 => fun t => step w w.L j (zAt w g j) (logNormalized (W w g F j t))

/-- The normalized scalar logarithm of a sourced algebra-valued partition. -/
@[expose] noncomputable def logRatio {m n : ℕ}
    (A : (Fin m → ℂ) → Alg n) (t : Fin m → ℂ) : ℂ :=
  Complex.log (scalarPart (A t) / scalarPart (A 0))

/-- The scalar increment of shell `j`, after removing the scalar part of its field input. -/
@[expose] noncomputable def shell (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ) (t : Fin m → ℂ) : ℂ :=
  let P := packet7C3Parameters w.D
  logRatio (W w g F (j+1)) t - scalarPart
    (gmt20NativeShellInput P (packet7InitialRadius w.D) w.L (zAt w g j)
      (logNormalized (W w g F j t)))

/-- The finite terminal covariance below scale `H`, in the field units of the current history. -/
@[expose] noncomputable def low (w : Window) (H : ℕ)
    (i : Fin (irDim (packet7InitialRadius w.D) w.L)) : ℂ :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let a := (irEquiv c w.L).symm i
  (w.L : ℂ)^2 * (P.irCutoff c H (adaptedMode w.L a.1.1) : ℂ) /
    P.dispersion a.2 (P.modeMomentum w.L a.1.1)

/-- The terminal scalar after integrating all modes remaining below shell `H`. -/
@[expose] noncomputable def terminal (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℕ) : (Fin m → ℂ) → ℂ :=
  fun t => logRatio (fun u => integrate (low w H) (logNormalized (W w g F H u))) t

/-- The finite comparison shell list: ordinary shell derivatives occur before the chosen stop,
the terminal derivative occupies the stop, and all later entries vanish. In the finite theorem,
the comparison uses the joint stop (or an earlier cutoff when checking an intermediate telescope).
Source: the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. -/
@[expose] noncomputable def comparisonShell (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H j : ℕ) : ℂ :=
  if j < H then gmt20MixedDerivative (shell w g F j)
  else if j = H then gmt20MixedDerivative (terminal w g F H) else 0

/-- The joint terminal scale selected from the physical torus size. -/
@[expose] noncomputable def jointStop (w : Window) : ℕ :=
  Nat.log2 ⌊packet9TorusSize w.D w.L 0 / 8⌋₊

/-- The analytic scalar ratio of the actual finite full-cutoff partition. -/
@[expose] noncomputable def fullLogRatio (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) :
    (Fin m → ℂ) → ℂ :=
  fun t => Complex.log
    (gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
      (g : ℂ) F w.L (w.M : ℤ) t /
      gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
        (g : ℂ) F w.L (w.M : ℤ) 0)

/-- The finite-window facts needed for Taylor differentiation and scalar normalization. They are
conclusions of the telescope theorem, not hypotheses: density calibration is nonzero, seed
coefficients are summable at large auxiliary period, auxiliary local jets converge, finite,
sourced and terminal vacuum denominators and shell rescalings are nonzero, and the full, UV, shell
and terminal logarithms are analytic at zero. -/
@[expose] def ScalarHistoryRegularity (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℕ) : Prop :=
  (∀ ω : ℤˣ, packet9InitialDensity w.D g ω ≠ 0) ∧
  (∀ᶠ B : ℝ in atTop, ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)),
    Summable (fun r : ℕ => (g : ℂ) ^ r * seedCoeff w B r S)) ∧
  (∀ j ≤ H, LocalValuesConverge (packet7InitialRadius w.D) (ordinary w g j)) ∧
  gmt20FinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
      (g : ℂ) w.L (w.M : ℤ) ≠ 0 ∧
  (∀ j ≤ H, scalarPart (W w g F j 0) ≠ 0) ∧
  (∀ j < H, ∀ᶠ B : ℝ in atTop,
    scalarPart (step w B j (zAt w g j) (ordinary w g j B)) ≠ 0) ∧
  (∀ j < H, 1 + zAt w g j ≠ 0) ∧
  (∀ j < H, ∀ n : Fin (irDim (packet7InitialRadius w.D) w.L),
    1 + zAt w g j *
      ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
        (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm n).1.1) : ℂ) ≠ 0) ∧
  (∀ j < H, ∀ᶠ B : ℝ in atTop,
    ∀ n : Fin (irDim (packet7InitialRadius w.D) B),
      1 + zAt w g j *
        ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
          (adaptedMode B ((irEquiv (packet7InitialRadius w.D) B).symm n).1.1) : ℂ) ≠ 0) ∧
  scalarPart (integrate (low w H) (logNormalized (W w g F H 0))) ≠ 0 ∧
  AnalyticAt ℂ (fullLogRatio w g F) 0 ∧
  AnalyticAt ℂ (logRatio (W w g F 0)) 0 ∧
  (∀ j < H, AnalyticAt ℂ (logRatio (W w g F (j + 1))) 0 ∧
    AnalyticAt ℂ (shell w g F j) 0) ∧
  AnalyticAt ℂ (terminal w g F H) 0

/-- The finite scalar identity, with its Taylor and normalization obligations in the same domain:
the finite cumulant splits into the UV scalar, the first `H` scalar shells, and the terminal
integration. The small-coupling statement cannot be satisfied by an equality of junk derivatives
alone. -/
@[expose] def ExactAt (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℕ) : Prop :=
  ScalarHistoryRegularity w g F H ∧
    gmt20FiniteCutoffCumulant (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
      (g : ℂ) F w.L (w.M : ℤ) =
    gmt20MixedDerivative (logRatio (W w g F 0)) +
      ∑ j ∈ Finset.range (H + 1), comparisonShell w g F H j

/-- The finite scalar identity specialized to the profile and calibrated density.
The nonzero density calibration is part of `ScalarHistoryRegularity` on this same coupling domain
(§5.7.1 [`sec:sharp-source-flow`]). -/
@[expose] def ExactAtProfiles (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H : ℕ) : Prop :=
  ExactAt w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) H

/-- For each fixed cutoff count, the joint ultraviolet-first and volume limit of a finite-window
readout. -/
@[expose] def ViaUV (D : AdaptedInfraredCutoffData) (H : ℕ)
    (v : (L : ℝ) → 0 < L → ℕ → ℂ) (p : ℂ) : Prop :=
  let a := fun L : ℝ => if h : 0 < L then v L h else fun _ => 0
  (∀ L, 8 ≤ packet9TorusSize D L H →
    Tendsto (a L) atTop (𝓝 (limUnder atTop (a L)))) ∧
  Tendsto (fun L => limUnder atTop (a L)) atTop (𝓝 p)

/-- The exact finite-window telescope statement, with the small-coupling radius chosen before the
source list and all physical cutoffs. It provides the telescope at every `H ≤ jointStop`, including
the physical comparison whose exposed `comparisonShell` list terminates at that joint stop and is
zero after it. The vacuum nonvanishing radius is a conclusion with this same radius. -/
@[expose] def Packet9FiniteWindowExactStatement (D : AdaptedInfraredCutoffData) : Prop :=
  ∃ g₀ : ℝ, 0 < g₀ ∧
    Packet9TerminalNormalization D g₀ ∧
    ∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (g : ℝ),
      |g| < g₀ → ∀ (L : ℝ) (hL : 0 < L) (M : ℕ),
        8 ≤ packet9TorusSize D L 0 →
        ∀ H : ℕ, H ≤ jointStop ⟨D, L, hL, M⟩ →
          ExactAtProfiles ⟨D, L, hL, M⟩ g J H

/-- Fixed-window UV-first convergence of the scalar ratios and shell derivatives, together with
the shell analyticity and limits needed by the plane comparison. -/
@[expose] def Packet9FiniteWindowViaUVAt (D : AdaptedInfraredCutoffData) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  (∀ H : ℕ, (∀ j : ℕ, j < H →
      ViaUV D H (fun L h M => zAt ⟨D, L, h, M⟩ g j)
        (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian (g : ℂ) j)) ∧
    (∀ j : ℕ, j < H →
      ViaUV D H (fun L h M => gmt20MixedDerivative (shell ⟨D, L, h, M⟩ g
        (packet9BareProfileFourier J (packet9InitialDensity D g)) j))
        (packet9PlaneShell D g J j))) ∧
  Packet9ShellAnalytic D g J ∧ Packet9PlaneShellLimits D g J

/-- The UV-first bridge with source-faithful profile ranges: unrestricted Schwartz lists for
`m ≥ 3`, and lists supported in the single ball `U` for `m = 2`. The radius `r₀` and coupling
radius are fixed before `m` and `g` (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). -/
@[expose] def Packet9FiniteWindowHistoryBridge (D : AdaptedInfraredCutoffData)
    (r₀ g₀ : ℝ) : Prop :=
  0 < r₀ ∧ 0 < g₀ ∧
    (∀ g : ℝ, |g| < g₀ →
      (∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 3 ≤ m →
        Packet9FiniteWindowViaUVAt D g J ∧ Packet9UVDerivFirstLimit D g J) ∧
      (∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 2 ≤ m →
        Packet9FourierSupportedIn r₀ J →
        Packet9FiniteWindowViaUVAt D g J ∧ Packet9UVDerivFirstLimit D g J ∧
          Packet9UVAnalytic D g J ∧ Packet9PlaneUVLimit D g J ∧
          ∀ L, 8 ≤ packet9TorusSize D L 0 →
            Tendsto (fun N : ℤ => packet9UVScalarDFAt D g J L N) atTop
              (𝓝 (packet9UVScalarAt D g J L))))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
