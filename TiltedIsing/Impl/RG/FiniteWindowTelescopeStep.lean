-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowNormalizedLogTelescope
import all TiltedIsing.Impl.RG.FiniteWindowNormalizedLogTelescope
public import TiltedIsing.Impl.RG.DressedReferenceParity
public import TiltedIsing.Impl.Reference.C3WardShellComposition
import all TiltedIsing.Impl.Reference.C3WardShellComposition
public import TiltedIsing.Impl.Reference.C3WardKineticCompensation
public import TiltedIsing.Impl.Reference.C3WardNativeAddition
import all TiltedIsing.Impl.Reference.C3WardDressedMoments
import all TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.Reference.C3WardCovariance
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import Mathlib.Tactic

/-! # One Gaussian step of the finite-window telescope

The terminal scalar `scalarPart (integrate (low w j) (logNormalized (W w g F j t)))` of
`FiniteWindowHistory` is related to the next one by the determinant of the kinetic
absorption, the scalar of the next history, and the next terminal scalar. The proof assembles the
finite Gaussian absorption, field rescaling and convolution of the C.3 Ward chain on the finite
carrier of the history. The guards on the scalar ratio are the regularity clauses of
`ScalarHistoryRegularity`, not smallness (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
-/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem packet9_retained_absorption_mode (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    (q : ℝ × ℝ) (D z : ℂ) (hL : (L : ℂ)^2 ≠ 0) (hD : D ≠ 0) (hz : 1 + z ≠ 0)
    (hg : 1 + z * (P.irCutoff c j q : ℂ) ≠ 0) :
    let χ := (P.irCutoff c j q : ℂ)
    χ / ((1 + z * χ) * (D / (L : ℂ)^2)) =
      (((L : ℂ)^2 * P.absorbedShell c j z q / D) +
        ((L : ℂ)^2 * (P.irCutoff c (j+1) q : ℂ) / D)) / (1 + z) := by
  intro χ
  rw [← add_div, ← mul_add, packet7C3AbsorbedShell_add_retained P c j z q hz]
  change χ / ((1 + z * χ) * (D / (L : ℂ)^2)) =
    (L : ℂ)^2 * (χ * (1 + z) / (1 + z * χ)) / D / (1 + z)
  field_simp [hg, hD, hz, hL]

/-- The finite Gaussian absorbs the kinetic counterterm and the field rescaling of one shell step.
The determinant is the product of the dressed denominators over the modes of the carrier. -/
theorem packet9_lowGaussian_step
    (w : Window) (j : ℕ) (z : ℂ) (hz : 1 + z ≠ 0)
    (hguard : ∀ i : Fin (irDim (packet7InitialRadius w.D) w.L),
      1 + z * ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
        (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.val) : ℂ) ≠ 0)
    (V : Alg (irDim (packet7InitialRadius w.D) w.L)) (hV : scalarPart V = 0)
    (hEven : ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ¬ Even S.card →
      (basis _).repr (V - localQuadratic (packet7InitialRadius w.D) w.L (fun _ => 0) (fun χ =>
        (z * Complex.I * (packet7C3Parameters w.D).sqrtDisc,
          -z * ((χ : ℤ) : ℂ) * (packet7C3Parameters w.D).sqrtDisc))) S = 0) :
    scalarPart (partialWick (low w j) (expTrunc (substitute V))) =
      (∏ i : Fin (irDim (packet7InitialRadius w.D) w.L),
        (1 + z * ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
          (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.val) : ℂ))) *
        scalarPart (partialWick
          ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j z +
            low w (j + 1))
          (expTrunc (substitute (gmt20NativeShellInput (packet7C3Parameters w.D)
            (packet7InitialRadius w.D) w.L z V)))) := by
  classical
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1 + z)⁻¹) (n := 2) (by decide)
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let m := irDim c w.L
  let χ (i : Fin m) : ℂ := (P.irCutoff c j (adaptedMode w.L ((irEquiv c w.L).symm i).1.val) : ℂ)
  let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
    (z * Complex.I * P.sqrtDisc, -z * ((χ : ℤ) : ℂ) * P.sqrtDisc))
  let p (i : Fin m) := (irEquiv c w.L).symm i
  let q (i : Fin m) := adaptedMode w.L (p i).1.val
  let d (i : Fin m) := P.dispersion (p i).2 (P.modeMomentum w.L (p i).1.val)
  let μ (i : Fin m) := d i / (w.L : ℂ)^2
  have hL₂ : (w.L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr w.pos.ne')
  have hd (i : Fin m) : d i ≠ 0 := P.dispersion_modeMomentum_ne_zero w.pos (p i).2 (p i).1.val
  have hμ (i : Fin m) : μ i ≠ 0 := div_ne_zero (hd i) hL₂
  have hC₀ : (fun i => χ i / μ i) = low w j := by
    funext i
    change χ i / (d i / (w.L : ℂ)^2) = (w.L : ℂ)^2 * χ i / d i
    rw [div_div_eq_mul_div, mul_comm (χ i)]
  let C := P.shellCovariance c w.L j z + low w (j + 1)
  have hC : Matrix.diagonal (fun i => χ i / ((1 + z * χ i) * μ i)) =
      a^2 • Matrix.diagonal C := by
    ext i k
    by_cases hik : i = k
    · subst k
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, ha]
      have h := packet9_retained_absorption_mode P c w.L j (q i) (d i) z hL₂ (hd i) hz (hguard i)
      refine h.trans ?_
      have hlow : low w (j + 1) i = (w.L : ℂ)^2 * (P.irCutoff c (j + 1) (q i) : ℂ) / d i := rfl
      change _ = (1 + z)⁻¹ * ((w.L : ℂ)^2 * P.absorbedShell c j z (q i) / d i + low w (j + 1) i)
      rw [hlow, div_eq_mul_inv, mul_comm]
    · simp [hik]
  have hmain := wardDressedMoment_of_covariance χ μ (low w j) C z a V K 1 hμ hguard hC₀ hC hV
    (scalarPart_localQuadratic c w.L _ _) (packet7C3WardKinetic_colourForm P c w.L z)
  have hR : torus (fun _ : Fin (4 * m) => a) (V - K) = gmt20NativeShellInput P c w.L z V := by
    rw [← packet7C3Ward_rescaleEven_eq_substitution a _ hEven, ha]
    rfl
  simp only [map_one, mul_one] at hmain
  rw [hR] at hmain
  exact hmain

/-- The terminal scalar at stop `j` is the dressed determinant times the next history scalar times
the terminal scalar at stop `j + 1`. -/
theorem packet9_terminalScalar_step (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (t : Fin m → ℂ) (hZ : scalarPart (W w g F j t) ≠ 0)
    (hZ' : scalarPart (W w g F (j + 1) t) ≠ 0) (hz : 1 + zAt w g j ≠ 0)
    (hguard : ∀ i : Fin (irDim (packet7InitialRadius w.D) w.L),
      1 + zAt w g j * ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
        (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.val) : ℂ) ≠ 0)
    (hEven : ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ¬ Even S.card →
      (basis _).repr (logNormalized (W w g F j t) -
        localQuadratic (packet7InitialRadius w.D) w.L (fun _ => 0) (fun χ =>
        (zAt w g j * Complex.I * (packet7C3Parameters w.D).sqrtDisc,
          -zAt w g j * ((χ : ℤ) : ℂ) * (packet7C3Parameters w.D).sqrtDisc))) S = 0) :
    scalarPart (integrate (low w j) (logNormalized (W w g F j t))) =
      (∏ i : Fin (irDim (packet7InitialRadius w.D) w.L),
        (1 + zAt w g j * ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
          (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.val) : ℂ))) *
        scalarPart (W w g F (j + 1) t) *
        scalarPart (integrate (low w (j + 1)) (logNormalized (W w g F (j + 1) t))) := by
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let V := logNormalized (W w g F j t)
  let S := gmt20NativeShellInput P c w.L (zAt w g j) V
  have hV : scalarPart V = 0 := scalarPart_logNormalized hZ
  have h1 := packet9_lowGaussian_step w j (zAt w g j) hz hguard V hV hEven
  have hexp : substitute (expTrunc S) = expTrunc (substitute S) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  have hW : W w g F (j + 1) t = partialWick (P.shellCovariance c w.L j (zAt w g j))
      (substitute (expTrunc S)) := by
    rw [hexp]
    rfl
  have hconv := packet7C3WardPartialWick_convolution_scalar
    (P.shellCovariance c w.L j (zAt w g j)) (low w (j + 1)) (expTrunc S)
  rw [← hW, hexp] at hconv
  have hnorm := integrate_logNormalized_scalarPart_eq_inv_mul (low w (j + 1)) (W w g F (j + 1) t) hZ'
  change scalarPart (partialWick (low w j) (expTrunc (substitute V))) = _
  rw [h1, ← hconv, hnorm]
  field_simp

/-- The full finite partition is the scale-zero Gaussian integral of the zeroth history: the first
covariance split of the finite cutoff (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet9_fullPartition_eq_zeroStop (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (t : Fin m → ℂ) :
    gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
        (g : ℂ) F w.L (w.M : ℤ) t =
      scalarPart (partialWick (low w 0) (substitute (W w g F 0 t))) := by
  classical
  let N : ℤ := w.M
  let b := gmt20NativeUVRadius N
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) w.L N +
    gmt20SignedUVSourceTerm P packet7C3UVProfile w.L N F t
  let Y := expTrunc V
  let Fb := gmt20NativeUVBareColourMap (irDim b w.L)
  have h := packet7C3WardNativeGaussian_addition w.D w.L N (Fb Y)
  dsimp only at h
  rw [ward_substitute_bareColour] at h
  have hexp : substitute Y = expTrunc (substitute V) := by
    simp only [Y, expTrunc, map_sum, map_smul, map_pow]
  have hcov : (fun i : Fin (irDim b w.L) =>
      gmt20NativeUVCovariance P packet7C3UVProfile c w.L N i +
        packet7C3WardRetainedModeCovariance w.D w.L ((irEquiv b w.L).symm i).1.val
          ((irEquiv b w.L).symm i).2) = gmt20NativeFullCovariance P packet7C3UVProfile w.L N := by
    funext i
    rw [retainedModeCovariance_eq_cutoff w.D w.L w.pos,
      gmt20NativeFullCovariance_eq_uv_add_scaleZero P packet7C3UVProfile c w.L N i]
    rfl
  have hvac := partialWick_vacuum_moment (gmt20NativeFullCovariance P packet7C3UVProfile w.L N) Y 1
  rw [pow_one, pow_one] at hvac
  rw [hexp] at h
  rw [hcov] at h
  have hZ : gmt20SignedFinitePartition P packet7C3UVProfile packet7Gaussian (g : ℂ) F w.L N t =
      scalarPart (partialWick (gmt20NativeFullCovariance P packet7C3UVProfile w.L N)
        (substitute Y)) := by
    rw [hexp]
    rfl
  rw [hZ, hvac, ← h]
  rfl

private theorem packet9TS_profileInsertion_even (P : GMT20Parameters) (L : ℝ) (N : ℤ)
    (J : ℤˣ → ℝ × ℝ → ℂ) :
    Packet9ReferenceEven (gmt20NativeProfileInsertion P packet7C3UVProfile L N J) := by
  classical
  simp only [Packet9ReferenceEven, gmt20NativeProfileInsertion, map_smul, map_sum, map_mul]
  refine congrArg (fun V : Alg (irDim (gmt20NativeUVRadius N) L) =>
    (((P.Z : ℂ) * (L : ℂ)^4)⁻¹) • V) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp [phiMode_odd]

/-- Every sourced history value of the finite window is even. -/
theorem packet9_history_even (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ) (t : Fin m → ℂ) : Packet9ReferenceEven (W w g F j t) := by
  induction j with
  | zero =>
      change Packet9ReferenceEven (gmt20NativeRestrictModes _ _ _
        (partialWick _ (expTrunc (substitute (gmt20NativeUVVertex (packet7C3Parameters w.D)
          packet7C3UVProfile packet7Gaussian (g : ℂ) w.L (w.M : ℤ) +
          gmt20SignedUVSourceTerm (packet7C3Parameters w.D) packet7C3UVProfile w.L (w.M : ℤ)
            F t)))))
      apply restrict_even
      apply packet9ReferenceWick_even
      apply packet9ReferenceExpTrunc_even
      apply packet9ReferenceSubstitute_even
      have hs : Packet9ReferenceEven (gmt20SignedUVSourceTerm (packet7C3Parameters w.D)
          packet7C3UVProfile w.L (w.M : ℤ) F t) := by
        unfold Packet9ReferenceEven gmt20SignedUVSourceTerm
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show parityMap _ (gmt20NativeProfileInsertion (packet7C3Parameters w.D)
            packet7C3UVProfile w.L (w.M : ℤ) (F i)) = _ from
          packet9TS_profileInsertion_even _ _ _ _]
      unfold Packet9ReferenceEven at hs ⊢
      rw [map_add, hs, uvVertex_even w.D g w.L (w.M : ℤ)]
  | succ k ih =>
      simp only [W, step, integrate]
      exact packet9ReferenceWick_even _ (packet9ReferenceExpTrunc_even
        (packet9ReferenceSubstitute_even
          (packet9ReferenceShellInput_even w.D w.L (zAt w g k) (normalizedLog_even ih))))

private theorem packet9TS_even_repr {n : ℕ} {X : Alg n} (hX : Packet9ReferenceEven X)
    (S : Finset (Fin (4 * n))) (hS : ¬ Even S.card) : (basis n).repr X S = 0 := by
  have h : ((basis n).coord S).comp (parityMap (Gen n)).toLinearMap =
      ((-1 : ℂ) ^ S.card) • (basis n).coord S := by
    apply (basis n).ext
    intro T
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, parity_basis, map_smul,
      LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hTS : T = S
    · subst hTS; simp
    · simp [hTS, eq_comm]
  have h2 := LinearMap.congr_fun h X
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
    smul_eq_mul] at h2
  change (basis n).repr (parityMap (Gen n) X) S = _ at h2
  have hX' : parityMap (Gen n) X = X := hX
  rw [hX'] at h2
  have hodd : (-1 : ℂ) ^ S.card = -1 := (Nat.not_even_iff_odd.mp hS).neg_one_pow
  rw [hodd] at h2
  change (basis n).repr X S = -1 * (basis n).repr X S at h2
  linear_combination (1 / 2 : ℂ) * h2

/-- Kinetic subtraction preserves the absence of odd exterior coordinates of the history. -/
theorem packet9_history_kineticEven (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ) (t : Fin m → ℂ) :
    ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ¬ Even S.card →
      (basis _).repr (logNormalized (W w g F j t) -
        localQuadratic (packet7InitialRadius w.D) w.L (fun _ => 0) (fun χ =>
        (zAt w g j * Complex.I * (packet7C3Parameters w.D).sqrtDisc,
          -zAt w g j * ((χ : ℤ) : ℂ) * (packet7C3Parameters w.D).sqrtDisc))) S = 0 := by
  intro S hS
  apply packet9TS_even_repr _ S hS
  unfold Packet9ReferenceEven
  rw [map_sub]
  have h1 := normalizedLog_even (packet9_history_even w g F j t)
  have h2 := localQuadratic_even (packet7InitialRadius w.D) w.L (fun _ => 0) (fun χ =>
        (zAt w g j * Complex.I * (packet7C3Parameters w.D).sqrtDisc,
          -zAt w g j * ((χ : ℤ) : ℂ) * (packet7C3Parameters w.D).sqrtDisc))
  unfold Packet9ReferenceEven at h1 h2
  rw [h1, h2]

/-! ### Assembly of the finite telescope -/

/-- The regularity that the finite telescope uses, and nothing else: the vacuum scalar of each
history through stop `H` does not vanish, the shell rescalings `1 + z_j` and the dressed
denominators `1 + z_j χ_j` of the torus modes at period `w.L` do not vanish for `j < H`, and the
terminal scalar at stop `H` does not vanish at the zero source. The remaining clauses of
`ScalarHistoryRegularity` (density calibration, seed summability, convergence of the auxiliary
local values, the scalar of the auxiliary step, the auxiliary-period guards) are not used, and the
non-vanishing of the finite partition together with the analyticity of the full, history, shell
and terminal logarithms are derived below
(`packet9_finitePartition_ne_zero_of_telescopeRegularity`,
`packet9_fullLogRatio_analytic_of_telescopeRegularity`, `packet9_logRatio_analytic_of_vacuum`,
`packet9_shell_analytic_of_vacuum`, `packet9_terminal_analytic_of_vacuum`). -/
structure Packet9TelescopeRegularity (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℕ) :
    Prop where
  vacuum : ∀ j ≤ H, scalarPart (W w g F j 0) ≠ 0
  rescale : ∀ j < H, 1 + zAt w g j ≠ 0
  guard : ∀ j < H, ∀ n : Fin (irDim (packet7InitialRadius w.D) w.L),
    1 + zAt w g j *
      ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
        (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm n).1.1) : ℂ) ≠ 0
  terminal : scalarPart (integrate (low w H) (logNormalized (W w g F H 0))) ≠ 0

/-- The full `ScalarHistoryRegularity` implies the slimmed regularity of the telescope. -/
theorem packet9_telescopeRegularity_of_scalarRegularity (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ) (h : ScalarHistoryRegularity w g F H) :
    Packet9TelescopeRegularity w g F H :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- A shell ratio of modulus below one gives both non-vanishing guards, because every infrared
cutoff takes values in `[0, 1]`. -/
theorem packet9_telescopeRegularity_of_norm_lt_one (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ)
    (hvac : ∀ j ≤ H, scalarPart (W w g F j 0) ≠ 0)
    (hz : ∀ j < H, ‖zAt w g j‖ < 1)
    (hterm : scalarPart (integrate (low w H) (logNormalized (W w g F H 0))) ≠ 0) :
    Packet9TelescopeRegularity w g F H := by
  refine ⟨hvac, fun j hj => ?_, fun j hj n => ?_, hterm⟩
  · intro h
    have h1 : zAt w g j = -1 := eq_neg_of_add_eq_zero_right h
    have := hz j hj
    rw [h1] at this
    simp at this
  · intro h
    have hmem := (packet7C3Parameters w.D).irCutoff_mem
      (packet7InitialRadius w.D) j
      (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm n).1.1)
    set χ : ℝ := (packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
      (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm n).1.1) with hχ
    have h1 : zAt w g j * (χ : ℂ) = -1 := eq_neg_of_add_eq_zero_right h
    have h2 : ‖zAt w g j‖ * |χ| = 1 := by
      have := congrArg norm h1
      simpa [norm_mul] using this
    have h3 : |χ| ≤ 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
    have h4 := hz j hj
    have h5 : 0 ≤ ‖zAt w g j‖ := norm_nonneg _
    nlinarith [abs_nonneg χ]

/-- The terminal scalar at stop `j`. -/
private noncomputable def terminalInner (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (t : Fin m → ℂ) : ℂ :=
  scalarPart (integrate (low w j) (logNormalized (W w g F j t)))

/-- The dressed determinant at stop `j`. -/
private noncomputable def stopDet (w : Window) (g : ℝ) (j : ℕ) : ℂ :=
  ∏ i : Fin (irDim (packet7InitialRadius w.D) w.L),
    (1 + zAt w g j * ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
      (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.val) : ℂ))

/-- The coordinates of the normalized shell input of stop `j` are analytic at the zero source
once the coordinates of the history `W j` are and its vacuum scalar is nonzero. -/
theorem packet9_shellInput_coordsAnalytic (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hcoords : Packet9FiniteWindowAlgCoordsAnalytic (fun t => W w g F j t) 0)
    (hv : scalarPart (W w g F j 0) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun t => gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
        (zAt w g j) (logNormalized (W w g F j t))) 0 := by
  have hlog := t107_p251_coordsLogNormalized hcoords hv
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
    (zAt w g j * Complex.I * P.sqrtDisc,
      -zAt w g j * ((χ : ℤ) : ℂ) * P.sqrtDisc))
  have hsub := t107_p251_coordsAdd hlog
    (t107_p251_coordsConst (-K) (0 : Fin m → ℂ))
  have hinput := t107_p251_coordsLinearMap
    (rescaleEven (1 + zAt w g j)⁻¹) hsub
  simpa [gmt20NativeShellInput, K, P, c, map_sub, sub_eq_add_neg] using hinput

/-- Every finite source coordinate of the history `W j` is analytic at the zero source as soon as
the vacuum scalars of the earlier histories `W i`, `i < j`, do not vanish. The induction follows
the actual rescaling, kinetic subtraction, substitution, truncated exponential and Wick
integration. -/
theorem packet9_finiteWindowHistory_algCoordsAnalytic_of_vacuum
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hvac : ∀ i < j, scalarPart (W w g F i 0) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun t => W w g F j t) 0 := by
  induction j with
  | zero =>
      simpa [W] using gmt20SignedUVWeight_algCoordsAnalytic
        (packet7C3Parameters w.D) packet7C3UVProfile (packet7InitialRadius w.D)
        packet7Gaussian (g : ℂ) F w.L (w.M : ℤ)
  | succ j ih =>
      have hcoords := ih (fun i hi => hvac i (by omega))
      have hshellInput := packet9_shellInput_coordsAnalytic w g F j hcoords (hvac j (by omega))
      let P := packet7C3Parameters w.D
      let c := packet7InitialRadius w.D
      have hsubstitute := t107_p251_coordsLinearMap
        (substitute.toLinearMap) hshellInput
      have hexp := t107_p251_coordsExpTrunc hsubstitute
      have hwick := t107_p251_coordsLinearMap
        (partialWick (P.shellCovariance c w.L j (zAt w g j))) hexp
      simpa [W, step, integrate, P, c] using hwick

/-- The scalar logarithm of an algebra-valued germ with analytic coordinates and nonzero
vacuum is analytic. -/
private theorem logRatio_analytic_of_coords {m n : ℕ} (A : (Fin m → ℂ) → Alg n)
    (hA : Packet9FiniteWindowAlgCoordsAnalytic A 0) (h0 : scalarPart (A 0) ≠ 0) :
    AnalyticAt ℂ (logRatio A) 0 := by
  have hs : AnalyticAt ℂ (fun t => scalarPart (A t)) 0 := hA ∅
  have hq : AnalyticAt ℂ (fun t => scalarPart (A t) / scalarPart (A 0)) 0 :=
    hs.div analyticAt_const h0
  have hm : (fun t => scalarPart (A t) / scalarPart (A 0)) 0 ∈ Complex.slitPlane := by
    show scalarPart (A 0) / scalarPart (A 0) ∈ Complex.slitPlane
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  exact hq.clog hm

/-- The normalized scalar logarithm of the history `W j` is analytic at the zero source when the
vacuum scalars of the histories `W i`, `i ≤ j`, do not vanish (a derived clause of
`ScalarHistoryRegularity`). -/
theorem packet9_logRatio_analytic_of_vacuum (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ) (hvac : ∀ i ≤ j, scalarPart (W w g F i 0) ≠ 0) :
    AnalyticAt ℂ (logRatio (W w g F j)) 0 :=
  logRatio_analytic_of_coords _
    (packet9_finiteWindowHistory_algCoordsAnalytic_of_vacuum w g F j
      (fun i hi => hvac i hi.le)) (hvac j le_rfl)

/-- The shell readout of stop `j` is analytic at the zero source when the vacuum scalars of the
histories `W i`, `i ≤ j + 1`, do not vanish (a derived clause of `ScalarHistoryRegularity`). -/
theorem packet9_shell_analytic_of_vacuum (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ) (hvac : ∀ i ≤ j + 1, scalarPart (W w g F i 0) ≠ 0) :
    AnalyticAt ℂ (shell w g F j) 0 := by
  have hc := packet9_finiteWindowHistory_algCoordsAnalytic_of_vacuum w g F j
    (fun i hi => hvac i (by omega))
  have hin := packet9_shellInput_coordsAnalytic w g F j hc (hvac j (by omega))
  exact (packet9_logRatio_analytic_of_vacuum w g F (j + 1) hvac).sub (hin ∅)

private theorem terminalIntegral_coordsAnalytic_of_vacuum (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ) (hvac : ∀ j ≤ H, scalarPart (W w g F j 0) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun t => integrate (low w H) (logNormalized (W w g F H t))) 0 := by
  have hcoords := packet9_finiteWindowHistory_algCoordsAnalytic_of_vacuum
    w g F H (fun i hi => hvac i hi.le)
  have hlog := t107_p251_coordsLogNormalized hcoords (hvac H le_rfl)
  have hsub := t107_p251_coordsLinearMap (substitute.toLinearMap) hlog
  have hexp := t107_p251_coordsExpTrunc hsub
  have hwick := t107_p251_coordsLinearMap (partialWick (low w H)) hexp
  simpa [integrate] using hwick

/-- The terminal scalar logarithm at stop `H` is analytic at the zero source when the vacuum
scalars of the histories through `H` and the terminal scalar at the zero source do not vanish
(a derived clause of `ScalarHistoryRegularity`). -/
theorem packet9_terminal_analytic_of_vacuum (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℕ) (hvac : ∀ j ≤ H, scalarPart (W w g F j 0) ≠ 0)
    (hterm : scalarPart (integrate (low w H) (logNormalized (W w g F H 0))) ≠ 0) :
    AnalyticAt ℂ (terminal w g F H) 0 :=
  logRatio_analytic_of_coords _ (terminalIntegral_coordsAnalytic_of_vacuum w g F H hvac) hterm

/-- Ascending form of the telescope of the terminal scalars. -/
private theorem terminalInner_telescope (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℕ) (hreg : Packet9TelescopeRegularity w g F H) (t : Fin m → ℂ)
    (hZ : ∀ j ≤ H, scalarPart (W w g F j t) ≠ 0) :
    ∀ j ≤ H, terminalInner w g F 0 t =
      (∏ i ∈ Finset.range j, stopDet w g i) *
        (∏ i ∈ Finset.range j, scalarPart (W w g F (i + 1) t)) * terminalInner w g F j t := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := packet9_terminalScalar_step w g F j t (hZ j (by omega)) (hZ (j + 1) hj)
        (hreg.rescale j (by omega)) (hreg.guard j (by omega))
        (packet9_history_kineticEven w g F j t)
      rw [Finset.prod_range_succ, Finset.prod_range_succ, h1]
      simp only [terminalInner, stopDet] at h2 ⊢
      rw [h2]
      ring

private theorem mixedDerivative_congr_eventually {m : ℕ} {f g : (Fin m → ℂ) → ℂ}
    (h : f =ᶠ[nhds 0] g) : gmt20MixedDerivative f = gmt20MixedDerivative g := by
  unfold gmt20MixedDerivative
  have h' : f =ᶠ[nhdsWithin (0 : Fin m → ℂ) Set.univ] g := by simpa using h
  have := h'.iteratedFDerivWithin_eq (𝕜 := ℂ) h.self_of_nhds m
  simpa [iteratedFDerivWithin_univ] using
    congrArg (fun T => T (fun i : Fin m => Pi.single i (1 : ℂ))) this

private theorem mixedDerivative_finsetSum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → ℂ) → ℂ) (h : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    gmt20MixedDerivative (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, gmt20MixedDerivative (f i) := by
  unfold gmt20MixedDerivative
  have h1 := iteratedFDeriv_sum_apply (𝕜 := ℂ) (u := s) (f := f) (n := m) (x := 0)
    (fun i hi => (h i hi).contDiffAt)
  have e : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
    funext t
    simp [Finset.sum_apply]
  rw [e, h1]
  simp

private theorem mixedDerivative_add' {m : ℕ} {f g : (Fin m → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    gmt20MixedDerivative (fun t => f t + g t) = gmt20MixedDerivative f + gmt20MixedDerivative g := by
  unfold gmt20MixedDerivative
  change iteratedFDeriv ℂ m (f + g) 0 (fun i => Pi.single i 1) = _
  exact congrArg (fun D => D (fun i => Pi.single i 1))
    (iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt)

private theorem fullPartition_eq_zero_mul_terminal (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (t : Fin m → ℂ) (hZ : scalarPart (W w g F 0 t) ≠ 0) :
    gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
        (g : ℂ) F w.L (w.M : ℤ) t =
      scalarPart (W w g F 0 t) * terminalInner w g F 0 t := by
  rw [packet9_fullPartition_eq_zeroStop]
  unfold terminalInner
  rw [integrate_logNormalized_scalarPart_eq_inv_mul (low w 0) (W w g F 0 t) hZ]
  field_simp

private theorem fullPartition_zero_eq_product (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℕ) (hreg : Packet9TelescopeRegularity w g F H) :
    gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile
      packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) 0 =
      scalarPart (W w g F 0 0) * ((∏ i ∈ Finset.range H, stopDet w g i) *
        (∏ i ∈ Finset.range H, scalarPart (W w g F (i + 1) 0)) * terminalInner w g F H 0) := by
  have tel0 := terminalInner_telescope w g F H hreg 0 hreg.vacuum H le_rfl
  rw [fullPartition_eq_zero_mul_terminal w g F 0 (hreg.vacuum 0 (Nat.zero_le _)), tel0]

/-- The finite partition at the zero source does not vanish: it is the product of the vacuum
scalars, the dressed determinants and the terminal scalar. This derives a clause of
`ScalarHistoryRegularity`. -/
theorem packet9_signedFinitePartition_zero_ne_zero_of_telescopeRegularity (w : Window) (g : ℝ)
    {m : ℕ} (F : Fourier m) (H : ℕ) (hreg : Packet9TelescopeRegularity w g F H) :
    gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile
      packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) 0 ≠ 0 := by
  rw [fullPartition_zero_eq_product w g F H hreg]
  have hcH : ∏ i ∈ Finset.range H, stopDet w g i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      Finset.prod_ne_zero_iff.mpr fun i _ => hreg.guard j (Finset.mem_range.mp hj) i
  have hP0 : ∏ i ∈ Finset.range H, scalarPart (W w g F (i + 1) 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      hreg.vacuum _ (by simpa using Finset.mem_range.mp hi)
  exact mul_ne_zero (hreg.vacuum 0 (Nat.zero_le _)) (mul_ne_zero (mul_ne_zero hcH hP0) hreg.terminal)

theorem packet9_finitePartition_ne_zero_of_telescopeRegularity (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ) (hreg : Packet9TelescopeRegularity w g F H) :
    gmt20FinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
      (g : ℂ) w.L (w.M : ℤ) ≠ 0 := by
  have h := packet9_signedFinitePartition_zero_ne_zero_of_telescopeRegularity w g F H hreg
  rwa [gmt20SignedFinitePartition_zero] at h

/-- The full normalized logarithm of the finite partition is analytic at the zero source (a derived
clause of `ScalarHistoryRegularity`). -/
theorem packet9_fullLogRatio_analytic_of_telescopeRegularity (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ) (hreg : Packet9TelescopeRegularity w g F H) :
    AnalyticAt ℂ (fullLogRatio w g F) 0 := by
  have hc0 := packet9_finiteWindowHistory_algCoordsAnalytic_of_vacuum w g F 0
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hsub := t107_p251_coordsLinearMap (substitute.toLinearMap) hc0
  have hwick := t107_p251_coordsLinearMap (partialWick (low w 0)) hsub
  have hZ : AnalyticAt ℂ (fun t => gmt20SignedFinitePartition (packet7C3Parameters w.D)
      packet7C3UVProfile packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) t) 0 := by
    have e : (fun t => gmt20SignedFinitePartition (packet7C3Parameters w.D)
        packet7C3UVProfile packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) t) =
        fun t => scalarPart (partialWick (low w 0) (substitute (W w g F 0 t))) :=
      funext fun t => packet9_fullPartition_eq_zeroStop w g F t
    rw [e]
    exact hwick ∅
  have h0 := packet9_signedFinitePartition_zero_ne_zero_of_telescopeRegularity w g F H hreg
  have hq : AnalyticAt ℂ (fun t => gmt20SignedFinitePartition (packet7C3Parameters w.D)
      packet7C3UVProfile packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) t /
      gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile
        packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) 0) 0 := hZ.div analyticAt_const h0
  have hm : (fun t => gmt20SignedFinitePartition (packet7C3Parameters w.D)
      packet7C3UVProfile packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) t /
      gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile
        packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) 0) 0 ∈ Complex.slitPlane := by
    show gmt20SignedFinitePartition (packet7C3Parameters w.D)
      packet7C3UVProfile packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) 0 /
      gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile
        packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) 0 ∈ Complex.slitPlane
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  exact hq.clog hm

/-- Near the origin the full normalized logarithm is the telescope of the normalized logarithms of
the histories and of the terminal integral. -/
private theorem fullLogRatio_eventuallyEq (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℕ)
    (hreg : Packet9TelescopeRegularity w g F H) :
    fullLogRatio w g F =ᶠ[nhds 0] fun t =>
      logRatio (W w g F 0) t + ∑ j ∈ Finset.range H, logRatio (W w g F (j + 1)) t +
        terminal w g F H t := by
  classical
  have hZ0 := hreg.vacuum
  have hTr0 := hreg.terminal
  have hguard := hreg.guard
  have hZan (j : ℕ) (hj : j ≤ H) : AnalyticAt ℂ (fun t => scalarPart (W w g F j t)) 0 :=
    packet9_finiteWindowHistory_algCoordsAnalytic_of_vacuum w g F j
      (fun i hi => hZ0 i (by omega)) ∅
  have hTan : AnalyticAt ℂ (fun t => terminalInner w g F H t) 0 :=
    terminalIntegral_coordsAnalytic_of_vacuum w g F H hZ0 ∅
  have hE1 : ∀ᶠ t in nhds (0 : Fin m → ℂ), ∀ j ∈ Finset.range (H + 1),
      scalarPart (W w g F j t) ≠ 0 :=
    (Filter.eventually_all_finset _).mpr fun j hj =>
      (hZan j (by simp at hj; omega)).continuousAt.eventually_ne (hZ0 j (by simp at hj; omega))
  have hE2 : ∀ᶠ t in nhds (0 : Fin m → ℂ), terminalInner w g F H t ≠ 0 :=
    hTan.continuousAt.eventually_ne hTr0
  have hfull := packet9_fullLogRatio_analytic_of_telescopeRegularity w g F H hreg
  have hlog0 := packet9_logRatio_analytic_of_vacuum w g F 0 (fun i hi => hZ0 i (by omega))
  have hshellA (j : ℕ) (hj : j < H) : AnalyticAt ℂ (logRatio (W w g F (j + 1))) 0 :=
    packet9_logRatio_analytic_of_vacuum w g F (j + 1) (fun i hi => hZ0 i (by omega))
  have hterm := packet9_terminal_analytic_of_vacuum w g F H hZ0 hTr0
  let f : (Fin m → ℂ) → ℂ := fun t => fullLogRatio w g F t -
    (logRatio (W w g F 0) t + ∑ j ∈ Finset.range H, logRatio (W w g F (j + 1)) t +
      terminal w g F H t)
  have hsumAn : AnalyticAt ℂ (fun t => ∑ j ∈ Finset.range H, logRatio (W w g F (j + 1)) t) 0 := by
    have h := Finset.analyticAt_sum (Finset.range H) (c := (0 : Fin m → ℂ))
      (f := fun j => logRatio (W w g F (j + 1))) fun j hj => hshellA j (Finset.mem_range.mp hj)
    convert h using 1
    funext t
    simp [Finset.sum_apply]
  have hf : AnalyticAt ℂ f 0 := hfull.sub ((hlog0.add hsumAn).add hterm)
  have hZfull0 := packet9_signedFinitePartition_zero_ne_zero_of_telescopeRegularity w g F H hreg
  have h1 : ∀ x : ℂ, x ≠ 0 → Complex.log (x / x) = 0 := fun x hx => by
    rw [div_self hx, Complex.log_one]
  have hsum0 : ∑ j ∈ Finset.range H, Complex.log (scalarPart (W w g F (j + 1) 0) /
      scalarPart (W w g F (j + 1) 0)) = 0 :=
    Finset.sum_eq_zero fun j hj => h1 _ (hZ0 _ (by simpa using Finset.mem_range.mp hj))
  have hf0 : f 0 = 0 := by
    simp only [f, fullLogRatio, logRatio, terminal]
    rw [h1 _ hZfull0, h1 _ (hZ0 0 (Nat.zero_le _)), hsum0, h1 _ hTr0]
    simp
  have hsmall : ∀ᶠ t in nhds (0 : Fin m → ℂ), ‖f t‖ < Real.pi := by
    have hc := hf.continuousAt
    have h2 := hc.eventually (Metric.ball_mem_nhds (f 0) Real.pi_pos)
    filter_upwards [h2] with t ht
    simpa [hf0, Metric.mem_ball, dist_zero_right] using ht
  have hcH : ∏ i ∈ Finset.range H, stopDet w g i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => by
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hguard j (Finset.mem_range.mp hj) i
  have hP0 : ∏ i ∈ Finset.range H, scalarPart (W w g F (i + 1) 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => hZ0 _ (by simpa using Finset.mem_range.mp hi)
  have hZfull0' := fullPartition_zero_eq_product w g F H hreg
  filter_upwards [hE1, hE2, hsmall] with t ht1 ht2 ht3
  have hZt : ∀ j ≤ H, scalarPart (W w g F j t) ≠ 0 := fun j hj =>
    ht1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have telt := terminalInner_telescope w g F H hreg t hZt H le_rfl
  have hPt : ∏ i ∈ Finset.range H, scalarPart (W w g F (i + 1) t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => hZt _ (by simpa using Finset.mem_range.mp hi)
  have hZfullt : gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile
      packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) t =
      scalarPart (W w g F 0 t) * ((∏ i ∈ Finset.range H, stopDet w g i) *
        (∏ i ∈ Finset.range H, scalarPart (W w g F (i + 1) t)) * terminalInner w g F H t) := by
    rw [fullPartition_eq_zero_mul_terminal w g F t (hZt 0 (Nat.zero_le _)), telt]
  have hnzt : gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile
      packet7Gaussian (g : ℂ) F w.L (w.M : ℤ) t ≠ 0 := by
    rw [hZfullt]
    exact mul_ne_zero (hZt 0 (Nat.zero_le _)) (mul_ne_zero (mul_ne_zero hcH hPt) ht2)
  have hTr0' : terminalInner w g F H 0 ≠ 0 := hTr0
  have hexp : Complex.exp (f t) = 1 := by
    simp only [f]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_sum]
    have eFull : Complex.exp (fullLogRatio w g F t) =
        gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
          (g : ℂ) F w.L (w.M : ℤ) t /
        gmt20SignedFinitePartition (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
          (g : ℂ) F w.L (w.M : ℤ) 0 := Complex.exp_log (div_ne_zero hnzt hZfull0)
    have eA (j : ℕ) (hj : j ≤ H) : Complex.exp (logRatio (W w g F j) t) =
        scalarPart (W w g F j t) / scalarPart (W w g F j 0) :=
      Complex.exp_log (div_ne_zero (hZt j hj) (hZ0 j hj))
    have eT : Complex.exp (terminal w g F H t) = terminalInner w g F H t / terminalInner w g F H 0 :=
      Complex.exp_log (div_ne_zero ht2 hTr0')
    rw [eFull, eA 0 (Nat.zero_le _), eT,
      Finset.prod_congr rfl fun j hj => eA (j + 1) (by simpa using Finset.mem_range.mp hj),
      Finset.prod_div_distrib, hZfullt, hZfull0']
    have h00 := hZ0 0 (Nat.zero_le _)
    have h0t := hZt 0 (Nat.zero_le _)
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hn0 : n = 0 := by
    by_contra hne
    have h1' : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have : ‖f t‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn, norm_mul, Complex.norm_intCast, norm_mul, norm_mul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
    have hpi := Real.pi_pos
    nlinarith
  have hft : f t = 0 := by rw [hn, hn0]; simp
  simp only [f] at hft
  exact sub_eq_zero.mp hft

/-- Under the slimmed regularity, the mixed derivative of the shell readout of stop `j` is that of
the normalized scalar logarithm of the next history. -/
theorem packet9_shellMixedDerivative_eq_logRatio_of_vacuum (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (hvac : ∀ i ≤ j + 1, scalarPart (W w g F i 0) ≠ 0) :
    gmt20MixedDerivative (shell w g F j) =
      gmt20MixedDerivative (logRatio (W w g F (j + 1))) := by
  have hc := packet9_finiteWindowHistory_algCoordsAnalytic_of_vacuum w g F j
    (fun i hi => hvac i (by omega))
  have hzero := packet9_shellScalarInput_mixedDerivative_eq_zero_of_coords
    (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L (zAt w g j)
    (fun t => W w g F j t) hc (hvac j (by omega))
  have hsplit := packet9_shellLogRatio_mixedDerivative_eq_shell_add_scalarInput_of_analyticity
    w g F j (packet9_logRatio_analytic_of_vacuum w g F (j + 1) hvac)
    (packet9_shell_analytic_of_vacuum w g F j hvac)
  rw [hzero, add_zero] at hsplit
  exact hsplit.symm

/-- The finite cumulant telescopes through the first `H` absorbed shells and the terminal
integral. This is the identity clause of `ExactAt`, proved from the slimmed regularity
`Packet9TelescopeRegularity` alone by the finite Gaussian absorption, convolution and rescaling
steps (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). -/
theorem packet9_finiteCumulant_telescope_of_telescopeRegularity (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ) (hreg : Packet9TelescopeRegularity w g F H) :
    gmt20FiniteCutoffCumulant (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
        (g : ℂ) F w.L (w.M : ℤ) =
      gmt20MixedDerivative (logRatio (W w g F 0)) +
        ∑ j ∈ Finset.range (H + 1), comparisonShell w g F H j := by
  classical
  have hlog0 := packet9_logRatio_analytic_of_vacuum w g F 0 (fun i hi => hreg.vacuum i (by omega))
  have hshellA (j : ℕ) (hj : j < H) : AnalyticAt ℂ (logRatio (W w g F (j + 1))) 0 :=
    packet9_logRatio_analytic_of_vacuum w g F (j + 1) (fun i hi => hreg.vacuum i (by omega))
  have hshellS (j : ℕ) (hj : j < H) : AnalyticAt ℂ (shell w g F j) 0 :=
    packet9_shell_analytic_of_vacuum w g F j (fun i hi => hreg.vacuum i (by omega))
  have hterm := packet9_terminal_analytic_of_vacuum w g F H hreg.vacuum hreg.terminal
  have hsumAn : AnalyticAt ℂ (fun t => ∑ j ∈ Finset.range H, logRatio (W w g F (j + 1)) t) 0 := by
    have h := Finset.analyticAt_sum (Finset.range H) (c := (0 : Fin m → ℂ))
      (f := fun j => logRatio (W w g F (j + 1))) fun j hj => hshellA j (Finset.mem_range.mp hj)
    convert h using 1
    funext t
    simp [Finset.sum_apply]
  have hA : AnalyticAt ℂ (fun t => logRatio (W w g F 0) t +
      ∑ j ∈ Finset.range H, logRatio (W w g F (j + 1)) t) 0 := hlog0.add hsumAn
  show gmt20MixedDerivative (fullLogRatio w g F) = _
  rw [mixedDerivative_congr_eventually (fullLogRatio_eventuallyEq w g F H hreg),
    mixedDerivative_add' hA hterm, mixedDerivative_add' hlog0 hsumAn,
    mixedDerivative_finsetSum _ _ (fun j hj => hshellA j (Finset.mem_range.mp hj)),
    Finset.sum_range_succ]
  have hc : ∀ j ∈ Finset.range H,
      comparisonShell w g F H j = gmt20MixedDerivative (shell w g F j) := by
    intro j hj
    simp [comparisonShell, Finset.mem_range.mp hj]
  have hH : comparisonShell w g F H H = gmt20MixedDerivative (terminal w g F H) := by
    simp [comparisonShell]
  have hprefix : Finset.sum (Finset.range H) (fun j => gmt20MixedDerivative (shell w g F j)) =
      Finset.sum (Finset.range H) (fun j =>
        gmt20MixedDerivative (logRatio (W w g F (j + 1)))) :=
    Finset.sum_congr rfl fun j hj => packet9_shellMixedDerivative_eq_logRatio_of_vacuum w g F j
      (fun i hi => hreg.vacuum i (by have := Finset.mem_range.mp hj; omega))
  rw [Finset.sum_congr rfl hc, hH, hprefix]
  ring

/-- The finite cumulant telescopes through the first `H` absorbed shells and the terminal
integral, from the full `ScalarHistoryRegularity` (a corollary of
`packet9_finiteCumulant_telescope_of_telescopeRegularity`). -/
theorem packet9_finiteCumulant_telescope_of_regularity (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ) (hreg : ScalarHistoryRegularity w g F H) :
    gmt20FiniteCutoffCumulant (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
        (g : ℂ) F w.L (w.M : ℤ) =
      gmt20MixedDerivative (logRatio (W w g F 0)) +
        ∑ j ∈ Finset.range (H + 1), comparisonShell w g F H j :=
  packet9_finiteCumulant_telescope_of_telescopeRegularity w g F H
    (packet9_telescopeRegularity_of_scalarRegularity w g F H hreg)

/-- The finite scalar identity at stop `H` holds as soon as its regularity clause does. -/
theorem packet9_exactAt_of_scalarRegularity (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (H : ℕ) (hreg : ScalarHistoryRegularity w g F H) : ExactAt w g F H :=
  ⟨hreg, packet9_finiteCumulant_telescope_of_regularity w g F H hreg⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
