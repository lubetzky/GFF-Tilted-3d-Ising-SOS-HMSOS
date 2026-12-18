-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
public import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import Mathlib.Tactic

/-! # Scalar-log bookkeeping for the finite history

The shell readout is the normalized logarithm of the next sourced history, up to the scalar part
of the normalized shell input. The correction stays explicit until its local vacuum vanishing is
proved. Source: the proof of Lemma 5.51 [`lem:reference-terminal-tail`].
-/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- One absorbed step's normalized scalar logarithm is its shell readout plus the scalar part of
the same shell input. This pointwise identity keeps the correction visible. -/
theorem packet9_shellLogRatio_eq_shell_add_scalarInput
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (t : Fin m → ℂ) :
    logRatio (W w g F (j + 1)) t =
      shell w g F j t +
        scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
          (packet7InitialRadius w.D) w.L (zAt w g j)
          (logNormalized (W w g F j t))) := by
  unfold shell
  ring

/-- The finite sum of next-step normalized logarithms splits into the shell readouts and their
scalar-input corrections. No nonzero-vacuum assumption away from the source origin is used. -/
theorem packet9_shellLogRatio_sum_eq_shells_add_scalarInputs
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℕ)
    (t : Fin m → ℂ) :
    Finset.sum (Finset.range H) (fun j => logRatio (W w g F (j + 1)) t) =
      Finset.sum (Finset.range H) (fun j =>
        shell w g F j t + scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
          (packet7InitialRadius w.D) w.L (zAt w g j)
          (logNormalized (W w g F j t)))) := by
  apply Finset.sum_congr rfl
  intro j hj
  exact packet9_shellLogRatio_eq_shell_add_scalarInput w g F j t

/-- The derivative form of the shell readout identity. The scalar correction is analytic because
it is the difference of the next normalized logarithm and the shell readout. -/
theorem packet9_shellLogRatio_mixedDerivative_eq_shell_add_scalarInput_of_analyticity
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hLog : AnalyticAt ℂ (logRatio (W w g F (j + 1))) 0)
    (hShell : AnalyticAt ℂ (shell w g F j) 0) :
    gmt20MixedDerivative (logRatio (W w g F (j + 1))) =
      gmt20MixedDerivative (shell w g F j) +
        gmt20MixedDerivative (fun t =>
          scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
            (packet7InitialRadius w.D) w.L (zAt w g j)
            (logNormalized (W w g F j t)))) := by
  let q : (Fin m → ℂ) → ℂ := fun t =>
    scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
      (packet7InitialRadius w.D) w.L (zAt w g j)
      (logNormalized (W w g F j t)))
  have hqfun : q = logRatio (W w g F (j + 1)) - shell w g F j := by
    funext t
    change scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
      (packet7InitialRadius w.D) w.L (zAt w g j)
      (logNormalized (W w g F j t))) =
      logRatio (W w g F (j + 1)) t - shell w g F j t
    rw [packet9_shellLogRatio_eq_shell_add_scalarInput w g F j t]
    ring
  have hq : AnalyticAt ℂ q 0 := by
    rw [hqfun]
    exact hLog.sub hShell
  have heq : logRatio (W w g F (j + 1)) = shell w g F j + q := by
    rw [hqfun]
    funext t
    change logRatio (W w g F (j + 1)) t =
      shell w g F j t + (logRatio (W w g F (j + 1)) t - shell w g F j t)
    ring
  have hderiv :
      gmt20MixedDerivative (shell w g F j + q) =
        gmt20MixedDerivative (shell w g F j) + gmt20MixedDerivative q := by
    unfold gmt20MixedDerivative
    change iteratedFDeriv ℂ m (shell w g F j + q) 0 (fun i => Pi.single i 1) = _
    exact congrArg (fun D => D (fun i => Pi.single i 1))
      (iteratedFDeriv_add_apply hShell.contDiffAt hq.contDiffAt)
  rw [heq, hderiv]

/-- On the finite history's analytic coordinate germ and a nonzero vacuum at zero source, the
scalar correction in an absorbed shell vanishes on a neighbourhood. Its mixed derivative is
therefore zero, so the normalized scalar logarithms telescope through the shell readouts. -/
theorem packet9_shellScalarInput_mixedDerivative_eq_zero_of_coords
    {m : ℕ} (P : GMT20Parameters) (c L : ℝ) (z : ℂ)
    (V : (Fin m → ℂ) → Alg (irDim c L))
    (hCoords : Packet9FiniteWindowAlgCoordsAnalytic V 0)
    (hVac : scalarPart (V 0) ≠ 0) :
    gmt20MixedDerivative (fun t =>
      scalarPart (gmt20NativeShellInput P c L z (logNormalized (V t)))) = 0 := by
  let q : (Fin m → ℂ) → ℂ := fun t =>
    scalarPart (gmt20NativeShellInput P c L z (logNormalized (V t)))
  have hScalar : AnalyticAt ℂ (fun t => scalarPart (V t)) 0 := by
    change AnalyticAt ℂ (fun t => (basis (irDim c L)).coord ∅ (V t)) 0
    exact hCoords ∅
  have hNear : ∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (V t) ≠ 0 :=
    hScalar.continuousAt.eventually_ne hVac
  have hqZero : q =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hNear] with t ht
    have hNorm : scalarPart (logNormalized (V t)) = 0 :=
      scalarPart_logNormalized (y := V t) ht
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c L z
      (logNormalized (V t)) hNorm
  have hDeriv : iteratedFDeriv ℂ m q 0 =
      iteratedFDeriv ℂ m (fun _ : Fin m → ℂ => (0 : ℂ)) 0 :=
    hqZero.iteratedFDeriv (𝕜 := ℂ) m |>.self_of_nhds
  unfold gmt20MixedDerivative
  change iteratedFDeriv ℂ m q 0 (fun i => Pi.single i 1) = 0
  rw [hDeriv]
  simp

private theorem t107_p251_coordLinearApply {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n)
    (U : Finset (Fin (4 * n))) (x : Alg m) :
    (basis n).coord U (L x) =
      ∑ S : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis n).coord U (L (basis m S)) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]

private theorem t107_p251_coordMulApply {n : ℕ} (U : Finset (Fin (4 * n)))
    (x y : Alg n) :
    (basis n).coord U (x * y) =
      ∑ S : Finset (Fin (4 * n)), ∑ T : Finset (Fin (4 * n)),
        (basis n).coord S x * (basis n).coord T y *
          (basis n).coord U (basis n S * basis n T) := by
  classical
  conv_lhs => rw [← (basis n).sum_repr x, ← (basis n).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]
  rw [Finset.sum_comm]

private theorem t107_p251_coordsConst
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (a : Alg n) (z : X) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun _ : X => a) z := by
  intro S
  exact analyticAt_const

private theorem t107_p251_coordsLinearMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n) {f : X → Alg m} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => L (f x)) z := by
  intro U
  have heq : (fun x => (basis n).coord U (L (f x))) =
      ∑ S : Finset (Fin (4 * m)),
        fun x => (basis m).coord S (f x) * (basis n).coord U (L (basis m S)) := by
    funext x
    simpa only [Finset.sum_apply] using t107_p251_coordLinearApply L U (f x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  exact (hf S).mul analyticAt_const

private theorem t107_p251_coordsAdd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f g : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hg : Packet9FiniteWindowAlgCoordsAnalytic g z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x + g x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis _).coord S (f x + g x)) z
  simp only [map_add]
  exact (hf S).add (hg S)

private theorem t107_p251_coordsSmul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {a : X → ℂ} {f : X → Alg n} {z : X}
    (ha : AnalyticAt ℂ a z) (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => a x • f x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis _).coord S (a x • f x)) z
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf S)

private theorem t107_p251_coordsMul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f g : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hg : Packet9FiniteWindowAlgCoordsAnalytic g z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x * g x) z := by
  intro U
  have heq : (fun x => (basis n).coord U (f x * g x)) =
      ∑ S : Finset (Fin (4 * n)), ∑ T : Finset (Fin (4 * n)),
        fun x => (basis n).coord S (f x) * (basis n).coord T (g x) *
          (basis n).coord U (basis n S * basis n T) := by
    funext x
    simpa only [Finset.sum_apply] using t107_p251_coordMulApply U (f x) (g x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  apply Finset.univ.analyticAt_sum
  intro T hT
  exact ((hf S).mul (hg T)).mul analyticAt_const

private theorem t107_p251_coordsPow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) (k : ℕ) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x ^ k) z := by
  induction k with
  | zero => simpa only [pow_zero] using t107_p251_coordsConst (1 : Alg n) z
  | succ k ih => simpa only [pow_succ] using t107_p251_coordsMul ih hf

private theorem t107_p251_coordsExpTrunc
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => expTrunc (f x)) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (expTrunc (f x))) z
  simp only [expTrunc, map_sum, map_smul, smul_eq_mul]
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * n + 2),
        fun x => ((k.factorial : ℂ)⁻¹) * (basis n).coord S (f x ^ k)) z := by
    apply (Finset.range (4 * n + 2)).analyticAt_sum
    intro k hk
    exact analyticAt_const.mul (t107_p251_coordsPow hf k S)
  convert hsum using 1
  ext x
  simp

private theorem t107_p251_coordsLogNormalized
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (h0 : scalarPart (f z) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => logNormalized (f x)) z := by
  have hscalar : AnalyticAt ℂ (fun x => scalarPart (f x)) z := by
    change AnalyticAt ℂ (fun x => (basis n).coord ∅ (f x)) z
    exact hf ∅
  have hinv : AnalyticAt ℂ (fun x => (scalarPart (f x))⁻¹) z := hscalar.inv h0
  have hscaled := t107_p251_coordsSmul hinv hf
  have hbase := t107_p251_coordsAdd hscaled (t107_p251_coordsConst (-1) z)
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S
    (∑ k ∈ Finset.range (4 * n + 2),
      ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) •
        (((scalarPart (f x))⁻¹ • f x - 1) ^ (k + 1)))) z
  simp only [map_sum, map_smul, smul_eq_mul]
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * n + 2),
        fun x => ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
          (basis n).coord S (((scalarPart (f x))⁻¹ • f x - 1) ^ (k + 1))) z := by
    apply (Finset.range (4 * n + 2)).analyticAt_sum
    intro k hk
    exact analyticAt_const.mul (t107_p251_coordsPow hbase (k + 1) S)
  convert hsum using 1
  ext x
  simp

/-- Every finite source coordinate of the absorbed history is analytic through a fixed stop
under its vacuum regularity fields. The induction follows the actual rescaling, kinetic
subtraction, substitution, truncated exponential and Wick integration. -/
theorem packet9_finiteWindowHistory_algCoordsAnalytic_of_scalarRegularity
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H j : ℕ)
    (hreg : ScalarHistoryRegularity w g F H) (hj : j ≤ H) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun t => W w g F j t) 0 := by
  induction j with
  | zero =>
      simpa [W] using gmt20SignedUVWeight_algCoordsAnalytic
        (packet7C3Parameters w.D) packet7C3UVProfile (packet7InitialRadius w.D)
        packet7Gaussian (g : ℂ) F w.L (w.M : ℤ)
  | succ j ih =>
      have hcoords := ih (by omega)
      have hvac : scalarPart (W w g F j 0) ≠ 0 := hreg.2.2.2.2.1 j (by omega)
      have hlog := t107_p251_coordsLogNormalized hcoords hvac
      let P := packet7C3Parameters w.D
      let c := packet7InitialRadius w.D
      let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
        (zAt w g j * Complex.I * P.sqrtDisc,
          -zAt w g j * ((χ : ℤ) : ℂ) * P.sqrtDisc))
      have hsub := t107_p251_coordsAdd hlog
        (t107_p251_coordsConst (-K) (0 : Fin m → ℂ))
      have hinput := t107_p251_coordsLinearMap
        (rescaleEven (1 + zAt w g j)⁻¹) hsub
      have hshellInput : Packet9FiniteWindowAlgCoordsAnalytic
          (fun t => gmt20NativeShellInput P c w.L (zAt w g j)
            (logNormalized (W w g F j t))) 0 := by
        simpa [gmt20NativeShellInput, K, P, c, map_sub, sub_eq_add_neg] using hinput
      have hsubstitute := t107_p251_coordsLinearMap
        (substitute.toLinearMap) hshellInput
      have hexp := t107_p251_coordsExpTrunc hsubstitute
      have hwick := t107_p251_coordsLinearMap
        (partialWick (P.shellCovariance c w.L j (zAt w g j))) hexp
      simpa [W, step, integrate, P, c] using hwick

/-- Scalar-history regularity supplies the local coordinate germ and nonzero vacuum needed to
remove the scalar correction from a shell's mixed derivative. -/
theorem packet9_finiteWindowShellScalarInput_mixedDerivative_eq_zero_of_scalarRegularity
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H j : ℕ)
    (hreg : ScalarHistoryRegularity w g F H) (hj : j ≤ H) :
    gmt20MixedDerivative (fun t =>
      scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
        (packet7InitialRadius w.D) w.L (zAt w g j)
        (logNormalized (W w g F j t)))) = 0 := by
  exact packet9_shellScalarInput_mixedDerivative_eq_zero_of_coords
    (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L (zAt w g j)
    (fun t => W w g F j t)
    (packet9_finiteWindowHistory_algCoordsAnalytic_of_scalarRegularity
      w g F H j hreg hj)
    (hreg.2.2.2.2.1 j hj)

/-- Under finite-history regularity, the mixed derivative of each absorbed shell is the mixed
derivative of that step's normalized scalar logarithm. -/
theorem packet9_finiteWindowShellMixedDerivative_eq_logRatio_of_scalarRegularity
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H j : ℕ)
    (hreg : ScalarHistoryRegularity w g F H) (hj : j < H) :
    gmt20MixedDerivative (shell w g F j) =
      gmt20MixedDerivative (logRatio (W w g F (j + 1))) := by
  have hzero := packet9_finiteWindowShellScalarInput_mixedDerivative_eq_zero_of_scalarRegularity
    w g F H j hreg (Nat.le_of_lt hj)
  rcases hreg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hanalytic, _⟩
  have hsplit := packet9_shellLogRatio_mixedDerivative_eq_shell_add_scalarInput_of_analyticity
    w g F j (hanalytic j hj).1 (hanalytic j hj).2
  rw [hzero, add_zero] at hsplit
  exact hsplit.symm

/-- Summing the shell derivatives through a finite stop is the same as summing the normalized
logarithmic increments of the absorbed histories. -/
theorem packet9_finiteWindowShellPrefix_derivative_eq_logRatioPrefix_of_scalarRegularity
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℕ)
    (hreg : ScalarHistoryRegularity w g F H) :
    Finset.sum (Finset.range H) (fun j => gmt20MixedDerivative (shell w g F j)) =
      Finset.sum (Finset.range H) (fun j =>
        gmt20MixedDerivative (logRatio (W w g F (j + 1)))) := by
  apply Finset.sum_congr rfl
  intro j hj
  exact packet9_finiteWindowShellMixedDerivative_eq_logRatio_of_scalarRegularity
    w g F H j hreg (Finset.mem_range.mp hj)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
