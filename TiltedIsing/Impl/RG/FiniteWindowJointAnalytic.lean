-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.FiniteWindowModeSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! # Finite-window source analyticity from Grassmann coordinates

At fixed cutoff, the Grassmann algebra is finite dimensional and the vacuum-normalized logarithm
is analytic in all labelled mode amplitudes near a nonzero vacuum. This is the coordinatewise
extension of the finite-cutoff argument; the rowwise mixed derivative uses §5.7.1 [`sec:sharp-source-flow`]. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Coordinatewise analyticity of an algebra-valued finite Grassmann history. -/
def Packet9FiniteWindowAlgCoordsAnalytic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} (f : X → Alg n) (z : X) : Prop :=
  ∀ S : Finset (Fin (4 * n)), AnalyticAt ℂ (fun x => (basis n).coord S (f x)) z

private theorem packet9FiniteWindowCoordLinearApply {m n : ℕ}
    (L : Alg m →ₗ[ℂ] Alg n) (U : Finset (Fin (4 * n))) (x : Alg m) :
    (basis n).coord U (L x) =
      ∑ S : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis n).coord U (L (basis m S)) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]

private theorem packet9FiniteWindowCoordMulApply {m : ℕ}
    (U : Finset (Fin (4 * m))) (x y : Alg m) :
    (basis m).coord U (x * y) =
      ∑ S : Finset (Fin (4 * m)), ∑ T : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis m).coord T y *
          (basis m).coord U (basis m S * basis m T) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x, ← (basis m).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]
  rw [Finset.sum_comm]

private theorem packet9FiniteWindowCoordsAnalyticConst
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (a : Alg n) (z : X) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun _ : X => a) z := by
  intro S
  exact analyticAt_const

private theorem packet9FiniteWindowCoordsAnalyticLinearMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n) {f : X → Alg m} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => L (f x)) z := by
  intro U
  have heq : (fun x => (basis n).coord U (L (f x))) =
      ∑ S : Finset (Fin (4 * m)),
        fun x => (basis m).coord S (f x) * (basis n).coord U (L (basis m S)) := by
    funext x
    simpa only [Finset.sum_apply] using packet9FiniteWindowCoordLinearApply L U (f x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  exact (hf S).mul analyticAt_const

private theorem packet9FiniteWindowCoordsAnalyticAdd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f g : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hg : Packet9FiniteWindowAlgCoordsAnalytic g z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x + g x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (f x + g x)) z
  simp only [map_add]
  exact (hf S).add (hg S)

private theorem packet9FiniteWindowCoordsAnalyticSmul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {a : X → ℂ} {f : X → Alg n} {z : X}
    (ha : AnalyticAt ℂ a z) (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => a x • f x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (a x • f x)) z
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf S)

private theorem packet9FiniteWindowCoordsAnalyticMul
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
    simpa only [Finset.sum_apply] using packet9FiniteWindowCoordMulApply U (f x) (g x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  apply Finset.univ.analyticAt_sum
  intro T hT
  exact ((hf S).mul (hg T)).mul analyticAt_const

private theorem packet9FiniteWindowCoordsAnalyticPow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) (k : ℕ) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x ^ k) z := by
  induction k with
  | zero =>
      simpa only [pow_zero] using packet9FiniteWindowCoordsAnalyticConst (1 : Alg n) z
  | succ k ih =>
      simpa only [pow_succ] using packet9FiniteWindowCoordsAnalyticMul ih hf

private theorem packet9FiniteWindowCoordsAnalyticFinsetSum
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : ι → X → Alg n} {z : X} (S : Finset ι)
    (hf : ∀ i ∈ S, Packet9FiniteWindowAlgCoordsAnalytic (f i) z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => ∑ i ∈ S, f i x) z := by
  intro U
  have heq : (fun x => (basis n).coord U (∑ i ∈ S, f i x)) =
      ∑ i ∈ S, fun x => (basis n).coord U (f i x) := by
    funext x
    simp only [map_sum, Finset.sum_apply]
  rw [heq]
  apply S.analyticAt_sum
  intro i hi
  exact (hf i hi) U

private theorem packet9FiniteWindowCoordsAnalyticExpTrunc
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
    exact analyticAt_const.mul (packet9FiniteWindowCoordsAnalyticPow hf k S)
  convert hsum using 1
  ext x
  simp

private theorem packet9FiniteWindowCoordsAnalyticLogNormalized
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (h0 : scalarPart (f z) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => logNormalized (f x)) z := by
  have hscalar : AnalyticAt ℂ (fun x => scalarPart (f x)) z := by
    change AnalyticAt ℂ (fun x => (basis n).coord ∅ (f x)) z
    exact hf ∅
  have hinv : AnalyticAt ℂ (fun x => (scalarPart (f x))⁻¹) z := hscalar.inv h0
  have hscaled := packet9FiniteWindowCoordsAnalyticSmul hinv hf
  have hbase := packet9FiniteWindowCoordsAnalyticAdd hscaled
    (packet9FiniteWindowCoordsAnalyticConst (-1) z)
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
    exact analyticAt_const.mul
      (packet9FiniteWindowCoordsAnalyticPow hbase (k + 1) S)
  convert hsum using 1
  ext x
  simp

/-- The finite normalized logarithm is jointly analytic at any source point whose vacuum scalar is
nonzero, provided every finite Grassmann coordinate of the history is analytic there. This is the
local nonzero-vacuum bridge used to instantiate the mode-amplitude expansion. -/
theorem packet9FiniteWindowLogRatio_analyticAt_of_coords
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (f : X → Alg n) (z : X)
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (h0 : scalarPart (f z) ≠ 0) :
    AnalyticAt ℂ (fun x => Complex.log (scalarPart (f x) / scalarPart (f z))) z := by
  have hscalar : AnalyticAt ℂ (fun x => scalarPart (f x)) z := by
    change AnalyticAt ℂ (fun x => (basis n).coord ∅ (f x)) z
    exact hf ∅
  have hratio : AnalyticAt ℂ (fun x => scalarPart (f x) / scalarPart (f z)) z :=
    hscalar.div analyticAt_const h0
  have hratio0 : (fun x => scalarPart (f x) / scalarPart (f z)) z = 1 :=
    div_self h0
  exact hratio.clog (by rw [div_self h0]; simp)

/-- At a fixed ultraviolet cutoff, every retained Grassmann coordinate of the sourced weight is
jointly analytic in all source parameters. The source insertion is linear in the full source list;
substitution, truncated exponentiation, Wick integration and mode restriction are finite algebraic
operations. This is the finite-cutoff nonzero-vacuum input used before expanding the mixed
derivative into its labelled mode contributions (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem gmt20SignedUVWeight_algCoordsAnalytic
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (N : ℤ) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun t : Fin m → ℂ =>
        gmt20SignedUVWeight P χUV c v u Jhat L N t) 0 := by
  classical
  let b := gmt20NativeUVRadius N
  let C := gmt20NativeUVCovariance P χUV c L N
  let U := gmt20NativeUVVertex P χUV v u L N
  have hsource : Packet9FiniteWindowAlgCoordsAnalytic
      (fun t : Fin m → ℂ => gmt20SignedUVSourceTerm P χUV L N Jhat t) 0 := by
    intro S
    change AnalyticAt ℂ (fun t : Fin m → ℂ =>
      (basis (irDim b L)).coord S
        (∑ i : Fin m, t i • gmt20NativeProfileInsertion P χUV L N (Jhat i))) 0
    simp only [map_sum, map_smul, smul_eq_mul]
    have heq : (fun t : Fin m → ℂ =>
        ∑ i : Fin m, t i * (basis (irDim b L)).coord S
          (gmt20NativeProfileInsertion P χUV L N (Jhat i))) =
        ∑ i : Fin m, fun t : Fin m → ℂ => t i *
          (basis (irDim b L)).coord S (gmt20NativeProfileInsertion P χUV L N (Jhat i)) := by
      funext t
      simp
    rw [heq]
    apply Finset.univ.analyticAt_sum
    intro i hi
    have hcoord : AnalyticAt ℂ (fun t : Fin m → ℂ => t i) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt 0
    exact hcoord.mul analyticAt_const
  have hinput := packet9FiniteWindowCoordsAnalyticAdd
    (packet9FiniteWindowCoordsAnalyticConst U (0 : Fin m → ℂ)) hsource
  have hsub := packet9FiniteWindowCoordsAnalyticLinearMap (substitute.toLinearMap) hinput
  have hexp := packet9FiniteWindowCoordsAnalyticExpTrunc hsub
  have hwick := packet9FiniteWindowCoordsAnalyticLinearMap (partialWick C) hexp
  have hrestrict := packet9FiniteWindowCoordsAnalyticLinearMap
    (gmt20NativeRestrictModes b c L).toLinearMap hwick
  simpa [gmt20SignedUVWeight, b, C, U] using hrestrict

/-- The finite ultraviolet logarithmic ratio is analytic at the zero source whenever its vacuum
partition is nonzero there. -/
theorem gmt20SignedUVLogRatio_analyticAt_of_nonzeroVacuum
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (N : ℤ)
    (h0 : scalarPart (gmt20SignedUVWeight P χUV c v u Jhat L N 0) ≠ 0) :
    AnalyticAt ℂ (fun t : Fin m → ℂ =>
      Complex.log (scalarPart (gmt20SignedUVWeight P χUV c v u Jhat L N t) /
        scalarPart (gmt20SignedUVWeight P χUV c v u Jhat L N 0))) 0 := by
  exact packet9FiniteWindowLogRatio_analyticAt_of_coords
    (fun t : Fin m → ℂ => gmt20SignedUVWeight P χUV c v u Jhat L N t) 0
    (gmt20SignedUVWeight_algCoordsAnalytic P χUV c v u Jhat L N) h0

/-- The finite ultraviolet weight with independent amplitudes for each labelled actual density
mode. Each source slot retains its own inverse initial-density calibration. -/
@[expose] noncomputable def packet9PilotUVModeWeight (w : Window) (g : ℝ)
    {m : ℕ} {ι : Type*} [Fintype ι]
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (entry : ι → PilotEntry w) (A : Fin m → ι → ℂ) :
    Alg (irDim (packet7InitialRadius w.D) w.L) := by
  classical
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let b := gmt20NativeUVRadius w.M
  let U := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) w.L w.M
  let X := ∑ i : Fin m, ∑ e : ι,
    (A i e * (packet9InitialDensity w.D g (entry e).2.2)⁻¹) •
      packet9Actual21ModeTerm w.D w.L w.M J i (entry e).1 (entry e).2.1 (entry e).2.2
  exact gmt20NativeRestrictModes b c w.L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c w.L w.M)
      (expTrunc (substitute (U + X))))

/-- The scalar logarithmic ratio associated to the independent finite mode amplitudes. -/
@[expose] noncomputable def packet9PilotUVModeLogRatio (w : Window) (g : ℝ)
    {m : ℕ} {ι : Type*} [Fintype ι]
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (entry : ι → PilotEntry w) (A : Fin m → ι → ℂ) : ℂ :=
  Complex.log (scalarPart (packet9PilotUVModeWeight w g J entry A) /
    scalarPart (packet9PilotUVModeWeight w g J entry 0))

/-- The mode-amplitude ultraviolet weight is jointly analytic at its zero-source point. The proof
uses the actual finite `(2,1)` density monomials, the calibrated row coefficients, and the finite
Grassmann operations of the UV step. -/
theorem packet9PilotUVModeWeight_algCoordsAnalytic (w : Window) (g : ℝ)
    {m : ℕ} {ι : Type*} [Fintype ι]
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (entry : ι → PilotEntry w) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → ι → ℂ => packet9PilotUVModeWeight w g J entry A) 0 := by
  classical
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let b := gmt20NativeUVRadius w.M
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c w.L w.M
  let U := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) w.L w.M
  have hsource : Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → ι → ℂ =>
        ∑ i : Fin m, ∑ e : ι,
          (A i e * (packet9InitialDensity w.D g (entry e).2.2)⁻¹) •
            packet9Actual21ModeTerm w.D w.L w.M J i
              (entry e).1 (entry e).2.1 (entry e).2.2) 0 := by
    intro S
    have heq : (fun A : Fin m → ι → ℂ =>
        (basis (irDim b w.L)).coord S
          (∑ i : Fin m, ∑ e : ι,
            (A i e * (packet9InitialDensity w.D g (entry e).2.2)⁻¹) •
              packet9Actual21ModeTerm w.D w.L w.M J i
                (entry e).1 (entry e).2.1 (entry e).2.2)) =
        ∑ i : Fin m, ∑ e : ι, fun A : Fin m → ι → ℂ =>
          (A i e * (packet9InitialDensity w.D g (entry e).2.2)⁻¹) *
            (basis (irDim b w.L)).coord S
              (packet9Actual21ModeTerm w.D w.L w.M J i
                (entry e).1 (entry e).2.1 (entry e).2.2) := by
      funext A
      simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_apply]
    rw [heq]
    apply Finset.univ.analyticAt_sum
    intro i hi
    apply Finset.univ.analyticAt_sum
    intro e he
    have houter : AnalyticAt ℂ (fun a : ι → ℂ => a e) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) e : (ι → ℂ) →L[ℂ] ℂ).analyticAt 0
    have hinner : AnalyticAt ℂ
        (fun A : Fin m → ι → ℂ => A i) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) i :
        (Fin m → ι → ℂ) →L[ℂ] (ι → ℂ)).analyticAt 0
    have hcoord : AnalyticAt ℂ (fun A : Fin m → ι → ℂ => A i e) 0 :=
      houter.comp_of_eq hinner (by ext A; rfl)
    exact (hcoord.mul analyticAt_const).mul analyticAt_const
  have hinput := packet9FiniteWindowCoordsAnalyticAdd
    (packet9FiniteWindowCoordsAnalyticConst U (0 : Fin m → ι → ℂ)) hsource
  have hsub := packet9FiniteWindowCoordsAnalyticLinearMap (substitute.toLinearMap) hinput
  have hexp := packet9FiniteWindowCoordsAnalyticExpTrunc hsub
  have hwick := packet9FiniteWindowCoordsAnalyticLinearMap
    (partialWick C) hexp
  have hrestrict := packet9FiniteWindowCoordsAnalyticLinearMap
    (gmt20NativeRestrictModes b c w.L).toLinearMap hwick
  simpa [packet9PilotUVModeWeight, b, c, C, P, U] using hrestrict

/-- A nonzero finite vacuum makes the independent mode-amplitude logarithmic ratio analytic at
zero. -/
theorem packet9PilotUVModeLogRatio_analyticAt_of_nonzeroVacuum (w : Window) (g : ℝ)
    {m : ℕ} {ι : Type*} [Fintype ι]
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (entry : ι → PilotEntry w)
    (h0 : scalarPart (packet9PilotUVModeWeight w g J entry 0) ≠ 0) :
    AnalyticAt ℂ (fun A : Fin m → ι → ℂ =>
      packet9PilotUVModeLogRatio w g J entry A) 0 := by
  exact packet9FiniteWindowLogRatio_analyticAt_of_coords
    (fun A : Fin m → ι → ℂ => packet9PilotUVModeWeight w g J entry A) 0
    (packet9PilotUVModeWeight_algCoordsAnalytic w g J entry) h0

/-- The full finite ultraviolet logarithmic mixed derivative is the sum over labelled choices of
one actual density mode in each source slot. This is the finite-cutoff mode-sum step for the
two-vertex pilot when `m = 2`; no fermion legs have been closed before the decomposition. -/
theorem packet9PilotUVModeLogRatio_mode_sum (w : Window) (g : ℝ)
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (entry : ι → PilotEntry w)
    (h0 : scalarPart (packet9PilotUVModeWeight w g J entry 0) ≠ 0)
    (a : Fin m → ι → ℂ) :
    gmt20MixedDerivative (fun t : Fin m → ℂ =>
      packet9PilotUVModeLogRatio w g J entry (fun i e => t i * a i e)) =
    ∑ r : Fin m → ι, gmt20MixedDerivative (fun t : Fin m → ℂ =>
      packet9PilotUVModeLogRatio w g J entry
        (fun i e => if e = r i then t i * a i e else 0)) := by
  exact gmt20MixedDerivative_modeAmplitude_sum
    (fun A : Fin m → ι → ℂ => packet9PilotUVModeLogRatio w g J entry A) a
    (packet9PilotUVModeLogRatio_analyticAt_of_nonzeroVacuum w g J entry h0)

/-- Restricting each source slot to one labelled actual mode gives the UV history used by the
rowwise readout. The identity is before the Wick contraction, so both fermion factors and the
ordered mode labels remain visible. -/
theorem packet9PilotUVModeWeight_onehot_eq_entryHistory_zero (w : Window) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    [Fintype (PilotEntry w)] [DecidableEq (PilotEntry w)]
    (r : Fin m → PilotEntry w) (t : Fin m → ℂ) :
    packet9PilotUVModeWeight w g J (fun e => e)
      (fun i e => if e = r i then t i else 0) = entryHistory w g J r t 0 := by
  classical
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let b := gmt20NativeUVRadius w.M
  let U := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) w.L w.M
  have hsum : (∑ i : Fin m, ∑ e : PilotEntry w,
      ((if e = r i then t i else 0) * (packet9InitialDensity w.D g e.2.2)⁻¹) •
        packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) =
      ∑ i : Fin m, (t i * (packet9InitialDensity w.D g (r i).2.2)⁻¹) •
        packet9Actual21ModeTerm w.D w.L w.M J i (r i).1 (r i).2.1 (r i).2.2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single (r i)]
    · simp
    · intro e he hne
      simp [hne]
    · simp
  dsimp only [packet9PilotUVModeWeight, entryHistory]
  rw [hsum]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
