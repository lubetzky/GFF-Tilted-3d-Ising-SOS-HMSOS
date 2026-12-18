-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLocalInputs
public import TiltedIsing.Impl.RG.MatchedSourceReferenceCandidate
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic

/-! # One unit-source insertion on the smooth O4 reference trajectory

§5.7.1 [`sec:sharp-source-flow`]. In the finite square
carrier the zero-transfer source of GMT20 (4.9)–(4.10) is an off-diagonal
or diagonal chirality bilinear. Its coefficient is computed in the
square-zero source variable, with the zero-source bulk counterterms held
fixed. The finite-period and UV limits are taken in the order of the O4
Gaussian readout. The convergence and comparison of those limits are
separate estimates.
-/

public section

open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock

/-- The two chiralities of a source, in the order of the plus and minus fields.
Equal chiralities give density and opposite chiralities give mass. -/
abbrev O4SourceLabel := ℤˣ × ℤˣ

/-- Unit zero-transfer source, in the same mode units as the quadratic
part of the Gaussian action (GMT20 (4.9)–(4.10)). -/
@[expose] noncomputable def o4UnitBilinear (b L : ℝ) (a : O4SourceLabel) :
    Alg (irDim b L) :=
  ((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ irModes b L,
    phiMode b L true n a.1 * phiMode b L false n a.2

/-- Keep the ordinary weight and its coefficient linear in the source. -/
abbrev O4OneSource (m : ℕ) := TrivSqZeroExt (Alg m) (Alg m)

/-- Vacuum-normalized logarithm with its term linear in the source.
The second component of the normalized weight subtracts the source
insertion in the vacuum factor before taking the logarithm. -/
@[expose] noncomputable def o4LogNormalizedOneSource {m : ℕ} (x : O4OneSource m) :
    O4OneSource m :=
  let s := scalarPart x.fst
  let ds := scalarPart x.snd
  let u : O4OneSource m := (s⁻¹ • x.fst - 1, s⁻¹ • x.snd - (ds * s⁻¹ ^ 2) • x.fst)
  ∑ k ∈ Finset.range (4 * m + 2), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) • u ^ (k + 1)

/-- The ordinary component is the same vacuum-normalized logarithm. -/
theorem o4LogNormalizedOneSource_fst {m : ℕ} (x : O4OneSource m) :
    (o4LogNormalizedOneSource x).fst = logNormalized x.fst := by
  simp only [o4LogNormalizedOneSource, logNormalized, TrivSqZeroExt.fst_sum,
    TrivSqZeroExt.fst_smul]
  rfl

/-- One Gaussian integration of a potential linearized in the source. -/
@[expose] noncomputable def o4IntegrateOneSource {m : ℕ} (cov : Fin m → ℂ)
    (x : O4OneSource m) : O4OneSource m :=
  let v : O4OneSource m := (substitute x.fst, substitute x.snd)
  let weight : O4OneSource m :=
    ∑ k ∈ Finset.range (4 * m + 2), ((k.factorial : ℂ)⁻¹) • v ^ k
  (partialWick cov weight.fst, partialWick cov weight.snd)

/-- The ordinary component is the Gaussian integration of the ordinary potential. -/
theorem o4IntegrateOneSource_fst {m : ℕ} (cov : Fin m → ℂ) (x : O4OneSource m) :
    (o4IntegrateOneSource cov x).fst = partialWick cov (expTrunc (substitute x.fst)) := by
  simp only [o4IntegrateOneSource, expTrunc, TrivSqZeroExt.fst_mk,
    TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul]
  rfl

/-- The finite Gaussian weight with exactly one possible source insertion.
The UV band acts on the full smooth interaction and the unit bilinear.
At subsequent scales the ordinary jets are those of the zero-source O4
recursion. All source-bearing terms are carried with the same field
rescaling, including the nonlocal terms produced in the UV band. -/
@[expose] noncomputable def o4GaussianSourceWeight (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (a : O4SourceLabel) :
    (j : ℕ) → (L : ℝ) → O4OneSource (irDim (o4UVRadius D N) L)
  | 0 => fun L =>
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    let cov := fun i : Fin (irDim b L) =>
      let a := (irEquiv b L).symm i
      let p := adaptedMode L a.1.val
      (L : ℂ)^2 * ((P.irCutoff b 0 p - P.irCutoff b N p : ℝ) : ℂ) /
        P.dispersion a.2 (P.modeMomentum L a.1.val)
    o4IntegrateOneSource cov
      (TrivSqZeroExt.inl (o4GaussianVertex D g N L) + TrivSqZeroExt.inr (o4UnitBilinear b L a))
  | j+1 => fun L =>
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    let V := o4LogNormalizedOneSource (o4GaussianSourceWeight D g N a j L)
    let jets := o4GaussianJets D g N j
    let z := if j = 0 then 0 else P.scalarRatio jets
    let input : O4OneSource (irDim b L) := if j = 0 then V else
      TrivSqZeroExt.inl (rescaleEven (1 + z)⁻¹ (V.fst - localQuadratic b L jets.nu jets.grad)) +
        TrivSqZeroExt.inr (rescaleEven (1 + z)⁻¹ V.snd)
    o4IntegrateOneSource (P.shellCovariance b L (N+j) z) input

/-- Erasing the source recovers the ordinary weight at every step, including
the UV restart. -/
theorem o4GaussianSourceWeight_fst (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ)
    (a : O4SourceLabel) (j : ℕ) (L : ℝ) :
    (o4GaussianSourceWeight D g N a j L).fst = o4GaussianWeight D g N j L := by
  induction j with
  | zero =>
    simp only [o4GaussianSourceWeight, o4GaussianWeight, o4IntegrateOneSource_fst,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  | succ j ih =>
    by_cases hj : j = 0
    · simp only [o4GaussianSourceWeight, o4GaussianWeight, o4IntegrateOneSource_fst,
        ite_eq_left hj, o4LogNormalizedOneSource_fst, ih]
    · simp only [o4GaussianSourceWeight, o4GaussianWeight, o4IntegrateOneSource_fst,
        ite_eq_right hj, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, o4LogNormalizedOneSource_fst, ih, o4GaussianJets]

/-- The term linear in the source in the vacuum-normalized effective action.
The scalar part of the weight is inverted in the square-zero algebra. -/
@[expose] noncomputable def o4GaussianSourcePotential (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (a : O4SourceLabel) (j : ℕ) (L : ℝ) :
    Alg (irDim (o4UVRadius D N) L) :=
  (o4LogNormalizedOneSource (o4GaussianSourceWeight D g N a j L)).snd

/-- The signed two-leg kernel in the ordered plus/minus convention.
The basis coefficient changes sign when the two generators are reversed. -/
@[expose] noncomputable def o4BilinearModeReadout (b L : ℝ) (V : Alg (irDim b L))
    (n : ℤ × ℤ) (a : O4SourceLabel) : ℂ := by
  classical
  exact if hn : n ∈ irModes b L then
    let i := phiIdx (irEquiv b L (⟨n, hn⟩, a.1)) true
    let k := phiIdx (irEquiv b L (⟨n, hn⟩, a.2)) false
    (L : ℂ)^2 * (if i < k then 1 else -1) * (basis _).repr V {i, k}
  else 0

/-- On a density label, the ordered source probe uses the same sign as the
ordinary two-point kernel. -/
theorem o4BilinearModeReadout_density (b L : ℝ) (V : Alg (irDim b L))
    (n : ℤ × ℤ) (w : ℤˣ) :
    o4BilinearModeReadout b L V n (w, w) = twoPointKernel b L V n w := by
  classical
  unfold o4BilinearModeReadout twoPointKernel
  split_ifs with h
  · let i := irEquiv b L (⟨n, h⟩, w)
    change (L : ℂ)^2 * (if phiIdx i true < phiIdx i false then 1 else -1) *
      (basis _).repr V {phiIdx i true, phiIdx i false} =
      (L : ℂ)^2 * pairCoeff V i
    rw [ite_eq_right (not_lt_of_ge (phiIdx_false_lt_true i).le),
      Finset.pair_comm (phiIdx i true) (phiIdx i false), pairCoeff]
    ring
  · rfl

/-- O4's centered zero-momentum probe, now on each ordered output source
label. The first label specifies the insertion and the second the readout. -/
@[expose] noncomputable def o4GaussianFiniteSourceJet (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (a a' : O4SourceLabel) (L : ℝ) : ℂ :=
  let read := fun n => o4BilinearModeReadout (o4UVRadius D N) L
    (o4GaussianSourcePotential D g N a j L) n a'
  (read (0, 0) + read (-1, 0) + read (0, -1) + read (-1, -1)) / 4

/-- The marked pre-absorption local jet after removal of the period. -/
@[expose] noncomputable def o4GaussianSourceJet (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (a a' : O4SourceLabel) : ℂ :=
  limUnder atTop (o4GaussianFiniteSourceJet D g N j a a')

/-- Field normalization at the input of shell `j`, starting at one. The
second coordinate of the O4 pair at `j` is the next increment. -/
@[expose] noncomputable def o4GaussianField (D : AdaptedInfraredCutoffData) (g : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => o4GaussianField D g j * (1 + (o4GaussianOrdinary D g j).2)

/-- The zero-momentum coefficient in the field units entering shell `j`.
The source jet is read in the pre-absorption fields and is rescaled on
its two external legs before the UV limit. -/
@[expose] noncomputable def o4GaussianNormalizedSource (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (a a' : O4SourceLabel) : ℂ :=
  limUnder atTop fun N =>
    let z := if j = 0 then 0 else (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)
    o4GaussianSourceJet D g N j a a' / (1 + z)

/-- The project normalized scalar history, with the bare source calibrated
by its scale-zero coefficient (§5.7.1 [`sec:sharp-source-flow`]).
Nonvanishing at scale zero is a condition for this calibration. -/
@[expose] noncomputable def o4GaussianCalibratedSource (D : AdaptedInfraredCutoffData)
    (g : ℝ) (a : O4SourceLabel) (j : ℕ) : ℂ :=
  o4GaussianNormalizedSource D g j a a / o4GaussianNormalizedSource D g 0 a a

theorem o4GaussianCalibratedSource_zero_of_ne_zero (D : AdaptedInfraredCutoffData)
    (g : ℝ) (a : O4SourceLabel) (h : o4GaussianNormalizedSource D g 0 a a ≠ 0) :
    o4GaussianCalibratedSource D g a 0 = 1 :=
  div_self h

/-- The raw source coefficient in GMT20 (6.159), in project shell indices.
To recover the special endpoint at the same scale, divide by the field
factor in the shell integration. -/
@[expose] noncomputable def o4GaussianRawSource (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (a : O4SourceLabel) : ℂ :=
  o4GaussianNormalizedSource D g j a a * (o4GaussianField D g j : ℂ)

/-- The quartic readout of GMT20 (6.104) on the O4 Gaussian history.
Project shell zero corresponds to the first matching shell `h = -1`. -/
@[expose] noncomputable def o4GaussianQuarticReadout (D : AdaptedInfraredCutoffData) :
    GMT20QuarticReadout where
  running g h := (o4GaussianOrdinary D g (-h-1).toNat).1
  infrared := o4GaussianInfraredCoupling D

/-- The running readouts in GMT20 (6.105), (6.159). Here `h = -1-j`
is the shell integrated at project index `j`, so `Z_(h-1) = Z_jᴿ`.
The supplied positive interval is a domain of the readout. Outside it a
coupling is evaluated at zero, and the asymptotics on the interval are the
ones under consideration. The exponents are the parameters of the
proposed asymptotics on this same model. -/
@[expose] noncomputable def o4GaussianRunningReadout (D : AdaptedInfraredCutoffData)
    (r : {x : ℝ // 0 < x})
    (hZ : ∀ g : ℝ, |g| < r.val → ∀ j, 0 < o4GaussianField D g j)
    (η ηm : ℝ → ℝ) : GMT20RunningReadout where
  bareZ _ := ⟨1, zero_lt_one⟩
  Z g h :=
    let t := if |g| < r.val then g else 0
    ⟨o4GaussianField D t (-h-2).toNat, hZ t (by
      by_cases hg : |g| < r.val
      · simpa only [t, ite_eq_left hg] using hg
      · simpa only [t, ite_eq_right hg, abs_zero] using r.property) _⟩
  Yd g h := o4GaussianRawSource D (if |g| < r.val then g else 0) (-h-1).toNat (1, 1)
  Ym g h := o4GaussianRawSource D (if |g| < r.val then g else 0) (-h-1).toNat (1, -1)
  η := η
  η₁ := ηm

/-- The GMT20 special endpoints reduce to the actual normalized source
readouts, at the same coupling and on the same integration scales. -/
theorem o4GaussianRunningReadout_normalized_of_lt
    (D : AdaptedInfraredCutoffData) (r : {x : ℝ // 0 < x})
    (hZ : ∀ g : ℝ, |g| < r.val → ∀ j, 0 < o4GaussianField D g j)
    (η ηm : ℝ → ℝ) {g : ℝ} (hg : |g| < r.val) (j : ℕ) :
    let Q := o4GaussianRunningReadout D r hZ η ηm
    let h : ℤ := -1 - (j : ℤ)
    Q.Yd g h / ((Q.Z g (h-1)).val : ℂ) = o4GaussianNormalizedSource D g j (1, 1) (1, 1) ∧
    Q.Ym g h / ((Q.Z g (h-1)).val : ℂ) = o4GaussianNormalizedSource D g j (1, -1) (1, -1) := by
  have hY : (-(-1 - (j : ℤ)) - 1).toNat = j := by omega
  have hF : (-(-1 - (j : ℤ) - 1) - 2).toNat = j := by omega
  have hn : (o4GaussianField D g j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ g hg j).ne'
  simp only [o4GaussianRunningReadout, ite_eq_left hg, hY, hF, o4GaussianRawSource]
  exact ⟨mul_div_cancel_right₀ _ hn, mul_div_cancel_right₀ _ hn⟩

end TiltedIsing.Impl.RG
