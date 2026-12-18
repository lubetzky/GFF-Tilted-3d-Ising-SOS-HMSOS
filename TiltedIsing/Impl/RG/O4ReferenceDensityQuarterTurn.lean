-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceCalibratedRatios
import TiltedIsing.Impl.RG.O4ReferenceQuarterTurnReadout
import TiltedIsing.Impl.RG.O4ReferenceQuarterTurnWick
import all TiltedIsing.Impl.RG.O4ReferenceMassConnectedReadout
import Mathlib.Tactic

/-! # The mixed density entry of the finite S5 flow

§5.7.1 [`sec:sharp-source-flow`]. The rotation is propagated through the actual
vacuum logarithm, bulk kinetic subtraction and absorbed shell. The
two density labels have opposite phases at the quarter-turn.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private noncomputable def turnOneSource {m : ℕ} (T : Alg m →ₐ[ℂ] Alg m) (c : ℂ) :
    O4OneSource m →ₐ[ℂ] O4OneSource m where
  toFun x := (T x.fst, c • T x.snd)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change c • T (x.snd + y.snd) =
        c • T x.snd + c • T y.snd
      rw [map_add, smul_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change c • T (x.fst * y.snd + x.snd * y.fst) =
        T x.fst * (c • T y.snd) +
          (c • T x.snd) * T y.fst
      rw [map_add, map_mul, map_mul, smul_add, mul_smul_comm, smul_mul_assoc]
  commutes' t := TrivSqZeroExt.ext ((T).commutes t) (by
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    simp)

private theorem turnOneSource_integrate {m : ℕ} (T : Alg m →ₐ[ℂ] Alg m) (c : ℂ)
    (cov : Fin m → ℂ) (hS : ∀ X, T (substitute X) = substitute (T X))
    (hW : ∀ X, T (partialWick cov X) = partialWick cov (T X))
    (X : O4OneSource m) :
    turnOneSource T c (o4IntegrateOneSource cov X) =
      o4IntegrateOneSource cov (turnOneSource T c X) := by
  let s : O4OneSource m → O4OneSource m := fun x => (substitute x.fst, substitute x.snd)
  let W : O4OneSource m → O4OneSource m := fun x =>
    ∑ k ∈ Finset.range (4*m+2), ((k.factorial : ℂ)⁻¹) • (s x) ^ k
  have hs : turnOneSource T c (s X) = s (turnOneSource T c X) := by
    apply TrivSqZeroExt.ext
    · exact hS _
    · change c • T (substitute X.snd) =
        substitute (c • T X.snd)
      rw [hS, map_smul]
  have hMoment : turnOneSource T c (W X) = W (turnOneSource T c X) := by
    simp only [W, map_sum, map_smul, map_pow, hs]
  change turnOneSource T c (partialWick cov (W X).fst, partialWick cov (W X).snd) =
    (partialWick cov (W (turnOneSource T c X)).fst, partialWick cov (W (turnOneSource T c X)).snd)
  rw [← hMoment]
  apply TrivSqZeroExt.ext
  · exact hW _
  · change c • T (partialWick cov (W X).snd) =
      partialWick cov (c • T (W X).snd)
    rw [hW, map_smul]

private theorem turnOneSource_log {m : ℕ} (T : Alg m →ₐ[ℂ] Alg m) (c : ℂ)
    (hT : ∀ X, scalarPart (T X) = scalarPart X) (X : O4OneSource m) :
    turnOneSource T c (o4LogNormalizedOneSource X) =
      o4LogNormalizedOneSource (turnOneSource T c X) := by
  let normW : O4OneSource m → O4OneSource m := fun x =>
    let s := scalarPart x.fst
    let ds := scalarPart x.snd
    (s⁻¹ • x.fst - 1, s⁻¹ • x.snd - (ds * s⁻¹ ^ 2) • x.fst)
  have hn : turnOneSource T c (normW X) = normW (turnOneSource T c X) := by
    apply TrivSqZeroExt.ext
    · change T ((scalarPart X.fst)⁻¹ • X.fst - 1) =
        (scalarPart (T X.fst))⁻¹ • T X.fst - 1
      rw [hT, map_sub, map_smul, map_one]
    · let s := scalarPart X.fst
      let ds := scalarPart X.snd
      change c • T (s⁻¹ • X.snd - (ds * s⁻¹ ^ 2) • X.fst) =
        (scalarPart (T X.fst))⁻¹ • (c • T X.snd) -
          (scalarPart (c • T X.snd) * (scalarPart (T X.fst))⁻¹ ^ 2) • T X.fst
      rw [show scalarPart (T X.fst) = s from hT _,
        show scalarPart (c • T X.snd) = c * ds by
          rw [map_smul]; exact congrArg (c * ·) (hT _)]
      simp only [map_sub, map_smul, smul_sub, smul_smul, mul_comm s⁻¹ c, mul_assoc]
  change turnOneSource T c
      (∑ k ∈ Finset.range (4*m+2), ((-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)) • (normW X)^(k+1)) =
    ∑ k ∈ Finset.range (4*m+2), ((-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)) •
      (normW (turnOneSource T c X))^(k+1)
  simp only [map_sum, map_smul, map_pow, hn]

private theorem o4TurnWeight_fixed_of_localValuesConverge
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (a : O4SourceLabel)
    (hOrd : ∀ j, LocalValuesConverge (o4UVRadius D N)
      (fun L => logNormalized (o4GaussianWeight D g N j L))) (j : ℕ) :
    let b := o4UVRadius D N
    let hb : 0 < b := mul_pos (by positivity) (gmt20MatchingRadius_pos D)
    ∀ L : ℝ, ∀ hL : 0 < L,
      turnOneSource (o4ExteriorQuarterTurn b L hb hL) (o4TurnPhase a.1)⁻¹
        (o4GaussianSourceWeight D g N a j L) = o4GaussianSourceWeight D g N a j L := by
  intro b hb
  let c := (o4TurnPhase a.1)⁻¹
  have hphase : o4TurnPhase a.1 ≠ 0 := o4TurnPhase_ne_zero _
  induction j with
  | zero =>
    intro L hL
    let T := o4ExteriorQuarterTurn b L hb hL
    let C := o4GaussianUVCovariance D N L
    let X : O4OneSource (irDim b L) :=
      TrivSqZeroExt.inl (o4GaussianVertex D g N L) + TrivSqZeroExt.inr (o4UnitBilinear b L a)
    have hX : turnOneSource T c X = X := by
      apply TrivSqZeroExt.ext
      · change T (o4GaussianVertex D g N L + 0) = o4GaussianVertex D g N L + 0
        rw [add_zero, o4ExteriorQuarterTurn_gaussianVertex D g N L hL]
      · change c • T (0 + o4UnitBilinear b L a) = 0 + o4UnitBilinear b L a
        rw [zero_add, o4ExteriorQuarterTurn_unitBilinear b L hb hL,
          smul_smul, inv_mul_cancel₀ hphase, one_smul]
    change turnOneSource T c (o4IntegrateOneSource C X) = o4IntegrateOneSource C X
    have hw := o4ExteriorQuarterTurn_partialWick b L hb hL C
      (o4GaussianUVCovariance_quarterTurn D N L hL)
    rw [turnOneSource_integrate T c C (o4ExteriorQuarterTurn_substitute b L hb hL)
      (fun X => (hw X).symm), hX]
  | succ j ih =>
    let V (L : ℝ) := o4LogNormalizedOneSource (o4GaussianSourceWeight D g N a j L)
    have hV (L : ℝ) (hL : 0 < L) :
        turnOneSource (o4ExteriorQuarterTurn b L hb hL) c (V L) = V L := by
      dsimp only [V]
      rw [turnOneSource_log _ _ (o4ExteriorQuarterTurn_scalarPart b L hb hL), ih L hL]
    have hOrdFixed (L : ℝ) (hL : 0 < L) :
        o4ExteriorQuarterTurn b L hb hL (logNormalized (o4GaussianWeight D g N j L)) =
          logNormalized (o4GaussianWeight D g N j L) := by
      have h := congrArg TrivSqZeroExt.fst (hV L hL)
      change o4ExteriorQuarterTurn b L hb hL (V L).fst = (V L).fst at h
      simpa only [V, o4LogNormalizedOneSource_fst, o4GaussianSourceWeight_fst] using h
    let jets := o4GaussianJets D g N j
    have hjet (w : ℤˣ) : jets.nu w = 0 ∧ (jets.grad w).2 = o4TurnPhase w * (jets.grad w).1 := by
      apply o4LimitLocalValues_quarterTurn_of_readout b _ w (hOrd j)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL n
      have he := o4BilinearModeReadout_quarterTurn b L hb hL
        (logNormalized (o4GaussianWeight D g N j L)) n (w,w)
      rw [hOrdFixed L hL, o4BilinearModeReadout_density, o4BilinearModeReadout_density] at he
      exact he
    intro L hL
    let T := o4ExteriorQuarterTurn b L hb hL
    let P := gmt20MatchingParameters D
    let z := if j = 0 then 0 else P.scalarRatio jets
    let U := rescaleEven (1+z)⁻¹ ((V L).fst - localQuadratic b L jets.nu jets.grad)
    let J := rescaleEven (1+z)⁻¹ (V L).snd
    let X : O4OneSource (irDim b L) :=
      if j = 0 then V L else TrivSqZeroExt.inl U + TrivSqZeroExt.inr J
    have hX : turnOneSource T c X = X := by
      by_cases hj : j = 0
      · simpa only [X, ite_eq_left hj] using hV L hL
      · simp only [X, ite_eq_right hj]
        apply TrivSqZeroExt.ext
        · change T (U + 0) = U + 0
          have h := congrArg TrivSqZeroExt.fst (hV L hL)
          change T (V L).fst = (V L).fst at h
          rw [add_zero]
          dsimp only [U, T]
          rw [o4ExteriorQuarterTurn_rescaleEven, map_sub, h,
            o4ExteriorQuarterTurn_localQuadratic_of_jet b L hb hL _ _
              (fun w => (hjet w).1) (fun w => (hjet w).2)]
        · change c • T (0 + J) = 0 + J
          have h := congrArg TrivSqZeroExt.snd (hV L hL)
          change c • T (V L).snd = (V L).snd at h
          rw [zero_add]
          dsimp only [J, T]
          rw [o4ExteriorQuarterTurn_rescaleEven, ← map_smul, h]
    let C := P.shellCovariance b L (N+j) z
    have hw := o4ExteriorQuarterTurn_partialWick b L hb hL C
      (o4ShellCovariance_quarterTurn P b L hb hL (N+j) z)
    change turnOneSource T c (o4IntegrateOneSource C X) = o4IntegrateOneSource C X
    rw [turnOneSource_integrate T c C (o4ExteriorQuarterTurn_substitute b L hb hL)
      (fun X => (hw X).symm), hX]

private theorem o4TurnPhase_opposite_of_density {a a' : O4SourceLabel}
    (hne : a ≠ a') (ha : a.1 = a.2) (ha' : a'.1 = a'.2) :
    o4TurnPhase a'.1 = -o4TurnPhase a.1 := by
  rcases a with ⟨w, v⟩
  rcases a' with ⟨w', v'⟩
  change w = v at ha
  change w' = v' at ha'
  subst v v'
  rcases Int.units_eq_one_or w with rfl | rfl <;>
    rcases Int.units_eq_one_or w' with rfl | rfl <;>
    first | exact (hne rfl).elim | simp [o4TurnPhase]

/-- The mixed density rotation required by the S5 calibration follows
from the ordinary fixed-cutoff jet limits. For every sufficiently large
period the mixed density readout changes sign under the quarter-turn
of every antiperiodic mode. -/
theorem o4GaussianMixedDensity_quarterTurn_of_matchedReadout
    {D : AdaptedInfraredCutoffData} {κ ρ g : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (H : O4GaussianMatchedReadout D O g) (N j : ℕ) (a a' : O4SourceLabel)
    (hne : a ≠ a') (ha : a.1 = a.2) (ha' : a'.1 = a'.2) :
    ∀ᶠ L : ℝ in atTop,
      let read := fun n => o4BilinearModeReadout (o4UVRadius D N) L
        (o4GaussianSourcePotential D g N a j L) n a'
      ∀ n : ℤ × ℤ, read (-n.2 - 1, n.1) = -read n := by
  obtain ⟨ν, hν, hOrd, -⟩ := H
  let b := o4UVRadius D N
  have hb : 0 < b := mul_pos (by positivity : 0 < (2 : ℝ)^N) (gmt20MatchingRadius_pos D)
  have hphase : o4TurnPhase a.1 ≠ 0 := o4TurnPhase_ne_zero _
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only
  intro n
  let T := o4ExteriorQuarterTurn b L hb hL
  let c := (o4TurnPhase a.1)⁻¹
  let W := o4GaussianSourceWeight D g N a j L
  let X := o4GaussianSourcePotential D g N a j L
  have hw : turnOneSource T c W = W := o4TurnWeight_fixed_of_localValuesConverge
    D g N a (fun k => (hOrd N k).2.1) j L hL
  have hl : turnOneSource T c (o4LogNormalizedOneSource W) = o4LogNormalizedOneSource W := by
    rw [turnOneSource_log T c (o4ExteriorQuarterTurn_scalarPart b L hb hL), hw]
  have he := congrArg TrivSqZeroExt.snd hl
  change c • T X = X at he
  have hX : T X = o4TurnPhase a.1 • X := by
    have h := congrArg (fun Z : Alg (irDim b L) => o4TurnPhase a.1 • Z) he
    simpa only [c, smul_smul, mul_inv_cancel₀ hphase, one_smul] using h
  have hp := o4BilinearModeReadout_quarterTurn b L hb hL X n a'
  change o4BilinearModeReadout b L (T X) (referenceDensityQuarterTurn n) a' = _ at hp
  rw [hX, ← o4BilinearModeFunctional_apply, map_smul, smul_eq_mul,
    o4BilinearModeFunctional_apply, o4TurnPhase_opposite_of_density hne ha ha', neg_mul] at hp
  change o4BilinearModeReadout b L X (referenceDensityQuarterTurn n) a' =
    -o4BilinearModeReadout b L X n a'
  apply mul_left_cancel₀ hphase
  rwa [mul_neg]

/-- The calibration reduction now requires only the diagonal marked
estimates. The finite rotation supplies the mixed density premise. -/
theorem o4ReferenceSourceCalibrationAt_of_diagonal_marked_estimates
    {D : AdaptedInfraredCutoffData} {κ ρ g C : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (H : O4GaussianMatchedReadout D O g) (hsmall : C * O.dBeta < 1)
    (hPeriod : ∀ N j a, Tendsto (o4GaussianFiniteSourceJet D g N j a a) atTop
      (𝓝 (o4GaussianSourceJet D g N j a a)))
    (hUV : ∀ j a, ∃ Y, Tendsto (fun N => o4GaussianSourceJet D g N j a a) atTop (𝓝 Y))
    (hzero : ∀ N a, ‖o4GaussianSourceJet D g N 0 a a - 1‖ ≤ C * O.dBeta) :
    O4ReferenceSourceCalibrationAt D g O.dBeta C :=
  o4ReferenceSourceCalibrationAt_of_marked_estimates H hsmall hPeriod hUV hzero
    (o4GaussianMixedDensity_quarterTurn_of_matchedReadout H)

end TiltedIsing.Impl.RG
