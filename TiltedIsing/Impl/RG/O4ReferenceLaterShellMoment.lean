-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassMomentRatio
public import TiltedIsing.Impl.RG.O4ReferenceOrdinaryCutoffControl
import all TiltedIsing.Impl.RG.O4ReferenceMassMomentRatio
import all TiltedIsing.Impl.RG.O4ReferenceMassConnectedReadout
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # The centered two-leg moment readout at every S5 shell -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Grassmann
open scoped BigOperators

private theorem o4SourceWeight_even
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (a : O4SourceLabel) (j : ℕ) (L : ℝ) :
    O4Even (o4GaussianSourceWeight D g N a j L).fst ∧
    O4Even (o4GaussianSourceWeight D g N a j L).snd := by
  let b := o4UVRadius D N
  let u : Fin (irDim b L) → ℂ := fun _ => -1
  let c : ℂ := 1
  let T := torus (chargeWeight u)
  have hu (i : Fin (irDim b L)) : u i ≠ 0 := by norm_num [u]
  have hquad (ν : ℤˣ → ℂ) (d : ℤˣ → ℂ × ℂ) :
      T (localQuadratic b L ν d) = localQuadratic b L ν d := by
    have hmode (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
        T (phiMode b L p n w) = -phiMode b L p n w := by
      unfold phiMode
      split
      · simp only [T, u, phi, torus_gen, negChargeWeight, neg_one_smul]
      · rw [map_zero, neg_zero]
    simp only [localQuadratic, map_smul, map_sum, map_mul, hmode, neg_mul_neg]
  suffices h : chargePair u c (o4GaussianSourceWeight D g N a j L) =
      o4GaussianSourceWeight D g N a j L by
    refine ⟨congrArg TrivSqZeroExt.fst h, ?_⟩
    have hs := congrArg TrivSqZeroExt.snd h
    change (1 : ℂ) • T (o4GaussianSourceWeight D g N a j L).snd =
      (o4GaussianSourceWeight D g N a j L).snd at hs
    change T (o4GaussianSourceWeight D g N a j L).snd = _
    simpa only [one_smul] using hs
  induction j with
  | zero =>
    obtain ⟨h₁,h₂⟩ := o4SourceWeight_zero_even D g N a L
    apply TrivSqZeroExt.ext
    · exact h₁
    · change (1 : ℂ) • T (o4GaussianSourceWeight D g N a 0 L).snd = _
      change T (o4GaussianSourceWeight D g N a 0 L).snd = _ at h₂
      simpa only [one_smul] using h₂
  | succ j ih =>
    let V := o4LogNormalizedOneSource (o4GaussianSourceWeight D g N a j L)
    have hV : chargePair u c V = V := by
      dsimp only [V]
      rw [charge_log, ih]
    have hfst : torus (chargeWeight u) V.fst = V.fst := congrArg TrivSqZeroExt.fst hV
    have hsnd : c • torus (chargeWeight u) V.snd = V.snd := congrArg TrivSqZeroExt.snd hV
    let jets := o4GaussianJets D g N j
    let z := if j = 0 then 0 else (gmt20MatchingParameters D).scalarRatio jets
    let U := rescaleEven (1 + z)⁻¹ (V.fst - localQuadratic b L jets.nu jets.grad)
    let R := rescaleEven (1 + z)⁻¹ V.snd
    let X : O4OneSource (irDim b L) :=
      if j = 0 then V else TrivSqZeroExt.inl U + TrivSqZeroExt.inr R
    have hX : chargePair u c X = X := by
      by_cases hj : j = 0
      · simpa only [X, ite_eq_left hj] using hV
      · simp only [X, ite_eq_right hj]
        apply TrivSqZeroExt.ext
        · change torus (chargeWeight u) (U + 0) = U + 0
          rw [add_zero]
          dsimp only [U]
          rw [charge_rescale, map_sub, hfst, hquad]
        · change c • torus (chargeWeight u) (0 + R) = 0 + R
          rw [zero_add]
          dsimp only [R]
          rw [charge_rescale, ← map_smul, hsnd]
    change chargePair u c (o4IntegrateOneSource
      ((gmt20MatchingParameters D).shellCovariance b L (N+j) z) X) = _
    rw [charge_integrate u hu, hX]
    rw [o4GaussianSourceWeight]

/-- When the ordinary vacuum is nonzero, every finite S5 centered
one-source jet is its two-leg marked moment divided by that vacuum.
Grassmann parity removes every higher logarithm term in degree two
when the marked scalar term is zero. -/
theorem o4GaussianFiniteSourceJet_eq_moment_div_of_markedScalar_zero
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ)
    (j : ℕ) (a a' : O4SourceLabel)
    (hmarked : scalarPart (o4GaussianSourceWeight D g N a j L).snd = 0)
    (hv : scalarPart (o4GaussianWeight D g N j L) ≠ 0) :
    o4GaussianFiniteSourceJet D g N j a a' L =
      o4CenteredBilinearFunctional (o4UVRadius D N) L a'
        (o4GaussianSourceWeight D g N a j L).snd /
        scalarPart (o4GaussianWeight D g N j L) := by
  classical
  let b := o4UVRadius D N
  let X := o4GaussianSourceWeight D g N a j L
  let s := scalarPart X.fst
  let u := s⁻¹ • X.fst - 1
  let v := s⁻¹ • X.snd
  let R := o4CenteredBilinearFunctional b L a'
  have hfst : X.fst = o4GaussianWeight D g N j L := o4GaussianSourceWeight_fst D g N a j L
  have hs : s ≠ 0 := by simpa only [s, hfst] using hv
  have hX := o4SourceWeight_even D g N a j L
  have heu : O4Even u := by
    exact (hX.1.smul s⁻¹).sub (o4Even_one _)
  have hev : O4Even v := hX.2.smul s⁻¹
  have hsu : scalarPart u = 0 := by
    change scalarPart (s⁻¹ • X.fst - 1) = 0
    rw [map_sub, map_smul, scalarPart_one, smul_eq_mul, show scalarPart X.fst = s from rfl,
      inv_mul_cancel₀ hs, sub_self]
  have hsv : scalarPart v = 0 := by
    simp only [v, map_smul, X, hmarked, smul_zero]
  have hXscalar : scalarPart X.snd = 0 :=
    hmarked
  have hLog : o4GaussianSourcePotential D g N a j L =
      ∑ k ∈ Finset.range (4 * irDim b L + 2),
        ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) •
          ((List.range (k+1)).map fun i => u ^ (k-i) * v * u ^ i).sum := by
    unfold o4GaussianSourcePotential o4LogNormalizedOneSource
    simp only [← show X = o4GaussianSourceWeight D g N a j L from rfl, hXscalar, zero_mul,
      zero_smul, sub_zero, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul]
    rfl
  have hread : o4GaussianFiniteSourceJet D g N j a a' L =
      R (o4GaussianSourcePotential D g N a j L) :=
    (o4CenteredBilinearFunctional_apply b L a' _).symm
  rw [hread, hLog, map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ k ∈ Finset.range (4 * irDim b L + 2), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
    R ((List.range (k+1)).map fun i => u ^ (k-i) * v * u ^ i).sum) = _
  rw [Finset.sum_eq_single 0]
  · simp only [List.range_one, List.map_cons, List.map_nil, Nat.sub_zero, pow_zero, one_mul,
      mul_one, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.cast_one, div_one]
    change R (s⁻¹ • X.snd) = _
    rw [map_smul, smul_eq_mul, div_eq_mul_inv, ← hfst, mul_comm]
  · intro k _ hk
    suffices h : R ((List.range (k+1)).map fun i => u ^ (k-i) * v * u ^ i).sum = 0 by
      rw [h, mul_zero]
    rw [map_list_sum, List.map_map]
    refine List.sum_eq_zero ?_
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simp only [Function.comp_apply]
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.sub_zero, pow_zero, mul_one]
      exact o4CenteredFunctional_mul_eq_zero b L a' _ _ (heu.pow k) hev
        (by rw [scalarPart_pow, hsu, zero_pow hk]) hsv
    · exact o4CenteredFunctional_mul_eq_zero b L a' _ _ ((heu.pow _).mul hev)
        (heu.pow i) (by rw [scalarPart_mul, hsv, mul_zero])
        (by rw [scalarPart_pow, hsu, zero_pow hi0])
  · simp

/-- The adapted quarter-turn supplies the zero marked scalar term
at every later shell on the ordinary period and cutoff control. -/
theorem o4GaussianFiniteSourceJet_eq_moment_div_of_ordinaryCutoffControl
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ)
    (j : ℕ) (a a' : O4SourceLabel) (hL : 0 < L)
    (H : O4ReferenceOrdinaryCutoffControl D g)
    (hv : scalarPart (o4GaussianWeight D g N j L) ≠ 0) :
    o4GaussianFiniteSourceJet D g N j a a' L =
      o4CenteredBilinearFunctional (o4UVRadius D N) L a'
        (o4GaussianSourceWeight D g N a j L).snd /
        scalarPart (o4GaussianWeight D g N j L) :=
  o4GaussianFiniteSourceJet_eq_moment_div_of_markedScalar_zero D g N L j a a'
    (o4GaussianSourceWeight_scalarPart_eq_zero_of_ordinaryCutoffControl H N j a L hL) hv

end TiltedIsing.Impl.RG
