-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLaterShellMoment
import all TiltedIsing.Impl.RG.O4ReferenceLaterShellMoment
import all TiltedIsing.Impl.RG.O4ReferenceMassMomentRatio
import all TiltedIsing.Impl.RG.O4ReferenceMassConnectedReadout
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # One marked moment expansion on each actual later S5 shell -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

private theorem o4Basis_commute_of_even_card {m : ℕ}
    (s t : Finset (Fin (4 * m))) (hs : Even s.card) :
    Commute (basis m s) (basis m t) := by
  change (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra s *
      (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra t =
    (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra t *
      (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra s
  let s' : Set.powersetCard (Fin (4 * m)) s.card := Set.powersetCard.ofCard (s := s) rfl
  let t' : Set.powersetCard (Fin (4 * m)) t.card := Set.powersetCard.ofCard (s := t) rfl
  have hs' : (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra s =
      (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra s' := rfl
  have ht' : (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra t =
      (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra t' := rfl
  simp only [hs', ht', ExteriorAlgebra.basis_apply_powersetCard]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm]
  have hsign : Even (t.card * s.card) := hs.mul_left t.card
  rw [hsign.neg_one_pow]
  simp

private theorem o4Even_commute {m : ℕ} (X Y : Alg m) (h : O4Even X) :
    Commute X Y := by
  classical
  rw [← o4Sum_even_monomials X h]
  conv in Y => rw [← (basis m).sum_repr Y]
  exact Commute.sum_left _ _ _ fun s hs =>
    Commute.sum_right _ _ _ fun t _ =>
      ((o4Basis_commute_of_even_card s t (Finset.mem_filter.mp hs).2).smul_left
        ((basis m).repr X s)).smul_right ((basis m).repr Y t)

/-- The actual input to the S5 finite one-source step, with the ordinary
bulk subtraction and the same field rescaling on its marked component. -/
@[expose] noncomputable def o4GaussianSourceShellInput (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (a : O4SourceLabel) (L : ℝ) :
    O4OneSource (irDim (o4UVRadius D N) L) :=
  let b := o4UVRadius D N
  let V := o4LogNormalizedOneSource (o4GaussianSourceWeight D g N a j L)
  let jets := o4GaussianJets D g N j
  let z := if j = 0 then 0 else (gmt20MatchingParameters D).scalarRatio jets
  if j = 0 then V else
    TrivSqZeroExt.inl (rescaleEven (1+z)⁻¹ (V.fst - localQuadratic b L jets.nu jets.grad)) +
      TrivSqZeroExt.inr (rescaleEven (1+z)⁻¹ V.snd)

private theorem o4GaussianSourceShellInput_even (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (a : O4SourceLabel) (L : ℝ) :
    O4Even (o4GaussianSourceShellInput D g N j a L).fst ∧
    O4Even (o4GaussianSourceShellInput D g N j a L).snd := by
  let b := o4UVRadius D N
  let u : Fin (irDim b L) → ℂ := fun _ => -1
  let T := torus (chargeWeight u)
  let W := o4GaussianSourceWeight D g N a j L
  let V := o4LogNormalizedOneSource W
  obtain ⟨hW₁,hW₂⟩ := o4SourceWeight_even D g N a j L
  have hW : chargePair u 1 W = W := by
    apply TrivSqZeroExt.ext
    · exact hW₁
    · change (1 : ℂ) • T W.snd = W.snd
      change T W.snd = W.snd at hW₂
      rw [one_smul, hW₂]
  have hV : chargePair u 1 V = V := by unfold V; rw [charge_log, hW]
  have hV₁ : T V.fst = V.fst := congrArg TrivSqZeroExt.fst hV
  have hV₂ : T V.snd = V.snd := by
    have hs := congrArg TrivSqZeroExt.snd hV
    change (1 : ℂ) • T V.snd = V.snd at hs
    simpa only [one_smul] using hs
  by_cases hj : j = 0
  · simpa only [o4GaussianSourceShellInput, hj, ite_true, V, W] using
      (show O4Even V.fst ∧ O4Even V.snd from ⟨hV₁,hV₂⟩)
  let jets := o4GaussianJets D g N j
  let z := (gmt20MatchingParameters D).scalarRatio jets
  let Q := localQuadratic b L jets.nu jets.grad
  have hQ : T Q = Q := by
    have hmode (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
        T (phiMode b L p n w) = -phiMode b L p n w := by
      unfold phiMode
      split
      · simp only [T, u, phi, torus_gen, negChargeWeight, neg_one_smul]
      · rw [map_zero, neg_zero]
    simp only [Q, localQuadratic, map_smul, map_sum, map_mul, hmode, neg_mul_neg]
  have hA : T (rescaleEven (1+z)⁻¹ (V.fst-Q)) = rescaleEven (1+z)⁻¹ (V.fst-Q) := by
    rw [show T (rescaleEven (1+z)⁻¹ (V.fst-Q)) = _ from charge_rescale u _ _,
      map_sub, hV₁, hQ]
  have hB : T (rescaleEven (1+z)⁻¹ V.snd) = rescaleEven (1+z)⁻¹ V.snd := by
    rw [show T (rescaleEven (1+z)⁻¹ V.snd) = _ from charge_rescale u _ _, hV₂]
  have e₁ : O4Even (rescaleEven (1+z)⁻¹ (V.fst-Q)) := hA
  have e₂ : O4Even (rescaleEven (1+z)⁻¹ V.snd) := hB
  simpa [o4GaussianSourceShellInput, V, W, b, jets, z, Q, hj,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add] using And.intro e₁ e₂

/-- The actual next-shell marked weight is the finite moment sum with
one copy of the rescaled marked input and ordinary factors to its left.
The covariance and ordinary subtraction are those of S5 at this shell. -/
theorem o4GaussianSourceWeight_succ_snd_eq_moments (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (a : O4SourceLabel) (L : ℝ) :
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    let z := if j = 0 then 0 else P.scalarRatio (o4GaussianJets D g N j)
    let cov := P.shellCovariance b L (N+j) z
    let X := o4GaussianSourceShellInput D g N j a L
    (o4GaussianSourceWeight D g N a (j+1) L).snd =
      ∑ k ∈ Finset.range (4*irDim b L+1), (k.factorial : ℂ)⁻¹ •
        partialWick cov (substitute X.fst ^ k * substitute X.snd) := by
  intro b P z cov X
  have hX := (o4GaussianSourceShellInput_even D g N j a L).1
  have hcomm : Commute X.fst X.snd := o4Even_commute _ _ hX
  change (o4IntegrateOneSource cov X).snd = _
  exact o4IntegrateOneSource_snd_eq_moments cov _ _ hcomm

end TiltedIsing.Impl.RG
