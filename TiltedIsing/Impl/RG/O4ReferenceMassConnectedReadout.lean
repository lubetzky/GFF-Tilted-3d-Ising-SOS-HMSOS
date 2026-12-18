-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # The finite S5 mass insertion at the matching scale

§5.7.1 [`sec:sharp-source-flow`]. The mass character eliminates the
marked vacuum. The remaining finite logarithm is a signed sum with one
marked factor throughout.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock

/-- The mass insertion has no vacuum component on the actual S5 trajectory. -/
theorem o4GaussianSourceWeight_mass_scalarPart_eq_zero (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (L : ℝ) (a : O4SourceLabel) (ha : a.1 ≠ a.2) :
    scalarPart (o4GaussianSourceWeight D g N a j L).snd = 0 := by
  let u := modeWeight (o4UVRadius D N) L
  let X := o4GaussianSourceWeight D g N a j L
  let c := sourceCharge a
  have hc : c ≠ 1 := by
    intro he
    have hm : sourceCharge a = sourceCharge (1, 1) := by
      rw [show sourceCharge (1, 1) = 1 by norm_num [sourceCharge, chiralityWeight]]
      exact he
    rcases (sourceCharge_eq_iff a (1, 1)).mp hm with heq | ⟨hd, _⟩
    · exact ha (by rw [heq])
    · exact ha hd
  have hi := congrArg (fun Y => scalarPart (TrivSqZeroExt.snd Y)) (charge_weight_fixed D g N a j L)
  change scalarPart (c⁻¹ • torus (chargeWeight u) X.snd) = scalarPart X.snd at hi
  rw [map_smul, charge_scalar, smul_eq_mul] at hi
  have hv : (c⁻¹ - 1) * scalarPart X.snd = 0 := by rw [sub_mul, one_mul, hi, sub_self]
  exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr fun he => hc (inv_eq_one.mp he))

private theorem phiMode_pairs_commute (b L : ℝ) (p q r s : ℤ × ℤ) (a d e f : ℤˣ) :
    Commute (phiMode b L true p a * phiMode b L false q d)
      (phiMode b L true r e * phiMode b L false s f) := by
  classical
  unfold phiMode
  split_ifs <;> first
    | simp only [mul_zero, zero_mul, Commute.zero_left, Commute.zero_right]
    | exact gen_pair_comm _ _ _ _

/-- The unit bilinear commutes with the full smooth vertex before the integration. -/
theorem o4GaussianVertex_commute_unitBilinear (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (L : ℝ) (a : O4SourceLabel) :
    Commute (o4GaussianVertex D g N L) (o4UnitBilinear (o4UVRadius D N) L a) := by
  classical
  unfold o4GaussianVertex o4UnitBilinear
  dsimp only
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_right
  intro n _
  apply Commute.sum_left
  intro p _
  apply Commute.sum_left
  intro q _
  apply Commute.sum_left
  intro k _
  apply Commute.smul_left
  rw [mul_assoc (phiMode _ _ true p 1 * phiMode _ _ false q 1)]
  exact (phiMode_pairs_commute _ _ p q n n 1 1 a.1 a.2).mul_left
    (phiMode_pairs_commute _ _ k (p - q + k) n n (-1) (-1) a.1 a.2)

open scoped BigOperators

private theorem o4IntegrateOneSource_snd_eq_moments {m : ℕ} (cov : Fin m → ℂ)
    (X J : Alg m) (hc : Commute X J) :
    (o4IntegrateOneSource cov (X, J)).snd =
      ∑ k ∈ Finset.range (4 * m + 1), (k.factorial : ℂ)⁻¹ •
        partialWick cov (substitute X ^ k * substitute J) := by
  let U := substitute X
  let V := substitute J
  let v : O4OneSource m := (U, V)
  have hcomm : Commute U V := hc.map substitute
  change partialWick cov (∑ k ∈ Finset.range (4 * m + 2), (k.factorial : ℂ)⁻¹ • v ^ k).snd = _
  have hp (k : ℕ) : (v ^ k).snd = k • (U ^ k.pred * V) :=
    TrivSqZeroExt.snd_pow_of_smul_comm v k hcomm.eq.symm
  simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul, hp, map_sum]
  rw [Finset.sum_range_succ']
  simp only [zero_nsmul, smul_zero, map_zero, add_zero, Nat.pred_succ, map_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_nsmul]
  change (k.succ.factorial : ℂ)⁻¹ • (k.succ • partialWick cov (U ^ k * V)) =
    (k.factorial : ℂ)⁻¹ • partialWick cov (U ^ k * V)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  congr 1
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

/-- At the S5 matching scale the marked weight is the finite moment sum
with a single occurrence of the unit bilinear. -/
theorem o4GaussianSourceWeight_zero_snd_eq_moments (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (L : ℝ) (a : O4SourceLabel) :
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    let cov := fun i : Fin (irDim b L) =>
      let t := (irEquiv b L).symm i
      let p := adaptedMode L t.1.val
      (L : ℂ)^2 * ((P.irCutoff b 0 p - P.irCutoff b N p : ℝ) : ℂ) /
        P.dispersion t.2 (P.modeMomentum L t.1.val)
    let U := substitute (o4GaussianVertex D g N L)
    let J := substitute (o4UnitBilinear b L a)
    (o4GaussianSourceWeight D g N a 0 L).snd =
      ∑ k ∈ Finset.range (4 * irDim b L + 1),
        (k.factorial : ℂ)⁻¹ • partialWick cov (U ^ k * J) := by
  intro b P cov U J
  rw [o4GaussianSourceWeight]
  let input : O4OneSource (irDim b L) := ⟨o4GaussianVertex D g N L, o4UnitBilinear b L a⟩
  have hpair :
      TrivSqZeroExt.inl (o4GaussianVertex D g N L) + TrivSqZeroExt.inr (o4UnitBilinear b L a) =
        input := TrivSqZeroExt.inl_fst_add_inr_snd_eq input
  change (o4IntegrateOneSource cov
    (TrivSqZeroExt.inl (o4GaussianVertex D g N L) +
      TrivSqZeroExt.inr (o4UnitBilinear b L a))).snd = _
  rw [hpair]
  exact o4IntegrateOneSource_snd_eq_moments cov _ _ (o4GaussianVertex_commute_unitBilinear D g N L a)

/-- Signed finite logarithmic expansion for the actual mass potential. Each
term has one Wick-integrated marked weight and ordinary normalized factors
on either side. The charge removes the source derivative of the vacuum. -/
theorem o4GaussianSourcePotential_zero_mass_eq_logSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ)
    (a : O4SourceLabel) (ha : a.1 ≠ a.2) :
    let m := irDim (o4UVRadius D N) L
    let X := o4GaussianSourceWeight D g N a 0 L
    let s := scalarPart X.fst
    let u := s⁻¹ • X.fst - 1
    let v := s⁻¹ • X.snd
    o4GaussianSourcePotential D g N a 0 L =
      ∑ k ∈ Finset.range (4 * m + 2),
        ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) •
          ((List.range (k+1)).map fun i => u ^ (k-i) * v * u ^ i).sum := by
  intro m X s u v
  unfold o4GaussianSourcePotential o4LogNormalizedOneSource
  simp only [o4GaussianSourceWeight_mass_scalarPart_eq_zero D g N 0 L a ha, zero_mul,
    zero_smul, sub_zero, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul]
  rfl

/-- The ordered mode coefficient, as a linear functional on the finite action. -/
@[expose] noncomputable def o4BilinearModeFunctional (b L : ℝ) (n : ℤ × ℤ)
    (a : O4SourceLabel) : Alg (irDim b L) →ₗ[ℂ] ℂ := by
  classical
  exact if hn : n ∈ irModes b L then
    let i := phiIdx (irEquiv b L (⟨n, hn⟩, a.1)) true
    let k := phiIdx (irEquiv b L (⟨n, hn⟩, a.2)) false
    ((L : ℂ)^2 * (if i < k then 1 else -1)) • (basis _).coord {i, k}
  else 0

private theorem o4BilinearModeFunctional_apply (b L : ℝ) (n : ℤ × ℤ)
    (a : O4SourceLabel) (V : Alg (irDim b L)) :
    o4BilinearModeFunctional b L n a V = o4BilinearModeReadout b L V n a := by
  classical
  simp only [o4BilinearModeFunctional, o4BilinearModeReadout]
  split <;> simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
    Module.Basis.coord_apply]

/-- The linear average of the four ordered centered S5 mode probes. -/
@[expose] noncomputable def o4CenteredBilinearFunctional (b L : ℝ)
    (a : O4SourceLabel) : Alg (irDim b L) →ₗ[ℂ] ℂ :=
  (4 : ℂ)⁻¹ • (o4BilinearModeFunctional b L (0, 0) a + o4BilinearModeFunctional b L (-1, 0) a +
    o4BilinearModeFunctional b L (0, -1) a + o4BilinearModeFunctional b L (-1, -1) a)

private theorem o4CenteredBilinearFunctional_apply (b L : ℝ) (a : O4SourceLabel)
    (V : Alg (irDim b L)) :
    o4CenteredBilinearFunctional b L a V =
      (o4BilinearModeReadout b L V (0, 0) a + o4BilinearModeReadout b L V (-1, 0) a +
        o4BilinearModeReadout b L V (0, -1) a + o4BilinearModeReadout b L V (-1, -1) a) / 4 := by
  simp only [o4CenteredBilinearFunctional, LinearMap.smul_apply, LinearMap.add_apply,
    o4BilinearModeFunctional_apply, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

/-- The signed finite mass logarithm evaluated on the actual four centered
S5 mode probes, with the bare marked weight given by the finite moment sum. -/
theorem o4GaussianFiniteSourceJet_zero_mass_eq_logSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ)
    (a : O4SourceLabel) (ha : a.1 ≠ a.2) :
    let b := o4UVRadius D N
    let m := irDim b L
    let X := o4GaussianSourceWeight D g N a 0 L
    let s := scalarPart X.fst
    let u := s⁻¹ • X.fst - 1
    let v := s⁻¹ • X.snd
    o4GaussianFiniteSourceJet D g N 0 a a L =
      ∑ k ∈ Finset.range (4 * m + 2),
        ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
          o4CenteredBilinearFunctional b L a
            ((List.range (k+1)).map fun i => u ^ (k-i) * v * u ^ i).sum := by
  intro b m X s u v
  have hread : o4GaussianFiniteSourceJet D g N 0 a a L =
      o4CenteredBilinearFunctional b L a (o4GaussianSourcePotential D g N a 0 L) :=
    (o4CenteredBilinearFunctional_apply b L a _).symm
  rw [hread, o4GaussianSourcePotential_zero_mass_eq_logSum D g N L a ha, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

end TiltedIsing.Impl.RG
