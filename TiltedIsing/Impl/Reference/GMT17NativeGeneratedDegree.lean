-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeLinearSymmetryStep
public import TiltedIsing.Impl.Reference.GMT17NativeFiniteTrajectory
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Degree conditions for the native connected expansion

Changing the sign of every Majorana field fixes the physical input,
the kinetic subtraction, and the Wick contractions. This yields even
generated degrees at every finite scale. The vacuum condition at one
step gives the zero scalar term of the next normalized potential.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann

private def reverseFields (m : ℕ) : Gen m →ₗ[ℂ] Gen m := -LinearMap.id

private theorem reverseFields_apply (m : ℕ) (u : Gen m) :
    reverseFields m u = (-1 : ℂ) • u := by simp [reverseFields]

private theorem reverseFields_map_eq_torus (m : ℕ) :
    ExteriorAlgebra.map (reverseFields m) = torus (fun _ => (-1 : ℂ)) := by
  apply ExteriorAlgebra.hom_ext
  refine (Pi.basisFun ℂ (Fin (4 * m))).ext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, Pi.basisFun_apply, ExteriorAlgebra.map_apply_ι,
    reverseFields_apply, map_smul, ← gen, torus_gen]

private theorem reverseFields_map_word (m : ℕ) {k : ℕ} (u : Fin k → Gen m) (hk : Even k) :
    ExteriorAlgebra.map (reverseFields m) (ExteriorAlgebra.ιMulti ℂ k u) =
      ExteriorAlgebra.ιMulti ℂ k u := by
  rw [ExteriorAlgebra.map_apply_ιMulti]
  change ExteriorAlgebra.ιMulti ℂ k (fun i => reverseFields m (u i)) = _
  simp only [reverseFields_apply]
  have h := (ExteriorAlgebra.ιMulti ℂ k (M := Gen m)).toMultilinearMap.map_smul_univ
    (fun _ => (-1 : ℂ)) u
  change (ExteriorAlgebra.ιMulti ℂ k (M := Gen m)).toMultilinearMap
      (fun i => (-1 : ℂ) • u i) = (ExteriorAlgebra.ιMulti ℂ k (M := Gen m)).toMultilinearMap u
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow, one_smul] using h

private theorem reverseFields_map_higher (n : ℕ) (v : ℝ) :
    ExteriorAlgebra.map (reverseFields (pairCount n)) (bareHigher n v) = bareHigher n v := by
  simp only [bareHigher, map_sum]
  apply Finset.sum_congr rfl
  intro dir _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · rw [contourVertex, map_smul, reverseFields_map_word _ _ (even_two_mul k)]
  · rw [map_zero]

private theorem reverseFields_map_bare (n : ℕ) (v : ℝ) :
    ExteriorAlgebra.map (reverseFields (pairCount n)) (barePotential n v) = barePotential n v := by
  have hP (x : Site n) :
      ExteriorAlgebra.map (reverseFields (pairCount n)) (plaquetteVertex n (liftSite x)) =
        plaquetteVertex n (liftSite x) := by
    rw [plaquetteVertex, reverseFields_map_word _ _ (by decide : Even 4)]
  simp only [barePotential, map_add, map_smul, map_sum, reverseFields_map_higher, hP]

private theorem reverseFields_map_kinetic (n : ℕ) (V : Alg (pairCount n)) :
    ExteriorAlgebra.map (reverseFields (pairCount n)) (kineticPotential n V) =
      kineticPotential n V := by
  simp [kineticPotential, map_sum, map_add, map_mul, map_smul, ExteriorAlgebra.map_apply_ι,
    reverseFields_apply]

private theorem reverseFields_map_finitePotential (n j : ℕ) (v : ℝ) :
    ExteriorAlgebra.map (reverseFields (pairCount n)) (finitePotential n v j) =
      finitePotential n v j := by
  induction j with
  | zero => exact reverseFields_map_bare n v
  | succ j ih =>
    change ExteriorAlgebra.map (reverseFields (pairCount n))
      (connectedStep n j (finitePotential n v j)) = _
    exact map_connectedStep_of_fieldSymmetry n j _ (reverseFields (pairCount n)) id (fun _ => -1)
      (fun _ => reverseFields_apply _ _) (fun _ => reverseFields_apply _ _)
      (fun _ _ => by simp) ih (reverseFields_map_kinetic n _)

/-- Odd-degree coefficients vanish on the actual generated finite potential. -/
theorem finitePotential_even_support (n j : ℕ) (v : ℝ)
    (S : Finset (Fin (4 * pairCount n))) (hS : (basis (pairCount n)).repr (finitePotential n v j) S ≠ 0) :
    Even S.card := by
  have h := congrArg (fun W => (basis (pairCount n)).repr W S) (reverseFields_map_finitePotential n j v)
  rw [reverseFields_map_eq_torus, repr_torus] at h
  simp only [Finset.prod_const] at h
  by_contra hodd
  have hpow : (-1 : ℂ) ^ S.card = -1 := (Nat.not_even_iff_odd.mp hodd).neg_one_pow
  rw [hpow, neg_one_mul] at h
  exact hS (CharZero.neg_eq_self_iff.mp h)

/-- For the next connected series the scalar-free input follows from
nonvanishing of the preceding shell vacuum. -/
theorem finitePotential_succ_scalar_zero_of_vacuum_ne (n j : ℕ) (v : ℝ)
    (h : scalarPart (shellIntegral n j (finitePotential n v j)) ≠ 0) :
    scalarPart (finitePotential n v (j + 1)) = 0 :=
  scalarPart_logNormalized h

end TiltedIsing.Impl.Reference.GMT17Native
