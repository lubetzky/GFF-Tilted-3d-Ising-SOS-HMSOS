-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLocalization
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldCovariance
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldDifference
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldGradient
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldJet
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldQuadraticRemainder
import Mathlib.Tactic

/-! # Grouped plane fields

A single field occurrence can carry a finite linear combination of
lattice probes. The symmetric gradient of (6.10) and the field differences
of (6.55) are such occurrences. Their covariance is computed before the
absolute value of a contraction, as required by (6.56) and (6.59).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

@[simp] theorem planeFieldCovariance_at_left (C : Leg → Leg → ℂ)
    (a : Leg) (B : PlaneField) :
    planeFieldCovariance C (planeFieldAt a) B = Finsupp.linearCombination ℂ (C a) B := by
  simp [planeFieldCovariance, planeFieldAt]

@[simp] theorem planeFieldCovariance_at (C : Leg → Leg → ℂ) (a b : Leg) :
    planeFieldCovariance C (planeFieldAt a) (planeFieldAt b) = C a b := by
  rw [planeFieldCovariance_at_left]
  simp [planeFieldAt]

/-- A difference occupying a single end of a line stays grouped. -/
theorem planeFieldCovariance_difference (C : Leg → Leg → ℂ)
    (x y : Position) (γ : Fin 4) (B : PlaneField) :
    planeFieldCovariance C (planeFieldDifference x y γ) B =
      planeFieldCovariance C (planeFieldAt (x, γ)) B -
        planeFieldCovariance C (planeFieldAt (y, γ)) B := by
  simp [planeFieldDifference]

/-- When both ends are differences the line is a single double difference. -/
theorem planeFieldCovariance_two_differences (C : Leg → Leg → ℂ)
    (x y u v : Position) (γ δ : Fin 4) :
    planeFieldCovariance C (planeFieldDifference x y γ) (planeFieldDifference u v δ) =
      (C (x, γ) (u, δ) - C (x, γ) (v, δ)) -
        (C (y, γ) (u, δ) - C (y, γ) (v, δ)) := by
  simp only [planeFieldDifference, map_sub, LinearMap.sub_apply, planeFieldCovariance_at]
  ring

theorem planeFieldCovariance_quadratic_remainder (C : Leg → Leg → ℂ)
    (x y : Position) (γ : Fin 4) (b : Leg) :
    planeFieldCovariance C (planeFieldQuadraticRemainder x y γ) (planeFieldAt b) =
      C (y, γ) b -
        (C (x, γ) b +
          ((y - x).1 : ℂ) / 2 * (C (x + e₁, γ) b - C (x - e₁, γ) b) +
          ((y - x).2 : ℂ) / 2 * (C (x + e₂, γ) b - C (x - e₂, γ) b)) := by
  simp only [planeFieldQuadraticRemainder, planeFieldJet, planeFieldGradient,
    planeFieldDifference, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, planeFieldCovariance_at, smul_eq_mul, div_eq_mul_inv, mul_assoc,
    one_mul]

/-- Alternating coefficient of an ordered product of physical field probes.
The determinant performs the finite signed sum over assignments to the
external legs. The factorial is the ordered-word convention of (6.5)
and the phase factors convert from physical fields to its stripped
kernels. This specifies an extension to all external site/color words. -/
noncomputable def planeFieldWordCoefficient {m : ℕ}
    (F : Fin (2 * (m + 1)) → PlaneField) (w : Fin (2 * (m + 1)) → Leg) : ℂ :=
  (((2 * (m + 1)).factorial : ℂ)⁻¹ * ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) *
    (Matrix.of fun i j => F i (w j)).det

/-- The coefficient extraction imposes (6.6), including outside the
slow support where (6.52) only prescribes the polynomial on slow fields. -/
theorem planeFieldWordCoefficient_alternating {m : ℕ}
    (F : Fin (2 * (m + 1)) → PlaneField) (w : Fin (2 * (m + 1)) → Leg)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    planeFieldWordCoefficient F (w ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeFieldWordCoefficient F w := by
  rw [planeFieldWordCoefficient, planeFieldWordCoefficient]
  rw [show (∏ i, (fermiPhase ((w ∘ σ) i).2 ((w ∘ σ) i).1)⁻¹) =
      ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹ from
    Equiv.prod_comp σ (fun i => (fermiPhase (w i).2 (w i).1)⁻¹)]
  rw [show (Matrix.of fun i j => F i ((w ∘ σ) j)) =
      (Matrix.of fun i j => F i (w j)).submatrix id σ from rfl,
    Matrix.det_permute']
  ring

/-- At distinct external legs the corresponding ordered point word
has determinant one. This fixes the factorial and the external
phase normalization in the fixed-datum comparison. -/
theorem planeFieldWordCoefficient_at_self_of_injective {m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) (hw : Function.Injective w) :
    planeFieldWordCoefficient (fun i => planeFieldAt (w i)) w =
      ((2 * (m + 1)).factorial : ℂ)⁻¹ * ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹ := by
  classical
  have hM :
      (Matrix.of fun i j => planeFieldAt (w i) (w j)) =
        (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ) := by
    ext i j
    simp [planeFieldAt, Finsupp.single_apply, Matrix.one_apply, hw.eq_iff, eq_comm]
  rw [planeFieldWordCoefficient, hM, Matrix.det_one, mul_one]

/-- A difference in a surviving field remains a single occurrence
through the final alternating extraction. -/
theorem planeFieldWordCoefficient_update_sub {m : ℕ}
    (F : Fin (2 * (m + 1)) → PlaneField) (j : Fin (2 * (m + 1)))
    (A B : PlaneField) (w : Fin (2 * (m + 1)) → Leg) :
    planeFieldWordCoefficient (Function.update F j (A - B)) w =
      planeFieldWordCoefficient (Function.update F j A) w -
        planeFieldWordCoefficient (Function.update F j B) w := by
  classical
  let M := Matrix.of fun i k => F i (w k)
  have hu (G : PlaneField) : (Matrix.of fun i k => (Function.update F j G i) (w k)) =
      M.updateRow j (fun k => G (w k)) := by
    ext i k
    by_cases h : i = j <;> simp [Matrix.updateRow_apply, M, h]
  have hsub : (fun k => (A - B) (w k)) =
      (fun k => A (w k)) + (-1 : ℂ) • (fun k => B (w k)) := by
    ext k
    simp [Pi.smul_apply, sub_eq_add_neg]
  simp only [planeFieldWordCoefficient, hu]
  rw [hsub, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

/-- A quartic word with its first `k+1` positions set to the root.
The color stays attached to the occurrence even when its position moves. -/
noncomputable def planeQuarticPartialCollapse (w : Fin 4 → Leg) (k : Fin 4) :
    Fin 4 → PlaneField :=
  fun i => planeFieldAt (if i ≤ k then (w 0).1 else (w i).1, (w i).2)

/-- A three-term telescope for the massless quartic subtraction of GMT17
(6.55), p. 56. Term `k` keeps the first `k+1` positions at the root and
changes the next slot to a single difference. In the paper's one-based
labels this collapses slots 2, 3, 4. GMT17 collapses slots 4, 3, 2.
The individual terms differ. Both signed telescopes give the original
word minus the fully collapsed word. -/
noncomputable def planeQuarticRemainderWord (w : Fin 4 → Leg) (k : Fin 3) :
    Fin 4 → PlaneField :=
  Function.update (planeQuarticPartialCollapse w k.castSucc) k.succ
    (planeFieldDifference (w k.succ).1 (w 0).1 (w k.succ).2)

private theorem planeQuarticPartialCollapse_update (w : Fin 4 → Leg) (k : Fin 3) :
    Function.update (planeQuarticPartialCollapse w k.castSucc) k.succ
        (planeFieldAt ((w 0).1, (w k.succ).2)) = planeQuarticPartialCollapse w k.succ := by
  funext i
  by_cases hi : i = k.succ
  · simp [hi, planeQuarticPartialCollapse]
  have hk : i ≤ k.castSucc ↔ i ≤ k.succ := by
    have hne : i.val ≠ k.succ.val := fun h => hi (Fin.ext h)
    change i.val ≤ k.val ↔ i.val ≤ k.val + 1
    change i.val ≠ k.val + 1 at hne
    omega
  simp [hi, planeQuarticPartialCollapse, hk]

/-- Exact alternating-coefficient form of the quartic telescoping in
(6.55). Each term with a difference is available as a single word for
the next connected contraction. -/
theorem planeQuarticRemainderWord_sum_coefficient (w v : Fin 4 → Leg) :
    (∑ k : Fin 3, planeFieldWordCoefficient (m := 1) (planeQuarticRemainderWord w k) v) =
      planeFieldWordCoefficient (m := 1) (fun i => planeFieldAt (w i)) v -
        planeFieldWordCoefficient (m := 1) (fun i => planeFieldAt ((w 0).1, (w i).2)) v := by
  have hterm (k : Fin 3) :
      planeFieldWordCoefficient (m := 1) (planeQuarticRemainderWord w k) v =
        planeFieldWordCoefficient (m := 1) (planeQuarticPartialCollapse w k.castSucc) v -
          planeFieldWordCoefficient (m := 1) (planeQuarticPartialCollapse w k.succ) v := by
    rw [planeQuarticRemainderWord, planeFieldDifference, planeFieldWordCoefficient_update_sub,
      planeQuarticPartialCollapse_update]
    have hk : planeQuarticPartialCollapse w k.castSucc k.succ = planeFieldAt (w k.succ) := by
      have h : ¬ k.succ ≤ k.castSucc := by
        change ¬ k.val + 1 ≤ k.val
        omega
      simp [planeQuarticPartialCollapse, h]
    rw [← hk, Function.update_eq_self]
  have htel (f : Fin 4 → ℂ) : (∑ k : Fin 3, (f k.castSucc - f k.succ)) = f 0 - f 3 := by
    rw [Fin.sum_univ_three]
    change (f 0 - f 1) + (f 1 - f 2) + (f 2 - f 3) = f 0 - f 3
    ring
  simp_rw [hterm]
  rw [htel (fun i => planeFieldWordCoefficient (m := 1) (planeQuarticPartialCollapse w i) v)]
  have ht (i : Fin 4) : planeQuarticPartialCollapse w 3 i = planeFieldAt ((w 0).1, (w i).2) := by
    have hi : i ≤ 3 := by
      change i.val ≤ 3
      omega
    simp [planeQuarticPartialCollapse, hi]
  have hz (i : Fin 4) : planeQuarticPartialCollapse w 0 i = planeFieldAt (w i) := by
    by_cases h : i = 0
    · simp [planeQuarticPartialCollapse, h]
    have hi : ¬ i ≤ 0 := fun hn => h (le_antisymm hn (Fin.zero_le i))
    simp [planeQuarticPartialCollapse, hi]
  rw [show planeQuarticPartialCollapse w 0 = fun i => planeFieldAt (w i) from funext hz,
    show planeQuarticPartialCollapse w 3 = fun i => planeFieldAt ((w 0).1, (w i).2) from funext ht]

end TiltedIsing.Impl.Reference.GMT17Native
