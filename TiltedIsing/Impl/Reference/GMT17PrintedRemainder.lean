-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedProbes
public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedFields
public import TiltedIsing.External.Defs.GMT17PrintedQuadraticRemainderWord
public import TiltedIsing.External.Defs.GMT17PrintedQuarticRemainderWords
import Mathlib.Tactic

/-! # Finite remainder words of the printed tree recursion

The kernel weight, including its Fermi phases, stays attached to its
original coordinates. These operations change only the field factors, as
in (6.10), (6.11) and (6.55). On an external leg we test the resulting
field, including its difference or symmetric gradient, as in (6.65).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Insert one relative packet in an external field occurrence, (6.5),
pp. 46–47. The kernel weight already contains the phases at the
original positions. A surviving field difference is tested as a whole,
in the field factor of (6.64)–(6.65), p. 61. -/
noncomputable def fieldTest {j n : ℕ} (q : Probe j n) (i : Fin n) : PlaneField →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun a : Leg =>
    if a.2 = q.color i then packetAt (q.packet i) a.1 else 0

/-- Ordered coefficient of a word of external fields in (6.5) and
(6.64)–(6.65), pp. 46 and 61. Each column is a different Grassmann
generator. The determinant performs the signed external assignment. -/
noncomputable def wordTest {j n : ℕ} (q : Probe j n)
    (F : Fin n → PlaneField) : ℂ :=
  (Matrix.of fun i t => fieldTest q t (F i)).det

/-- External tests preserve the signed difference in one field slot. -/
theorem wordTest_update_sub {j n : ℕ} (q : Probe j n) (F : Fin n → PlaneField)
    (i : Fin n) (A B : PlaneField) :
    wordTest q (Function.update F i (A - B)) =
      wordTest q (Function.update F i A) - wordTest q (Function.update F i B) := by
  classical
  let M := Matrix.of fun i t => fieldTest q t (F i)
  have hu (G : PlaneField) :
      (Matrix.of fun k t => fieldTest q t (Function.update F i G k)) =
        M.updateRow i (fun t => fieldTest q t G) := by
    ext k t
    by_cases h : k = i <;> simp [Matrix.updateRow_apply, M, h]
  have hs : (fun t => fieldTest q t (A - B)) =
      (fun t => fieldTest q t A) + (-1 : ℂ) • (fun t => fieldTest q t B) := by
    ext t
    simp [sub_eq_add_neg]
  simp only [wordTest, hu]
  rw [hs, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

theorem wordTest_quadraticRemainder {j : ℕ} (q : Probe j 2) (w : Fin 2 → Leg) :
    wordTest q (quadraticRemainderWord w) =
      wordTest q (fun i => planeFieldAt (w i)) -
        wordTest q ![planeFieldAt (w 0), planeFieldJet (w 0).1 (w 1).1 (w 1).2] := by
  let F : Fin 2 → PlaneField := fun i => planeFieldAt (w i)
  have hu (A : PlaneField) : Function.update F 1 A = ![planeFieldAt (w 0), A] := by
    funext i
    fin_cases i <;> simp [F]
  have h := wordTest_update_sub q F 1 (planeFieldAt (w 1))
    (planeFieldJet (w 0).1 (w 1).1 (w 1).2)
  rw [show planeFieldAt (w 1) = F 1 from rfl, Function.update_eq_self] at h
  simpa only [hu, quadraticRemainderWord, planeFieldQuadraticRemainder] using h

private theorem wordTest_quartic_telescope {j : ℕ} (q : Probe j 4) (a b c d B C D : PlaneField) :
    wordTest q ![a, b, c, d - D] + wordTest q ![a, b, c - C, D] +
      wordTest q ![a, b - B, C, D] = wordTest q ![a, b, c, d] - wordTest q ![a, B, C, D] := by
  have h₁ (U : PlaneField) : Function.update ![a, b, c, d] 3 U = ![a, b, c, U] := by
    funext i
    fin_cases i <;> simp
  have h₂ (U : PlaneField) : Function.update ![a, b, c, D] 2 U = ![a, b, U, D] := by
    funext i
    fin_cases i <;> simp
  have h₃ (U : PlaneField) : Function.update ![a, b, C, D] 1 U = ![a, U, C, D] := by
    funext i
    fin_cases i <;> simp
  rw [← h₁ (d - D), ← h₂ (c - C), ← h₃ (b - B), wordTest_update_sub,
    wordTest_update_sub, wordTest_update_sub, h₁, h₁, h₂, h₂, h₃, h₃]
  ring

/-- The three printed quartic terms are exactly (1-L) on the slow
test, with every field difference outside the kernel weight. -/
theorem wordTest_quarticRemainder {j : ℕ} (q : Probe j 4) (w : Fin 4 → Leg) :
    (∑ i, wordTest q (quarticRemainderWords w i)) =
      wordTest q (fun i => planeFieldAt (w i)) -
        wordTest q (fun i => planeFieldAt ((w 0).1, (w i).2)) := by
  rw [Fin.sum_univ_three]
  simp only [quarticRemainderWords, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have horiginal : (fun i : Fin 4 => planeFieldAt (w i)) =
      ![planeFieldAt (w 0), planeFieldAt (w 1), planeFieldAt (w 2), planeFieldAt (w 3)] := by
    funext i
    fin_cases i <;> rfl
  have hcollapse : (fun i : Fin 4 => planeFieldAt ((w 0).1, (w i).2)) =
      ![planeFieldAt (w 0), planeFieldAt ((w 0).1, (w 1).2), planeFieldAt ((w 0).1, (w 2).2),
        planeFieldAt ((w 0).1, (w 3).2)] := by
    funext i
    fin_cases i <;> rfl
  rw [horiginal, hcollapse]
  exact wordTest_quartic_telescope q _ _ _ _ _ _ _

end TiltedIsing.Impl.Reference.GMT17Printed
