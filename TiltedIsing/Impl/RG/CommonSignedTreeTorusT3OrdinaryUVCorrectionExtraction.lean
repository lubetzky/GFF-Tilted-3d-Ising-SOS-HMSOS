-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSection
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # The coefficient of the four finite-section receiving tests -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The degree-`n` coefficient of the determinant of four finite-section
receiving tests distributes `n` insertions among the four original legs.
Here `L k i j` is the receiving test `j` on the leg `i` after the
`k`th power of its signed reciprocal insertion. -/
theorem physicalT3_finiteSection_quarticDet_coeff
    (n : ℕ) (L : Fin (n+1) → Fin 4 → Fin 4 → ℂ) :
    let T := Matrix.of fun i j =>
      ∑ k : Fin (n+1), Polynomial.monomial k.val (L k i j)
    T.det.coeff n = ∑ r : Fin 4 → Fin (n+1),
      if (∑ i, (r i).val) = n
      then (Matrix.of (fun i j => L (r i) i j)).det else 0 := by
  intro T
  let g (i : Fin 4) (k : Fin (n+1)) (j : Fin 4) := Polynomial.monomial k.val (L k i j)
  have hT : T = Matrix.of (fun i => ∑ k, g i k) := by
    ext i j
    simp [T, g]
  have hsum :
      (Matrix.of (fun i => ∑ k, g i k)).det =
        ∑ r : Fin 4 → Fin (n+1), (Matrix.of (fun i => g i (r i))).det :=
    (Matrix.detRowAlternating :
      (Fin 4 → Polynomial ℂ) [⋀^Fin 4]→ₗ[Polynomial ℂ] Polynomial ℂ).toMultilinearMap.map_sum g
  rw [hT, hsum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r _
  let A := Matrix.of (fun i j => L (r i) i j)
  have hmat : Matrix.of (fun i => g i (r i)) =
      Matrix.of (fun i j =>
        (Polynomial.X : Polynomial ℂ) ^ (r i).val * (Polynomial.C.mapMatrix A) i j) := by
    apply Matrix.ext
    intro i j
    change Polynomial.monomial (r i).val (L (r i) i j) =
      (Polynomial.X : Polynomial ℂ) ^ (r i).val * Polynomial.C (L (r i) i j)
    rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hmat, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum,
    ← (Polynomial.C : ℂ →+* Polynomial ℂ).map_det A, mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]

end TiltedIsing.Impl.RG.Packet3
