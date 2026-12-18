-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionExtraction
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Finite-section Neumann chain summands -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A chain step stores the contracted slot of a compensator and the slot
from which the chain continues after that compensator. -/
abbrev PhysicalT3NeumannChain (ι : Type*) (k : ℕ) := Fin k → ι × ι

/-- The signed matrix summand of one insertion, in the direction from the
primitive slot to the receiving slot. The matrix (J) is in black–white
order. -/
@[expose] noncomputable def physicalT3NeumannLink {ι : Type*}
    (C J : Matrix ι ι ℂ) (black : Bool) (i b j : ι) : ℂ :=
  if black then -(C i b * J j b) else -(C b i * J b j)

/-- Multiply the signed insertion factors along a chain and evaluate the
receiving test at its last slot. A length-zero chain tests its start. -/
@[expose] noncomputable def physicalT3NeumannChainWeight {ι : Type*}
    (C J : Matrix ι ι ℂ) (black : Bool) (test : ι → ℂ) :
    (k : ℕ) → ι → PhysicalT3NeumannChain ι k → ℂ
  | 0, i, _ => test i
  | k+1, i, path =>
    physicalT3NeumannLink C J black i (path 0).1 (path 0).2 *
      physicalT3NeumannChainWeight C J black test k (path 0).2 (path ∘ Fin.succ)

/-- The reciprocal insertion in the original generator convention. -/
@[expose] noncomputable def physicalT3NeumannInsertion {ι : Type*} [Fintype ι]
    (C J : Matrix ι ι ℂ) (black : Bool) : Matrix ι ι ℂ :=
  if black then -(C * J.transpose) else -((J.transpose * C).transpose)

/-- A matrix entry of either signed reciprocal insertion is the sum over
the original contracted slot. -/
theorem physicalT3_neumannInsertion_apply {ι : Type*} [Fintype ι]
    (C J : Matrix ι ι ℂ) (black : Bool) (i j : ι) :
    physicalT3NeumannInsertion C J black i j =
      ∑ b, physicalT3NeumannLink C J black i b j := by
  cases black
  · simp [physicalT3NeumannInsertion, physicalT3NeumannLink, Matrix.mul_apply,
      ← Finset.sum_neg_distrib, mul_comm]
  · simp [physicalT3NeumannInsertion, physicalT3NeumannLink, Matrix.mul_apply,
      ← Finset.sum_neg_distrib]

/-- Every power of the native reciprocal insertion has the explicit
finite sum over chains, with the receiving test on the final slot. -/
theorem physicalT3_neumannPower_mulVec_eq_sum_chains {ι : Type*}
    [Fintype ι] [DecidableEq ι] (C J : Matrix ι ι ℂ) (black : Bool)
    (test : ι → ℂ) (k : ℕ) (i : ι) :
    ((physicalT3NeumannInsertion C J black ^ k).mulVec test) i =
      ∑ path : PhysicalT3NeumannChain ι k,
        physicalT3NeumannChainWeight C J black test k i path := by
  induction k generalizing i with
  | zero =>
    simp [PhysicalT3NeumannChain, physicalT3NeumannChainWeight]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ι × ι)
    let term (p : (ι × ι) × PhysicalT3NeumannChain ι k) :=
      physicalT3NeumannLink C J black i p.1.1 p.1.2 *
        physicalT3NeumannChainWeight C J black test k p.1.2 p.2
    calc
      _ = ∑ j, ∑ b, ∑ path : PhysicalT3NeumannChain ι k, term ((b,j),path) := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec]
        simp only [dotProduct, physicalT3_neumannInsertion_apply, ih, Finset.sum_mul,
          Finset.mul_sum, term]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ p, term p := by
        simp only [Fintype.sum_prod_type]
        exact Finset.sum_comm
      _ = _ := Fintype.sum_equiv e term _ (fun p => by
        simp only [term, e, Fin.consEquiv, Equiv.coe_fn_mk, physicalT3NeumannChainWeight,
          Fin.cons_zero, Fin.cons_comp_succ])

private theorem quarticDet_eq_sum_rows
    {A : Fin 4 → Type*} [∀ i, Fintype (A i)] (row : (i : Fin 4) → A i → Fin 4 → ℂ) :
    (Matrix.of (fun i j => ∑ a, row i a j)).det =
      ∑ a : (i : Fin 4) → A i, (Matrix.of (fun i => row i (a i))).det := by
  classical
  have hrow : Matrix.of (fun i j => ∑ a, row i a j) = Matrix.of (fun i => ∑ a, row i a) := by
    ext i j
    simp only [Matrix.of_apply, Finset.sum_apply]
  rw [hrow]
  exact (Matrix.detRowAlternating :
    (Fin 4 → ℂ) [⋀^Fin 4]→ₗ[ℂ] ℂ).toMultilinearMap.map_sum row

/-- All four length assignments and their signed receiving test. For a
fixed original primitive, the determinant implements the upper
alternation in its original receiving order. -/
theorem physicalT3_neumannQuartic_coeff_eq_chainDet {ι : Type*}
    [Fintype ι] [DecidableEq ι] (C J : Matrix ι ι ℂ)
    (black : Fin 4 → Bool) (primitive : Fin 4 → ι)
    (test : Fin 4 → ι → ℂ) (n : ℕ) :
    let L (k : Fin (n+1)) (i j : Fin 4) :=
      ((physicalT3NeumannInsertion C J (black i) ^ k.val).mulVec (test j)) (primitive i)
    let T := Matrix.of fun i j => ∑ k : Fin (n+1), Polynomial.monomial k.val (L k i j)
    T.det.coeff n = ∑ r : Fin 4 → Fin (n+1),
      if (∑ i, (r i).val) = n
      then (∑ path : (i : Fin 4) → PhysicalT3NeumannChain ι (r i).val,
        (Matrix.of (fun i j => physicalT3NeumannChainWeight C J (black i)
          (test j) (r i).val (primitive i) (path i))).det)
      else 0 := by
  intro L T
  rw [physicalT3_finiteSection_quarticDet_coeff n L]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> try rfl
  change (Matrix.of (fun i j =>
    ((physicalT3NeumannInsertion C J (black i) ^ (r i).val).mulVec (test j))
      (primitive i))).det = _
  simp_rw [physicalT3_neumannPower_mulVec_eq_sum_chains]
  exact quarticDet_eq_sum_rows (fun i path j =>
    physicalT3NeumannChainWeight C J (black i) (test j) (r i).val (primitive i) path)

end TiltedIsing.Impl.RG.Packet3
