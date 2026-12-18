-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedResolvent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-! # The tagged Taylor readout of the full residual determinant -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Matrix.Norms.Operator

private def AgreesThrough (f : ℂ → ℂ) (P : Polynomial ℂ) (n : ℕ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ k ≤ n, iteratedDeriv k f 0 = (k.factorial : ℂ) * P.coeff k

private theorem agreesThrough_const (a : ℂ) (n : ℕ) :
    AgreesThrough (fun _ => a) (Polynomial.C a) n := by
  refine ⟨analyticAt_const, fun k _ => ?_⟩
  by_cases h : k = 0 <;> simp [iteratedDeriv_const, Polynomial.coeff_C, h]

private theorem agreesThrough_sum {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (P : ι → Polynomial ℂ) {n : ℕ}
    (h : ∀ i ∈ S, AgreesThrough (f i) (P i) n) :
    AgreesThrough (fun z => ∑ i ∈ S, f i z) (∑ i ∈ S, P i) n := by
  refine ⟨Finset.analyticAt_fun_sum S (fun i hi => (h i hi).1), fun k hk => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => (h i hi).1.contDiffAt),
    Polynomial.finsetSum_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 k hk

private theorem agreesThrough_add {f g : ℂ → ℂ} {P Q : Polynomial ℂ} {n : ℕ}
    (hf : AgreesThrough f P n) (hg : AgreesThrough g Q n) :
    AgreesThrough (fun z => f z + g z) (P + Q) n := by
  refine ⟨hf.1.fun_add hg.1, fun k hk => ?_⟩
  rw [iteratedDeriv_fun_add hf.1.contDiffAt hg.1.contDiffAt,
    Polynomial.coeff_add, hf.2 k hk, hg.2 k hk, mul_add]

private theorem agreesThrough_mul {f g : ℂ → ℂ} {P Q : Polynomial ℂ} {n : ℕ}
    (hf : AgreesThrough f P n) (hg : AgreesThrough g Q n) :
    AgreesThrough (fun z => f z * g z) (P * Q) n := by
  refine ⟨hf.1.fun_mul hg.1, fun k hk => ?_⟩
  rw [iteratedDeriv_fun_mul hf.1.contDiffAt hg.1.contDiffAt, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hn : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k-i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [hf.2 i (hik.trans hk), hg.2 (k-i) ((Nat.sub_le _ _).trans hk), ← hn]
  ring

private theorem agreesThrough_prod {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (P : ι → Polynomial ℂ) {n : ℕ}
    (h : ∀ i ∈ S, AgreesThrough (f i) (P i) n) :
    AgreesThrough (fun z => ∏ i ∈ S, f i z) (∏ i ∈ S, P i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using agreesThrough_const 1 n
  | @insert i S hi ih =>
      simpa only [Finset.prod_insert hi] using agreesThrough_mul
        (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem agreesThrough_det {q n : ℕ}
    (f : ℂ → Matrix (Fin q) (Fin q) ℂ) (P : Matrix (Fin q) (Fin q) (Polynomial ℂ))
    (h : ∀ i j, AgreesThrough (fun z => f z i j) (P i j) n) :
    AgreesThrough (fun z => (f z).det) P.det n := by
  classical
  simp only [Matrix.det_apply']
  apply agreesThrough_sum
  intro σ _
  exact agreesThrough_mul
    (by simpa only [map_intCast] using agreesThrough_const (σ.sign : ℂ) n)
    (agreesThrough_prod Finset.univ _ _ (fun i _ => h (σ i) i))

private theorem agreesThrough_reciprocal {m : ℕ}
    (N : Matrix (Fin m) (Fin m) ℂ) (read : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ) (n : ℕ) :
    AgreesThrough (fun z : ℂ => read ((1 - z • N)⁻¹))
      (∑ k : Fin (n+1), Polynomial.monomial k.val (read (N ^ k.val))) n := by
  refine ⟨?_, fun k hk => ?_⟩
  · have h := (read.comp_hasFPowerSeriesOnBall
      (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ N)).analyticAt
    change AnalyticAt ℂ (fun z : ℂ => read (Ring.inverse (1 - z • N))) 0 at h
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using h
  · rw [physicalT3_taggedReciprocal_iteratedDeriv, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n+1))]
    · simp [smul_eq_mul]
    · intro l _ hl
      exact ite_eq_right (fun he => hl (Fin.ext he))
    · simp

/-- The full residual determinant has the joint signed cofactor formula
for its actual Taylor derivative. The linear map can include the two site
lifts, the original residual deletion maps and the forest interpolation
factors at a fixed point of the forest cube. -/
theorem physicalT3_residualReciprocal_det_iteratedDeriv
    {q m : ℕ} (N : Matrix (Fin m) (Fin m) ℂ) (A : Matrix (Fin q) (Fin q) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (A + D ((1 - z • N)⁻¹)).det) 0 =
      (n.factorial : ℂ) * (∑ S : Finset (Fin q), ∑ partner : S → Fin q,
        ∑ order : S → Fin (n+1),
          if (∑ i : S, (order i).val) = n then
            (∏ i : S, D (N ^ (order i).val) i (partner i)) *
              physicalT3CorrectionRowsCofactor A S partner
          else 0) := by
  classical
  let L (k : Fin (n+1)) := D (N ^ k.val)
  let P := Polynomial.C.mapMatrix A +
    Matrix.of (fun i j => ∑ k : Fin (n+1), Polynomial.monomial k.val (L k i j))
  have hentry (i j : Fin q) :
      AgreesThrough (fun z : ℂ => (A + D ((1 - z • N)⁻¹)) i j) (P i j) n := by
    let v : Matrix (Fin q) (Fin q) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let read := v.toContinuousLinearMap.comp D
    have hCorrection := agreesThrough_reciprocal N read n
    change AgreesThrough (fun z : ℂ => D ((1 - z • N)⁻¹) i j)
      (∑ k : Fin (n+1), Polynomial.monomial k.val (L k i j)) n at hCorrection
    simpa only [P, Matrix.add_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply] using
      agreesThrough_add (agreesThrough_const (A i j) n) hCorrection
  rw [(agreesThrough_det _ P hentry).2 n le_rfl,
    physicalT3_residualPolyDet_coeff_eq_correctionOrders A n L]

/-- The original four ordered receiving tests give the corresponding
actual derivative of the two colour reciprocals. Their outgoing orders
are distributed among the four slots with the exterior sign still in
the receiving determinant. -/
theorem physicalT3_receivingReciprocal_det_iteratedDeriv
    {m : ℕ} (C J : Matrix (Fin m) (Fin m) ℂ) (black : Fin 4 → Bool)
    (start : Fin 4 → Fin m) (test : Fin 4 → Fin m → ℂ) (n : ℕ) :
    let N i := physicalT3NeumannInsertion C J (black i)
    let T (z : ℂ) := Matrix.of (fun i j =>
      (((1 - z • N i)⁻¹).mulVec (test j)) (start i))
    iteratedDeriv n (fun z => (T z).det) 0 = (n.factorial : ℂ) *
      (∑ r : Fin 4 → Fin (n+1), if (∑ i, (r i).val) = n then
        ∑ path : (i : Fin 4) → PhysicalT3NeumannChain (Fin m) (r i).val,
          (Matrix.of (fun i j => physicalT3NeumannChainWeight C J (black i)
            (test j) (r i).val (start i) (path i))).det
        else 0) := by
  intro N T
  let L (k : Fin (n+1)) (i j : Fin 4) := ((N i ^ k.val).mulVec (test j)) (start i)
  let P := Matrix.of (fun i j => ∑ k : Fin (n+1), Polynomial.monomial k.val (L k i j))
  have hentry (i j : Fin 4) : AgreesThrough (fun z => T z i j) (P i j) n := by
    let R : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => (M.mulVec (test j)) (start i)
        map_add' := by intro X Y; simp [Matrix.add_mulVec]
        map_smul' := by intro a X; simp [Matrix.smul_mulVec] }
    let read := R.toContinuousLinearMap
    exact agreesThrough_reciprocal (N i) read n
  rw [(agreesThrough_det _ P hentry).2 n le_rfl]
  exact congrArg ((n.factorial : ℂ) * ·)
    (physicalT3_neumannQuartic_coeff_eq_chainDet C J black start test n)

end TiltedIsing.Impl.RG.Packet3

