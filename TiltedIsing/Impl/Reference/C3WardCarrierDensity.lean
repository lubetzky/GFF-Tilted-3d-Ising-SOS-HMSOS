-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCarrierFields
import TiltedIsing.Impl.RG.SharpTwoEdgeWardRelabel
import Mathlib.Tactic

/-! # Signed Fourier density on the active C.3 carrier

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. A native plus-minus product has the
reverse order of the canonical pair. Its transport retains the actual
finite momentum difference and both upper-cutoff masks.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardCarrier_density_eq_modeSum (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (k : ℤ × ℤ) :
    let E := referenceLatticeCarrierFieldModeEquiv D
    referenceLatticeCarrierDensityFourier D ω k =
      D.densityNorm • ∑ a : ReferenceLatticeCarrierMode D, ∑ d : ReferenceLatticeCarrierMode D,
        if d.val-a.val = k then pair (E (ω,d)) (E (ω,a)) else 0 := by
  classical
  intro E
  unfold referenceLatticeCarrierDensityFourier bilinearForm
  rw [← E.sum_comp]
  simp_rw [← E.sum_comp]
  simp only [referenceLatticeCarrierDensityMatrix, referenceLatticeCarrierDecode, E,
    Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ω]
  · let R := ReferenceLatticeCarrierMode D
    calc
      _ = ∑ d : R, ∑ a : R, if d.val-a.val = k then D.densityNorm •
          pair (E (ω,d)) (E (ω,a)) else 0 := by
        refine Finset.sum_congr rfl fun (d : R) _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ω]
        · simp only [true_and, ite_smul, zero_smul]
          rfl
        · intro ω' _ h
          simp [h]
        · simp
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.smul_sum, smul_ite, smul_zero]
        rfl
  · intro ω' _ h
    simp [h]
  · simp

private theorem ward_masked_sum_pair {R : Type*} [DecidableEq R]
    {A : Type*} [AddCommMonoid A] (S : Finset R) (active : R → Prop) [DecidablePred active]
    (B : R → R → Prop) [∀ i j, Decidable (B i j)] (f : R → R → A) :
    (∑ i ∈ S, ∑ j ∈ S, if B i j ∧ active i ∧ active j then f i j else 0) =
      ∑ i ∈ S.filter active, ∑ j ∈ S.filter active, if B i j then f i j else 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : active i
  · rw [ite_eq_left hi, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases hj : active j <;> simp [hi, hj]
  · simp [hi]

/-- A native Fourier source mode becomes the canonical mode with the
same transfer and chirality. The minus sign comes from the pair order,
and the determinant factor comes from the two field rescalings. -/
theorem packet7C3WardCarrierFieldMap_densityMode
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (ω : ℤˣ) (k : ℤ × ℤ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let b := gmt20NativeUVRadius N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim b L))
    F (packet7C3WardDensityMode G L N ω k) =
      (-(P.sqrtDisc : ℂ)⁻¹) • referenceLatticeCarrierDensityFourier D (decide (ω = 1)) k := by
  classical
  intro P D b F
  let χ := packet7C3UVProfile.cutoff P L N
  let ξ (p : Bool) (a : ℤ × ℤ) := phiMode b L p a ω
  let c : ℂ := (Real.sqrt P.sqrtDisc : ℂ)⁻¹
  let E := referenceLatticeCarrierFieldModeEquiv D
  have hAct (a : ℤ × ℤ) : a ∈ D.modes ↔ a ∈ irModes b L ∧ χ a ≠ 0 :=
    packet7C3WardActiveMode_mem_irModes G hχ L hL N a
  let A := D.modes_finite.toFinset
  have hA (a : ℤ × ℤ) : a ∈ A ↔ a ∈ D.modes := Set.Finite.mem_toFinset _
  have hfilter : (irModes b L).filter (fun a => χ a ≠ 0) = A := by
    ext a
    rw [Finset.mem_filter, hA, hAct]
  have hsum {B : Type} [AddCommMonoid B] (f : (ℤ × ℤ) → B) :
      ∑ x ∈ A, f x = ∑ x : ReferenceLatticeCarrierMode D, f x.val := by
    rw [← Finset.sum_coe_sort]
    let e : {x // x ∈ A} ≃ ReferenceLatticeCarrierMode D := Equiv.subtypeEquivRight hA
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hmode (p : Bool) (a : ReferenceLatticeCarrierMode D) :
      F (ξ p a.val) = c • (if p then psiW (E (decide (ω = 1),a)) else
        psiB (E (decide (ω = 1),a))) :=
    packet7C3WardCarrierFieldMap_phiMode G hχ L hL hB N p a ω
  have hc : c*c = (P.sqrtDisc : ℂ)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt P.sqrtDisc_pos.le]
  have hD : D.densityNorm = ((L : ℂ)^4)⁻¹ := by
    change (((referenceLatticeVolume (L • (1 : Matrix (Fin 2) (Fin 2) ℝ))) : ℂ) ^ 2)⁻¹ = _
    rw [referenceLatticeVolume_smul_one_eq, Complex.ofReal_pow, ← pow_mul]
  let f (a d : ℤ × ℤ) := ξ true a * ξ false d
  change F ((((L : ℂ)^4)⁻¹) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L,
      if d-a = k ∧ χ a ≠ 0 ∧ χ d ≠ 0 then f a d else 0) = _
  rw [ward_masked_sum_pair, hfilter, wardCarrier_density_eq_modeSum, hD]
  simp only [map_smul, map_sum, smul_smul, Finset.smul_sum]
  let U (a d : ℤ × ℤ) := ((L : ℂ)^4)⁻¹ • F (if d-a = k then f a d else 0)
  let R := ReferenceLatticeCarrierMode D
  calc
    _ = ∑ a : R, ∑ d : R, U a.val d.val :=
      (hsum (fun a => ∑ d ∈ A, U a d)).trans
        (Finset.sum_congr rfl fun a _ => hsum (U a.val))
    _ = _ := by
      refine Finset.sum_congr rfl fun (a : R) _ => Finset.sum_congr rfl fun (d : R) _ => ?_
      by_cases h : d.val-a.val = k
      · simp only [U, h, ite_true, f, map_mul, hmode, Bool.false_eq_true, ite_false,
          smul_mul_smul_comm, hc, psiW_mul_psiB, smul_neg, smul_smul, ← neg_smul,
          neg_mul, mul_comm (((L : ℂ)^4)⁻¹)]
        rfl
      · simp [U, h]

end TiltedIsing.Impl.Reference
