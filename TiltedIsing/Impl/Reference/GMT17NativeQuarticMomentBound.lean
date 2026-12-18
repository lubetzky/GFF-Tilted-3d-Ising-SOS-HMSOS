-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKineticMomentBound
import all TiltedIsing.Impl.Reference.GMT17NativeKineticMomentBound
import TiltedIsing.Impl.Reference.GMT17NativeKernelCoordinates
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Pinned majorant for the native quartic readout

The signed determinant for the four retained legs pins a generator at
zero in one of the four flavors. Each of the other three positions
has at most four centered lifts. This yields a period-independent
bound on the ordered quartic readout after returning the charged fields.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
open scoped ENNReal

private theorem generatorFiber_card (n : ℕ) (g : Fin (2 * (2 * pairCount n))) (a : Fin 4) :
    ((relativePositions n).filter (fun x => g = chargedExternalLeg n (x, a))).card ≤ 4 := by
  classical
  let S := (relativePositions n).filter (fun x => g = chargedExternalLeg n (x, a))
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx⟩ := hs
    have hsub : S ⊆ (relativePositions n).filter (fun y => reduceSite n y = reduceSite n x) := by
      intro y hy
      have he := (Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2
      have hg := congrArg SiteCluster.genSite he
      rw [genSite_chargedExternalLeg, genSite_chargedExternalLeg] at hg
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
        congrArg Prod.fst ((nativeFastSiteEquiv n).injective hg)⟩
    exact (Finset.card_le_card hsub).trans (relativePositions_fiber_card_le n _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, S]

private theorem quarticPermutationTerm_eq_liftedKernel (n : ℕ) (V : Alg (pairCount n))
    (x y z : Position) (σ : Equiv.Perm (Fin 4)) :
    quarticPermutationTerm n V x y z σ =
      (σ.sign : ℂ) * liftedKernel n (localizedQuarticWord x y z σ) V := by
  dsimp only [quarticPermutationTerm]
  rw [phaseStrippedKernel_eq_liftedKernel_div, mul_assoc, div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _

private noncomputable def matchesLeg (n : ℕ) (g : Fin (2 * (2 * pairCount n))) (a : Leg) : ℝ :=
  if g = chargedExternalLeg n a then 1 else 0

private theorem matchesLeg_nonneg (n : ℕ) (g : Fin (2 * (2 * pairCount n))) (a : Leg) :
    0 ≤ matchesLeg n g a := by unfold matchesLeg; split_ifs <;> positivity

private theorem sum_matchesLeg_le (n : ℕ) (g : Fin (2 * (2 * pairCount n))) (a : Fin 4) :
    ∑ x ∈ relativePositions n, matchesLeg n g (x, a) ≤ 4 := by
  classical
  simp only [matchesLeg, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast generatorFiber_card n g a

private theorem norm_projectedLeg (n : ℕ) (g : Fin (2 * (2 * pairCount n))) (a : Leg) :
    ‖liftedLegEval n a (nativeChargedExternalReturn (pairCount n) (Pi.single g 1))‖ =
      matchesLeg n g a := by
  classical
  rw [projected_liftedLegEval, matchesLeg]
  split_ifs <;> simp [norm_seamSign]

private theorem quartic_word_majorant (n : ℕ) (e : Fin 4 → Fin (2 * (2 * pairCount n)))
    (x y z : Position) (σ : Equiv.Perm (Fin 4)) :
    ‖quarticPermutationTerm n
        (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
          (ExteriorAlgebra.ιMulti ℂ 4 (fun i => Pi.single (e i) 1))) x y z σ‖ ≤
      ∑ τ : Equiv.Perm (Fin 4),
        matchesLeg n (e (τ 0)) (0, σ 0) * matchesLeg n (e (τ 1)) (x, σ 1) *
          matchesLeg n (e (τ 2)) (y, σ 2) * matchesLeg n (e (τ 3)) (z, σ 3) := by
  classical
  rw [quarticPermutationTerm_eq_liftedKernel, norm_mul, firstTree_unitSign_norm, one_mul,
    ExteriorAlgebra.map_apply_ιMulti, liftedKernel_ιMulti_same, norm_mul]
  have hfac : ‖(((4 : ℕ).factorial : ℂ)⁻¹)‖ ≤ 1 := by norm_num [norm_inv, Nat.factorial]
  refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ?_
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  have hsign : ‖(τ.sign : ℤ)‖ = 1 := by
    simpa only [Complex.norm_intCast, Int.norm_eq_abs] using firstTree_unitSign_norm τ.sign
  simp only [Units.smul_def, norm_smul, hsign, one_mul,
    norm_mul, Matrix.of_apply, norm_projectedLeg, Function.comp_apply, localizedQuarticWord, Fin.prod_univ_four,
    show (![0, x, y, z] : Fin 4 → Position) 0 = 0 by rfl,
    show (![0, x, y, z] : Fin 4 → Position) 1 = x by rfl,
    show (![0, x, y, z] : Fin 4 → Position) 2 = y by rfl,
    show (![0, x, y, z] : Fin 4 → Position) 3 = z by rfl]
  exact le_rfl

private theorem quartic_basis_majorant (n : ℕ) (S : Finset (Fin (2 * (2 * pairCount n)))) :
    ‖ell n (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
      (monomialBasis (2 * pairCount n) S))‖ ≤
      36864 * ∑ a : Fin 4, if chargedExternalLeg n (0, a) ∈ S then (1 : ℝ) else 0 := by
  classical
  let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
  let m (a : Fin 4) : ℝ := if chargedExternalLeg n (0, a) ∈ S then 1 else 0
  have hm (a : Fin 4) : 0 ≤ m a := by unfold m; split_ifs <;> positivity
  have hm' : 0 ≤ ∑ a, m a := Finset.sum_nonneg fun a _ => hm a
  change ‖ell n (P (monomialBasis (2 * pairCount n) S))‖ ≤ 36864 * ∑ a, m a
  by_cases hS : S.card = 4
  · let e (i : Fin 4) := (S.orderEmbOfFin hS i)
    have he (i : Fin 4) : e i ∈ S := S.orderEmbOfFin_mem hS i
    have hword : monomialBasis (2 * pairCount n) S =
        ExteriorAlgebra.ιMulti ℂ 4 (fun i => Pi.single (e i) 1) := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ hS, ExteriorAlgebra.ιMulti_family]
      congr 1
      funext i
      simp only [Function.comp_apply, Pi.basisFun_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
        Set.powersetCard.ofCard, e]
    rw [hword]
    let Q := P (ExteriorAlgebra.ιMulti ℂ 4 (fun i => Pi.single (e i) 1))
    let f (σ τ : Equiv.Perm (Fin 4)) (x y z : Position) :=
      matchesLeg n (e (τ 0)) (0, σ 0) * matchesLeg n (e (τ 1)) (x, σ 1) *
        matchesLeg n (e (τ 2)) (y, σ 2) * matchesLeg n (e (τ 3)) (z, σ 3)
    have hroot (σ τ : Equiv.Perm (Fin 4)) :
        matchesLeg n (e (τ 0)) (0, σ 0) ≤ m (σ 0) := by
      unfold matchesLeg m
      split_ifs with h h'
      · rfl
      · exact (h' (h ▸ he _)).elim
      · norm_num
      · rfl
    have hplacement (σ τ : Equiv.Perm (Fin 4)) :
        (∑ x ∈ relativePositions n, ∑ y ∈ relativePositions n, ∑ z ∈ relativePositions n,
          f σ τ x y z) ≤ (∑ a, m a) * 64 := by
      let A := ∑ x ∈ relativePositions n, matchesLeg n (e (τ 1)) (x, σ 1)
      let B := ∑ y ∈ relativePositions n, matchesLeg n (e (τ 2)) (y, σ 2)
      let C := ∑ z ∈ relativePositions n, matchesLeg n (e (τ 3)) (z, σ 3)
      have hA : A ≤ 4 := sum_matchesLeg_le n _ _
      have hB : B ≤ 4 := sum_matchesLeg_le n _ _
      have hC : C ≤ 4 := sum_matchesLeg_le n _ _
      have ha₀ : 0 ≤ A := Finset.sum_nonneg fun _ _ => matchesLeg_nonneg ..
      have hb₀ : 0 ≤ B := Finset.sum_nonneg fun _ _ => matchesLeg_nonneg ..
      have hc₀ : 0 ≤ C := Finset.sum_nonneg fun _ _ => matchesLeg_nonneg ..
      calc
        _ = matchesLeg n (e (τ 0)) (0, σ 0) * A * B * C := by
          simp only [f, A, B, C, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ (∑ a, m a) * 4 * 4 * 4 := by
          have h := (hroot σ τ).trans (Finset.single_le_sum (fun a _ => hm a) (Finset.mem_univ _))
          gcongr
        _ = _ := by ring
    calc
      ‖ell n Q‖ ≤ ∑ x ∈ relativePositions n, ∑ y ∈ relativePositions n, ∑ z ∈ relativePositions n,
          ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4), f σ τ x y z := by
        unfold ell
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        simp only [norm_mul]
        have hweight : ‖liftWeight n x‖ * ‖liftWeight n y‖ * ‖liftWeight n z‖ ≤ 1 := by
          calc
            _ ≤ ‖liftWeight n y‖ * ‖liftWeight n z‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left (norm_nonneg _) (norm_liftWeight_le n x)) (norm_nonneg _)
            _ ≤ ‖liftWeight n z‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_liftWeight_le n y)
            _ ≤ 1 := norm_liftWeight_le n z
        refine (mul_le_of_le_one_left (norm_nonneg _) hweight).trans ((norm_sum_le _ _).trans ?_)
        exact Finset.sum_le_sum fun σ _ => quartic_word_majorant n e x y z σ
      _ = ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          ∑ x ∈ relativePositions n, ∑ y ∈ relativePositions n, ∑ z ∈ relativePositions n, f σ τ x y z := by
        simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
          (s := relativePositions n)]
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), ∑ _τ : Equiv.Perm (Fin 4), (∑ a, m a) * 64 :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hplacement σ τ
      _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]; ring
  · have hzero (x y z : Position) (σ : Equiv.Perm (Fin 4)) :
        quarticPermutationTerm n (P (monomialBasis (2 * pairCount n) S)) x y z σ = 0 := by
      rw [quarticPermutationTerm_eq_liftedKernel, monomialBasis,
        ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family]
      dsimp only [P]
      rw [ExteriorAlgebra.map_apply_ιMulti, liftedKernel_ιMulti_ne _ _ _ hS, mul_zero]
    simp only [ell, hzero, Finset.sum_const_zero, mul_zero, norm_zero]
    positivity

/-- The actual quartic readout of the projected charged output
is bounded by the four pinned coefficient sums. -/
theorem ell_charged_le_pinned (n : ℕ) (V : Algebra (2 * pairCount n)) :
    ‖ell n (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n)) V)‖ ≤
      36864 * ∑ a : Fin 4, ∑ S : Finset (Fin (2 * (2 * pairCount n))),
        if chargedExternalLeg n (0, a) ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S V‖ else 0 := by
  classical
  rw [← ellLinear_apply]
  let b := monomialBasis (2 * pairCount n)
  let P := (ellLinear n).comp (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))).toLinearMap
  change ‖P V‖ ≤ _
  have he : P V = ∑ S, b.coord S V • P (b S) := by
    conv_lhs => rw [← b.sum_repr V, map_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [map_smul, Module.Basis.coord_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ S, ‖b.coord S V‖ * (36864 *
        ∑ a : Fin 4, if chargedExternalLeg n (0, a) ∈ S then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun S _ => ?_
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [P, b, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ellLinear_apply]
        using quartic_basis_majorant n S
    _ = _ := by
      have ht (S : Finset (Fin (2 * (2 * pairCount n)))) :
          ‖b.coord S V‖ * (36864 * ∑ a : Fin 4,
            if chargedExternalLeg n (0, a) ∈ S then (1 : ℝ) else 0) =
          36864 * ∑ a : Fin 4,
            if chargedExternalLeg n (0, a) ∈ S then ‖b.coord S V‖ else 0 := by
        rw [mul_left_comm, Finset.mul_sum]
        simp only [mul_ite, mul_one, mul_zero]
      simp_rw [ht]
      rw [← Finset.mul_sum, Finset.sum_comm]

end TiltedIsing.Impl.Reference.GMT17Native
