-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Exact free cancellation in the native one-source receiving columns -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

private theorem inPhi {m : ℕ} (a : Fin m) (p : Bool) : InPhiBlock (phiIdx a p) := by
  have ha := a.isLt
  change 2 * a.val + (if p then 1 else 0) < 2 * m
  split_ifs <;> omega

private theorem notInPhi {m : ℕ} (a : Fin m) (p : Bool) : ¬ InPhiBlock (xiIdx a p) := by
  change ¬ 2 * m + 2 * a.val + (if p then 1 else 0) < 2 * m
  split_ifs <;> omega

private theorem phi_lt_xi {m : ℕ} (a b : Fin m) (p q : Bool) : phiIdx a p < xiIdx b q := by
  change (phiIdx a p).val < (xiIdx b q).val
  exact lt_of_lt_of_le (inPhi a p) (Nat.le_of_not_gt (notInPhi b q))

private theorem fieldAddition {m : ℕ} (a : Fin m) (p : Bool) :
    substitute (phi p a) = phi p a + xi p a := by
  unfold substitute phi xi gen
  rw [ExteriorAlgebra.map_apply_ι, shiftGen, ← Pi.basisFun_apply,
    Module.Basis.constr_basis]
  have h : (phiIdx a p).val < 2 * m := inPhi a p
  have hi : (⟨(phiIdx a p).val + 2 * m, by omega⟩ : Fin (4 * m)) = xiIdx a p := by
    apply Fin.ext
    simp [phiIdx, xiIdx]
    omega
  rw [dite_eq_left h, hi, map_add, Pi.basisFun_apply]

private theorem wick_external_internal {m : ℕ} (cov : Fin m → ℂ)
    (a b : Fin m) (p q : Bool) :
    partialWick cov (phi p a * xi q b) = 0 := by
  rw [phi, xi, ← basis_pair (phi_lt_xi a b p q), partialWick, Module.Basis.constr_basis]
  have h : ¬ XiPairClosed ({phiIdx a p, xiIdx b q} : Finset (Fin (4 * m))) := by
    intro h
    have hne (r : Bool) : xiIdx b r ≠ phiIdx a p := (phi_lt_xi a b p r).ne'
    cases q <;> simpa [hne, xiIdx_inj] using h b
  exact ite_eq_right h

private theorem wick_external_pair {m : ℕ} (cov : Fin m → ℂ) (a : Fin m) :
    partialWick cov (phi false a * phi true a) = phi false a * phi true a := by
  rw [phi_pair_eq_basis, partialWick, Module.Basis.constr_basis]
  have hne (b : Fin m) (p q : Bool) : xiIdx b p ≠ phiIdx a q :=
    (phi_lt_xi a b q p).ne'
  have hc : XiPairClosed ({phiIdx a false, phiIdx a true} : Finset (Fin (4 * m))) := by
    intro b
    simp [hne]
  have hs : xiPairs ({phiIdx a false, phiIdx a true} : Finset (Fin (4 * m))) = ∅ := by
    ext b
    simp [xiPairs, hne]
  rw [ite_eq_left hc, hs, prod_empty, one_smul, filter_eq_self.mpr]
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · exact inPhi a false
  · rw [mem_singleton.mp hi]
    exact inPhi a true

private theorem wick_density_pair {m : ℕ} (cov : Fin m → ℂ) (a : Fin m) :
    partialWick cov (substitute (phi true a * phi false a)) =
      phi true a * phi false a - algebraMap ℂ (Alg m) (cov a) := by
  have hswap : phi true a * phi false a = -(phi false a * phi true a) :=
    gen_anticomm _ _
  have hint : xi true a * xi false a = -(xi false a * xi true a) :=
    gen_anticomm _ _
  have hcross : xi true a * phi false a = -(phi false a * xi true a) :=
    gen_anticomm _ _
  rw [map_mul, fieldAddition, fieldAddition, mul_add, add_mul, add_mul,
    map_add, map_add, map_add, hcross, map_neg, wick_external_internal, neg_zero,
    wick_external_internal, hint, map_neg, partialWick_xi_pair, ite_eq_left rfl]
  have hext : partialWick cov (phi true a * phi false a) = phi true a * phi false a := by
    conv_lhs => rw [hswap, map_neg, wick_external_pair]
    exact hswap.symm
  simp only [hext, add_zero, zero_add, ← Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]

private theorem logInsertion_one {m : ℕ} (A : Alg m) :
    gmt20NativeLogInsertion 1 A = A - algebraMap ℂ (Alg m) (scalarPart A) := by
  have hsum : (∑ k ∈ range (4 * m + 1), (0 : Alg m) ^ k) = 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro k _ hk
      exact zero_pow hk
    · simp
  simp [gmt20NativeLogInsertion, scalarPart_one, hsum]

/-- With ordinary weight one, the vacuum-normalized insertion leaves the
diagonal bilinear unchanged for any shell covariance. -/
theorem logInsertion_one_wick_diagonal {m : ℕ} (cov : Fin m → ℂ) (a : Fin m) :
    gmt20NativeLogInsertion 1 (partialWick cov (substitute (phi true a * phi false a))) =
      phi true a * phi false a := by
  rw [logInsertion_one, wick_density_pair, map_sub, scalarPart_mul,
    scalarPart_phi, zero_mul, scalarPart_algebraMap, zero_sub, map_neg, sub_neg_eq_add,
    sub_add_cancel]

private theorem rescale_density_pair {m : ℕ} (z : ℂ) (a : Fin m) :
    rescaleEven z (phi true a * phi false a) = z • (phi true a * phi false a) := by
  have hswap : phi true a * phi false a = -(phi false a * phi true a) := gen_anticomm _ _
  have hc : ({phiIdx a false, phiIdx a true} : Finset (Fin (4 * m))).card = 2 :=
    card_pair (phiIdx_false_lt_true a).ne
  simp only [hswap, phi_pair_eq_basis, map_neg, smul_neg, rescaleEven,
    Module.Basis.constr_basis, hc, Nat.reduceDiv, pow_one]

private theorem rescale_unit_density (c L : ℝ) (w : ℤˣ) (z : ℂ) :
    rescaleEven z (localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0))) =
      z • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) := by
  unfold localQuadratic
  simp only [map_smul, map_sum, smul_sum]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro v _
  rw [phiMode, phiMode, dite_eq_left hn, dite_eq_left hn, rescale_density_pair]
  simp only [smul_smul]
  congr 1
  ac_rfl

private theorem logInsertion_one_wick_localQuadratic (c L : ℝ) (nu : ℤˣ → ℂ)
    (G : ℤˣ → ℂ × ℂ) (cov : Fin (irDim c L) → ℂ) :
    gmt20NativeLogInsertion 1 (partialWick cov (substitute (localQuadratic c L nu G))) =
      localQuadratic c L nu G := by
  let F : Alg (irDim c L) →ₗ[ℂ] Alg (irDim c L) :=
    (logInsertionLinear 1).comp ((partialWick cov).comp substitute.toLinearMap)
  have hF (a : Fin (irDim c L)) : F (phi true a * phi false a) =
      phi true a * phi false a := by
    simpa only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]
      using logInsertion_one_wick_diagonal cov a
  rw [← logInsertionLinear_apply]
  change F (localQuadratic c L nu G) = _
  simp only [localQuadratic, map_sum, map_smul]
  apply congrArg (fun A : Alg (irDim c L) => ((L : ℂ) ^ 2)⁻¹ • A)
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro w _
  rw [phiMode, phiMode, dite_eq_left hn, dite_eq_left hn, hF]

/-- In the unit part of the pre-integration ordinary weight, the normalized
source unit propagates by exactly the direct field carry. This works for
arbitrary actual native divisors, before any bound on the ordinary weight. -/
theorem freeWick_nativeSourceUnit (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) (hdiv : nativeDivisor D g j ≠ 0)
    (hnext : nativeDivisor D g (j + 1) ≠ 0) (cov : Fin (irDim (packet7InitialRadius D) L) → ℂ) :
    gmt20NativeLogInsertion 1 (partialWick cov (substitute
      (rescaleEven (nativeDivisor D g j)⁻¹ (nativeSourceUnit D g w L j)))) =
      nativeCarry D j g • nativeSourceUnit D g w L (j + 1) := by
  rw [nativeSourceUnit, map_smul, rescale_unit_density, smul_smul, mul_inv_cancel₀ hdiv,
    one_smul, logInsertion_one_wick_localQuadratic]
  rw [nativeCarry, nativeSourceUnit, smul_smul, inv_mul_cancel₀ hnext, one_smul]

private theorem restrict_phiMode (b c L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) (p : Bool)
    (hn : n ∈ irModes b L) :
    gmt20NativeRestrictModes b c L (phiMode b L p n w) = phiMode c L p n w := by
  let a := irEquiv b L (⟨n, hn⟩, w)
  rw [phiMode, dite_eq_left hn]
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ (Pi.single (phiIdx a p) 1)) = _
  rw [ExteriorAlgebra.map_apply_ι]
  have hvar : (phiIdx a p).val < 2 * irDim b L := inPhi a p
  have hidx : (⟨(phiIdx a p).val / 2, by omega⟩ : Fin (irDim b L)) = a := by
    apply Fin.ext
    cases p <;> simp [phiIdx, Nat.mul_add_div]
  have hp : ((phiIdx a p).val % 2 == 1) = p := by
    cases p <;> simp [phiIdx]
  simp only [← Pi.basisFun_apply (R := ℂ),
    Module.Basis.constr_basis, dite_eq_left hvar, hidx, hp, a, Equiv.symm_apply_apply]
  by_cases hn' : n ∈ irModes c L
  · rw [dite_eq_left hn']
    simp only [phiMode, dite_eq_left hn', phi, gen, Pi.basisFun_apply]
  · rw [dite_eq_right hn', phiMode, dite_eq_right hn', map_zero]

/-- Wick integration followed by the restriction of the external momenta
and removal of the vacuum term at unit ordinary weight. -/
@[expose] noncomputable def restrictedFreeInsertion (b c L : ℝ) (cov : Fin (irDim b L) → ℂ) :
    Alg (irDim b L) →ₗ[ℂ] Alg (irDim c L) :=
  (logInsertionLinear (m := irDim c L) 1).comp ((gmt20NativeRestrictModes b c L).toLinearMap.comp
    ((partialWick cov).comp substitute.toLinearMap))

private theorem restrictedFreeInsertion_phiMode (b c L : ℝ) (cov : Fin (irDim b L) → ℂ)
    (n : ℤ × ℤ) (w : ℤˣ) (hn : n ∈ irModes b L) :
    restrictedFreeInsertion b c L cov (phiMode b L true n w * phiMode b L false n w) =
      phiMode c L true n w * phiMode c L false n w := by
  let a := irEquiv b L (⟨n, hn⟩, w)
  have ha : phiMode b L true n w * phiMode b L false n w = phi true a * phi false a := by
    simp [a, phiMode, hn]
  have he : gmt20NativeRestrictModes b c L (phi true a * phi false a) =
      phiMode c L true n w * phiMode c L false n w := by
    rw [← ha, map_mul, restrict_phiMode b c L n w true hn, restrict_phiMode b c L n w false hn]
  have hs : scalarPart (phiMode c L true n w * phiMode c L false n w) = 0 := by
    by_cases hm : n ∈ irModes c L <;> simp [phiMode, hm, scalarPart_mul, scalarPart_phi]
  simp only [restrictedFreeInsertion, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    logInsertionLinear_apply, ha, wick_density_pair, map_sub, AlgHom.commutes, he]
  simp only [logInsertion_one, hs, scalarPart_algebraMap, map_zero, sub_self, sub_zero]

/-- Above the retained radius, the free native UV insertion is the exact
retained local density. Its coefficient in the incoming fields is (1/Z). -/
theorem nativeUVFreeInsertion_eq_local (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {N : ℤ} (hN : c ≤ (2 : ℝ) ^ N) (w : ℤˣ) :
    restrictedFreeInsertion (gmt20NativeUVRadius N) c L (gmt20NativeUVCovariance P χ c L N)
      (gmt20NativeUVInsertion P χ L N w w) =
      (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) := by
  classical
  let b := gmt20NativeUVRadius N
  let cov := gmt20NativeUVCovariance P χ c L N
  let F := restrictedFreeInsertion b c L cov
  have hsub : irModes c L ⊆ irModes b L := by
    intro n hn
    have hn' := (mem_filter.mp hn).2
    have hb : c ≤ b := by
      dsimp [b, gmt20NativeUVRadius]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith [lt_of_lt_of_le hc hN]
    by_contra hm
    exact (not_lt_of_ge (hb.trans (le_planeNorm_of_not_mem_irModes (hc.trans_le hb) hL hm))) hn'
  have hχ (n : ℤ × ℤ) (hn : n ∈ irModes c L) : χ.cutoff P L N n = 1 := by
    unfold GMT20NativeUVProfile.cutoff
    rw [modeMomentum, chartInv_chart]
    apply χ.eq_one
    rw [zpow_neg, inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ N), mul_one]
    exact (mem_filter.mp hn).2.le.trans hN
  change F (gmt20NativeUVInsertion P χ L N w w) = _
  simp only [gmt20NativeUVInsertion, map_smul, map_sum]
  change ((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹ •
    (∑ n ∈ irModes b L, F (if χ.cutoff P L N n = 0 then 0
      else phiMode b L true n w * phiMode b L false n w)) = _
  have hsum : (∑ n ∈ irModes b L, F (if χ.cutoff P L N n = 0 then 0
      else phiMode b L true n w * phiMode b L false n w)) =
      ∑ n ∈ irModes c L, phiMode c L true n w * phiMode c L false n w := by
    rw [← sum_subset hsub (f := fun n => F (if χ.cutoff P L N n = 0 then 0
      else phiMode b L true n w * phiMode b L false n w))]
    · apply sum_congr rfl
      intro n hn
      simp only [hχ n hn, one_ne_zero, ite_false, F, restrictedFreeInsertion_phiMode _ _ _ _ _ _ (hsub hn)]
    · intro n hn hm
      by_cases hcut : χ.cutoff P L N n = 0
      · rw [ite_eq_left hcut, map_zero]
      · rw [ite_eq_right hcut, show F _ = _ from restrictedFreeInsertion_phiMode b c L cov n w hn,
          phiMode, dite_eq_right hm, zero_mul]
  rw [hsum, localQuadratic, mul_inv_rev, ← smul_smul, smul_comm ((L : ℂ) ^ 2)⁻¹]
  apply congrArg (fun A : Alg (irDim c L) => (P.Z : ℂ)⁻¹ • ((L : ℂ) ^ 2)⁻¹ • A)
  apply sum_congr rfl
  intro n _
  simp only [mul_zero, add_zero, ite_smul, one_smul, zero_smul,
    sum_ite_eq', mem_univ, ite_true]

end TiltedIsing.Impl.Reference.Packet7R1
