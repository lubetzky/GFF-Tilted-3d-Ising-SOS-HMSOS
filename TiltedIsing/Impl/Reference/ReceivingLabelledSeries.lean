-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingExternalSeries
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.RG.ReferenceUVFormalSourceRestriction
import TiltedIsing.Impl.RG.ReferenceUVTraceProductLabelSplit
import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedLabelReindex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! # Labelled one-source cumulants of the native receiving Gaussian -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem gaussianPartition_constantCoeff {V : Type*} [Fintype V] [LinearOrder V]
    {m n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (X : V → GaussianExternalAlgebra m n)
    (hX : ∀ i, parityMap _ (X i) = X i) :
    (referenceUV_gaussianPartitionSeries C X hX).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  apply Subtype.ext
  simp only [coeff_apply, referenceUV_gaussianPartitionSeries, Finsupp.support_zero,
    Finset.sort_empty, List.map_nil, List.prod_nil, Subalgebra.coe_one]
  rw [← externalCovarianceFunctional_doubled]
  simp

/-- A square-free coefficient of the log on any subset of the common
Gaussian insertion family is its labelled cumulant. Restricting labels
keeps the same field algebra, covariance, and external components. -/
theorem formalGaussianLog_coeff_labelIndex {V : Type*} [Fintype V] [LinearOrder V]
    {m n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (X : V → GaussianExternalAlgebra m n)
    (hX : ∀ i, parityMap _ (X i) = X i) (S : Finset V) :
    ((coeff (referenceUV_labelIndex S)
      (referenceUV_formalSourceLog (referenceUV_gaussianPartitionSeries C X hX)) : Algebra.even n) :
        Algebra n) = gaussianCovarianceJointCumulant C (fun i : S => X i) := by
  classical
  let e : S ↪o V := OrderEmbedding.subtype _
  let d := referenceUV_labelIndex (Finset.univ : Finset S)
  have hd : Finsupp.embDomain e.toEmbedding d = referenceUV_labelIndex S := by
    ext i
    by_cases hi : i ∈ S
    · let k : S := ⟨i, hi⟩
      change Finsupp.embDomain e.toEmbedding d (e.toEmbedding k) = _
      rw [Finsupp.embDomain_apply_self]
      simp [d, hi]
    · have ho : i ∉ Set.range e.toEmbedding := by
        rintro ⟨k, rfl⟩
        exact hi k.property
      rw [Finsupp.embDomain_of_notMem_range _ _ _ ho]
      simp [hi]
  rw [← hd, ← coeff_killCompl,
    referenceUV_formalSourceLog_killCompl _ _ (gaussianPartition_constantCoeff C X hX),
    referenceUV_gaussianPartitionSeries_killCompl]
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ (gaussianPartition_constantCoeff C _ _) _ (Fintype.card S)]
  · exact referenceUV_gaussianPartitionSeries_log_coeff _ _ _
  · rw [Finsupp.degree_eq_sum]
    simp [d, referenceUV_labelIndex_apply]

private theorem labelIndex_insert {V : Type*} [DecidableEq V]
    (S : Finset V) (i : V) (hi : i ∉ S) :
    referenceUV_labelIndex S + Finsupp.single i 1 = referenceUV_labelIndex (insert i S) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [h, Finsupp.single_eq_of_ne]

private theorem gaussianPartition_coeff_labelIndex_lastCases {m n r : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (X J : GaussianExternalAlgebra m n)
    (h : ∀ i, parityMap _ (Fin.lastCases J (fun _ : Fin r => X) i) =
      Fin.lastCases J (fun _ : Fin r => X) i)
    (T : Finset (Fin (r+1))) :
    let A := Fin.lastCases J (fun _ : Fin r => X)
    ((coeff (referenceUV_labelIndex T) (referenceUV_gaussianPartitionSeries C A h) :
      Algebra.even n) : Algebra n) =
      externalCovarianceFunctional C (if Fin.last r ∈ T then X ^ (T.card - 1) * J else X ^ T.card) := by
  dsimp only
  rw [referenceUV_gaussianPartitionSeries_squarefree]
  change externalCovarianceFunctional C ((T.sort (· ≤ ·)).map
    (Fin.lastCases J (fun _ : Fin r => X))).prod = _
  apply congrArg (externalCovarianceFunctional C)
  have hprod (S : Finset (Fin (r+1))) (hS : Fin.last r ∉ S) :
      ((S.sort (· ≤ ·)).map (Fin.lastCases J (fun _ : Fin r => X))).prod = X ^ S.card := by
    have hmap : (S.sort (· ≤ ·)).map (Fin.lastCases J (fun _ : Fin r => X)) =
        (S.sort (· ≤ ·)).map (fun _ => X) := by
      apply List.map_congr_left
      intro i hi
      have hne : i ≠ Fin.last r := fun he => hS (he ▸ (Finset.mem_sort _).mp hi)
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact Fin.lastCases_castSucc k
    rw [hmap]
    change ((S.sort (· ≤ ·)).map (Function.const _ X)).prod = _
    rw [List.map_const, Finset.length_sort, List.prod_replicate]
  split_ifs with hT
  · let S := T.erase (Fin.last r)
    have hs' : S.sort (· ≤ ·) ++ [Fin.last r] = T.sort (· ≤ ·) := by
      apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      · exact List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, by simp,
          fun i _ j hj => (List.mem_singleton.mp hj) ▸ Fin.le_last i⟩
      · exact Finset.pairwise_sort _ _
      · apply List.perm_of_nodup_nodup_toFinset_eq
        · rw [← List.concat_eq_append, List.nodup_concat]
          refine ⟨fun h => Finset.notMem_erase (Fin.last r) T ?_, Finset.sort_nodup S (· ≤ ·)⟩
          simpa only [Finset.mem_sort] using h
        · exact Finset.sort_nodup _ _
        · simp [S, Finset.insert_erase hT]
    rw [← hs', List.map_append, List.prod_append, hprod S (Finset.notMem_erase _ _),
      List.map_singleton, List.prod_singleton, Fin.lastCases_last,
      show S.card = T.card - 1 from Finset.card_erase_of_mem hT]
  · exact hprod T hT

private theorem coeff_mul_labelIndex {V A : Type*} [Fintype V] [DecidableEq V]
    [CommRing A] (F G : MvPowerSeries V A) (S : Finset V) :
    coeff (referenceUV_labelIndex S) (F * G) =
      ∑ U ∈ S.powerset, coeff (referenceUV_labelIndex U) F * coeff (referenceUV_labelIndex (S \ U)) G := by
  rw [coeff_mul]
  refine Eq.trans ?_ (referenceUV_labelAntidiagonal_sum_eq_powerset S
    (fun U T => coeff (referenceUV_labelIndex U) F * coeff (referenceUV_labelIndex T) G))
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i.1 + i.2 = referenceUV_labelIndex S := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  have hS : referenceUV_labelIndex S ≤ referenceUV_labelIndex Finset.univ := by
    intro k
    simp only [referenceUV_labelIndex_apply, Finset.mem_univ, ite_true]
    split_ifs <;> decide
  rw [referenceUV_labelIndex_support_of_le i.1 ((hi' ▸ le_add_right le_rfl).trans hS),
    referenceUV_labelIndex_support_of_le i.2 ((hi' ▸ le_add_left le_rfl).trans hS)]

private theorem gaussianExternal_commute_of_parity {m n : ℕ}
    (X J : GaussianExternalAlgebra m n) (hX : parityMap _ X = X) : Commute X J := by
  let i : Fin (2*m) ⊕ Fin (2*n) ≃ Fin (2*(m+n)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 2 m n).symm)
  let e : (GeneratorSpace m × GeneratorSpace n) ≃ₗ[ℂ] GeneratorSpace (m+n) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (2*m)) (Fin (2*n)) ℂ ℂ).symm.trans
      (LinearEquiv.piCongrLeft ℂ (fun _ => ℂ) i)
  let f := ExteriorAlgebra.map e.toLinearMap
  let g := ExteriorAlgebra.map e.symm.toLinearMap
  have hgf (T : GaussianExternalAlgebra m n) : g (f T) = T := by
    change (g.comp f) T = T
    have hid : g.comp f = AlgHom.id ℂ _ := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      simp [f, g]
    rw [hid]
    rfl
  have hpar : parityMap _ (f X) = f X := by
    exact (parityMap_exteriorMap e.toLinearMap X).trans (congrArg f hX)
  have hc := (((grassmannEven_iff_parityMap (f X)).mpr hpar).commute (f J)).map g
  rwa [hgf X, hgf J] at hc

private theorem gaussianMarkedCumulant_moment_convolution {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (X J : GaussianExternalAlgebra m n)
    (hX : parityMap _ X = X) (hJ : parityMap _ J = J) (r : ℕ) :
    let E := externalCovarianceFunctional C
    let K (k : ℕ) := gaussianCovarianceJointCumulant C (Fin.lastCases J (fun _ : Fin k => X))
    E (X ^ r * J) = ∑ k ∈ Finset.range (r+1), (r.choose k : ℂ) • (E (X ^ k) * K (r-k)) := by
  classical
  intro E K
  let p := Fin.last r
  let S := (Finset.univ : Finset (Fin (r+1))).erase p
  let A : Fin (r+1) → GaussianExternalAlgebra m n := fun i => Fin.lastCases J (fun _ : Fin r => X) i
  have hA (i : Fin (r+1)) : parityMap _ (A i) = A i := by
    refine Fin.lastCases (motive := fun i => parityMap _ (A i) = A i) ?_ ?_ i
    · simpa only [A, Fin.lastCases_last] using hJ
    · intro i
      simpa only [A, Fin.lastCases_castSucc] using hX
  let Z := referenceUV_gaussianPartitionSeries C A hA
  let W := referenceUV_formalSourceLog Z
  have hZ : Z.constantCoeff = 1 := gaussianPartition_constantCoeff C A hA
  have hunit : IsUnit Z := isUnit_iff_constantCoeff.mpr (by rw [hZ]; exact isUnit_one)
  let Zunit := hunit.unit
  have hZu : (Zunit : MvPowerSeries (Fin (r+1)) (Algebra.even n)) = Z := IsUnit.unit_spec _
  have hderiv : Z * pderiv p W = pderiv p Z := by
    have h := referenceUV_pderiv_formalSourceLog Zunit (hZu.symm ▸ hZ) p
    change pderiv p (referenceUV_formalSourceLog _) = _ at h
    rw [referenceUV_logDerivative, hZu] at h
    change Z * pderiv p (referenceUV_formalSourceLog Z) = _
    rw [h, ← hZu, ← mul_assoc, Units.mul_inv, one_mul]
  have hp (T : Finset (Fin (r+1))) (ht : T ⊆ S) : p ∉ T := fun h => Finset.notMem_erase _ _ (ht h)
  have hScard : S.card = r := by simp [S]
  have hd (F : MvPowerSeries (Fin (r+1)) (Algebra.even n))
      (T : Finset (Fin (r+1))) (hT : T ⊆ S) :
      coeff (referenceUV_labelIndex T) (pderiv p F) = coeff (referenceUV_labelIndex (insert p T)) F := by
    rw [coeff_pderiv, labelIndex_insert T p (hp T hT), referenceUV_labelIndex_apply,
      ite_eq_right (hp T hT), Nat.cast_zero, zero_add, mul_one]
  have hA₀ (i : Fin (r+1)) (hi : i ≠ p) : A i = X := by
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hi
    rw [← hk]
    exact Fin.lastCases_castSucc k
  have hcoe (T : Finset (Fin (r+1))) (hT : T ⊆ S) :
      ((coeff (referenceUV_labelIndex T) Z : Algebra.even n) : Algebra n) = E (X ^ T.card) := by
    have ht : Fin.last r ∉ T := hp T hT
    simpa only [Z, E, A, ite_eq_right ht] using gaussianPartition_coeff_labelIndex_lastCases C X J hA T
  have hcoeW (T : Finset (Fin (r+1))) (hT : T ⊆ S) :
      ((coeff (referenceUV_labelIndex (insert p T)) W : Algebra.even n) : Algebra n) = K T.card := by
    let e : Fin T.card ≃ T := (finCongr (Fintype.card_coe T).symm).trans (Fintype.equivFin T).symm
    have hcomm (i j : Fin (r+1)) : Commute (A i) (A j) :=
      gaussianExternal_commute_of_parity (A i) (A j) (hA i)
    change ((coeff (referenceUV_labelIndex (insert p T))
      (referenceUV_formalSourceLog (referenceUV_gaussianPartitionSeries C A hA)) : Algebra.even n) :
        Algebra n) = _
    rw [formalGaussianLog_coeff_labelIndex,
      referenceUV_gaussianCovarianceJointCumulant_insert_last C T p (hp T hT) e A hcomm]
    have hm : (fun i => A (e i)) = fun _ : Fin T.card => X := by
      funext i
      exact hA₀ _ (fun he => hp T hT (he ▸ (e i).property))
    rw [hm]
    change gaussianCovarianceJointCumulant C (Fin.lastCases (A p) (fun _ : Fin T.card => X)) = _
    have hap : A p = J := by simp only [A, p, Fin.lastCases_last]
    rw [hap]
  have hR : ((coeff (referenceUV_labelIndex S) (pderiv p Z) : Algebra.even n) : Algebra n) = E (X ^ r * J) := by
    rw [hd Z S (Finset.Subset.refl S)]
    have hS : insert p S = Finset.univ := Finset.insert_erase (Finset.mem_univ p)
    have hcard : (insert p S).card = r + 1 := by simp [hS]
    have hpS : Fin.last r ∈ insert p S := Finset.mem_insert_self p S
    simpa only [Z, E, A, ite_eq_left hpS, hcard, Nat.add_sub_cancel] using
      gaussianPartition_coeff_labelIndex_lastCases C X J hA (insert p S)
  have hEq := congrArg (fun F : MvPowerSeries (Fin (r+1)) (Algebra.even n) =>
    ((coeff (referenceUV_labelIndex S) F : Algebra.even n) : Algebra n)) hderiv
  rw [coeff_mul_labelIndex, hR, AddSubmonoidClass.coe_finsetSum] at hEq
  rw [← hEq]
  trans ∑ U ∈ S.powerset, E (X ^ U.card) * K (r - U.card)
  · apply Finset.sum_congr rfl
    intro U hU
    have hsub := Finset.mem_powerset.mp hU
    rw [Subalgebra.coe_mul, hd W _ Finset.sdiff_subset, hcoe U hsub, hcoeW _ Finset.sdiff_subset,
      Finset.card_sdiff_of_subset hsub, hScard]
  · have h := Finset.sum_powerset_apply_card (fun k => E (X ^ k) * K (r-k)) (x := S)
    rw [hScard] at h
    simpa only [Nat.cast_smul_eq_nsmul ℂ] using h

/-- The signed ordinary-order coefficient is the one-source Gaussian
cumulant with exactly one mark and `r` ordinary copies. Its factorial
counts the ordinary labels. This holds before any convergence estimate. -/
theorem coeff_gaussianMarkedLog_eq_cumulant {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (X J : GaussianExternalAlgebra m n)
    (hX : parityMap _ X = X) (hJ : parityMap _ J = J) (r : ℕ) :
    let E := externalCovarianceFunctional C
    let Z := firstSourceExternalMomentSeries E X
    let M := firstSourceExternalMomentSeries (E.comp (LinearMap.mulRight ℂ J)) X
    PowerSeries.coeff r (Z.invOfUnit 1 * M) =
      (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C (Fin.lastCases J (fun _ : Fin r => X)) := by
  intro E Z M
  let K (k : ℕ) := gaussianCovarianceJointCumulant C (Fin.lastCases J (fun _ : Fin k => X))
  let Q : PowerSeries (Algebra n) := PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ • K k
  have hZM : Z * Q = M := by
    ext k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Z, M, Q, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [gaussianMarkedCumulant_moment_convolution C X J hX hJ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_smul]
    congr 1
    have hik : i ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
    have hf : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k-i).factorial : ℂ) = (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have h₁ : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₂ : ((k-i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₃ : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linear_combination -hf
  have hZ : PowerSeries.constantCoeff Z = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [Z, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, one_smul, E]
    rw [← externalCovarianceFunctional_doubled]
    simp
  rw [← hZM, ← mul_assoc, PowerSeries.invOfUnit_mul Z 1 (by simpa using hZ), one_mul,
    PowerSeries.coeff_mk]

/-- The actual receiving Wick coefficient is the signed Gaussian cumulant
of the native split exponent with one source insertion. The sign and
ordinary-label factorial are determined before the BBF expansion. -/
theorem coeff_markedStepLogSeries_partialWick_eq_cumulant {m : ℕ}
    (g : Fin m → ℂ) (X J : TwoBlock.Alg m)
    (hX : parityMap _ (TwoBlock.splitAlg X) = TwoBlock.splitAlg X)
    (hJ : parityMap _ (TwoBlock.splitAlg J) = TwoBlock.splitAlg J) (r : ℕ) :
    PowerSeries.coeff r (markedStepLogSeries (TwoBlock.partialWick g) X J) =
      TwoBlock.phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal g)
        (Fin.lastCases (TwoBlock.splitAlg J) (fun _ : Fin r => TwoBlock.splitAlg X))) := by
  rw [coeff_markedStepLogSeries_partialWick, coeff_gaussianMarkedLog_eq_cumulant _ _ _ hX hJ]

open GMT20Parameters TwoBlock

/-- On the selected native shell, the ordinary exponent used by the
vacuum-normalized one-source transfer supplies the `r` unmarked copies.
Any parity-fixed incoming source supplies the one additional label. -/
theorem coeff_nativeReceiving_markedStepLogSeries_eq_cumulant (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (V : Alg (irDim (packet7InitialRadius D) L)) (r : ℕ)
    (hV : parityMap _ V = V) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
    let cov := nativeReceivingCovariance D g L j
    PowerSeries.coeff r (markedStepLogSeries (partialWick cov) X J) =
      phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal cov)
        (Fin.lastCases (splitAlg J) (fun _ : Fin r => splitAlg X))) :=
  coeff_markedStepLogSeries_partialWick_eq_cumulant _ _ _
    (parityMap_split_nativeReceivingExponent D g L j)
    (parityMap_split_substitute_rescaleEven _ hV) r

/-- The same native coefficient, with the distinguished source at the
root slot used by the pinned planar placement and the degree count.
The permutation moves no field within an ordered endpoint. -/
theorem coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (V : Alg (irDim (packet7InitialRadius D) L)) (r : ℕ)
    (hV : parityMap _ V = V) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
    let cov := nativeReceivingCovariance D g L j
    PowerSeries.coeff r (markedStepLogSeries (partialWick cov) X J) =
      phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal cov)
        (Fin.cons (splitAlg J) (fun _ : Fin r => splitAlg X))) := by
  intro c P X J cov
  let F : Fin (r+1) → GaussianExternalAlgebra (irDim c L) (irDim c L) :=
    Fin.cons (splitAlg J) (fun _ : Fin r => splitAlg X)
  have hcomm (i k : Fin (r+1)) : Commute (F i) (F k) := by
    apply gaussianExternal_commute_of_parity
    refine Fin.cases (motive := fun i => parityMap _ (F i) = F i) ?_ (fun i => ?_) i
    · exact parityMap_split_substitute_rescaleEven _ hV
    · exact parityMap_split_nativeReceivingExponent D g L j
  have hlabels : Fin.lastCases (splitAlg J) (fun _ : Fin r => splitAlg X) =
      F ∘ finRotate (r + 1) := by
    calc
      _ = Fin.snoc (fun _ : Fin r => splitAlg X) (splitAlg J) := by
        funext i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
      _ = _ := Fin.snoc_eq_cons_rotate _ _
  have hf := coeff_nativeReceiving_markedStepLogSeries_eq_cumulant D g L j V r hV
  dsimp only at hf
  rw [hf, hlabels, referenceUV_gaussianCovarianceJointCumulant_equiv (Matrix.diagonal cov) F hcomm]

end TiltedIsing.Impl.Reference.Packet7R1
