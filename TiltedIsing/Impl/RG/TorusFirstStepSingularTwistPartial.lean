-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks
import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFunctional
public import TiltedIsing.Impl.RG.TorusFirstTreesActualConvolution
import Mathlib.Tactic

/-! # Ordered basis calculation for the split Gaussian partial -/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann Dimers

private theorem castFinEquiv_symm {a b : ℕ} (h : a = b) (i : Fin b) :
    (Equiv.cast (congrArg Fin h)).symm i = i.cast h.symm := by
  subst b
  rfl

private theorem splitFast_val (m k : ℕ) (i : Fin (2 * m)) :
    (firstStepFastGeneratorEmbedding m k i).val =
      if i.val < m then i.val else i.val + k := by
  have hsum : 2 * m = m + m := by omega
  let j := i.cast hsum
  have hj (h : 2 * m = m + m) : i.cast h = j := rfl
  change ((firstStepSplitGeneratorIndex m k).symm (.inl i)).val = _
  simp only [firstStepSplitGeneratorIndex, Equiv.symm_trans, Equiv.trans_apply,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_symm]
  rw [castFinEquiv_symm hsum.symm,
    castFinEquiv_symm (by omega : 2 * (m + k) = (m + k) + (m + k))]
  simp only [hj]
  rcases h : (finSumFinEquiv.symm j : Fin m ⊕ Fin m) with a | a
  · have hv : i.val = a.val := by
      have he := congrArg finSumFinEquiv h
      simpa [j] using congrArg Fin.val he
    simp [firstStepPairSplitReindex, hv, a.isLt]
  · have hv : i.val = a.val + m := by
      have he := congrArg finSumFinEquiv h
      simpa [j] using congrArg Fin.val he
    simp [firstStepPairSplitReindex, hv, show ¬a.val + m < m by omega]
    omega

private theorem splitSlow_val (m k : ℕ) (i : Fin (2 * k)) :
    (firstStepSlowGeneratorEmbedding m k i).val =
      if i.val < k then m + i.val else m + m + i.val := by
  have hsum : 2 * k = k + k := by omega
  let j := i.cast hsum
  have hj (h : 2 * k = k + k) : i.cast h = j := rfl
  change ((firstStepSplitGeneratorIndex m k).symm (.inr i)).val = _
  simp only [firstStepSplitGeneratorIndex, Equiv.symm_trans, Equiv.trans_apply,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_symm]
  rw [castFinEquiv_symm hsum.symm,
    castFinEquiv_symm (by omega : 2 * (m + k) = (m + k) + (m + k))]
  simp only [hj]
  rcases h : (finSumFinEquiv.symm j : Fin k ⊕ Fin k) with a | a
  · have hv : i.val = a.val := by
      have he := congrArg finSumFinEquiv h
      simpa [j] using congrArg Fin.val he
    simp [firstStepPairSplitReindex, hv, a.isLt, Nat.add_comm]
  · have hv : i.val = a.val + k := by
      have he := congrArg finSumFinEquiv h
      simpa [j] using congrArg Fin.val he
    simp [firstStepPairSplitReindex, hv, show ¬a.val + k < k by omega]
    omega

private theorem splitFast_strictMono (m k : ℕ) :
    StrictMono (firstStepFastGeneratorEmbedding m k) := by
  intro a b h
  change a.val < b.val at h
  change (firstStepFastGeneratorEmbedding m k a).val <
    (firstStepFastGeneratorEmbedding m k b).val
  rw [splitFast_val, splitFast_val]
  split_ifs <;> omega

private theorem splitSlow_strictMono (m k : ℕ) :
    StrictMono (firstStepSlowGeneratorEmbedding m k) := by
  intro a b h
  change a.val < b.val at h
  change (firstStepSlowGeneratorEmbedding m k a).val <
    (firstStepSlowGeneratorEmbedding m k b).val
  rw [splitSlow_val, splitSlow_val]
  split_ifs <;> omega

private theorem sort_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset α) (e : α ↪ β) (he : StrictMono e) :
    (s.map e).sort = s.sort.map e := by
  apply (s.map e).sortedLT_sort.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact (s.sortedLT_sort.pairwise).imp (fun h => he h)
  · simp

private theorem sort_union_of_lt {α : Type*} [LinearOrder α] (s t : Finset α)
    (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    (s ∪ t).sort = s.sort ++ t.sort := by
  apply (s ∪ t).sortedLT_sort.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    exact ⟨s.sortedLT_sort.pairwise, t.sortedLT_sort.pairwise, by simpa using h⟩
  · simp

private theorem monomialBasis_sort {n : ℕ} (s : Finset (Fin (2 * n))) :
    monomialBasis n s =
      (s.sort.map fun i => ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ _ i)).prod := by
  rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ (Fin (2 * n))) rfl]
  let t : Set.powersetCard (Fin (2 * n)) s.card := ⟨s, rfl⟩
  change ExteriorAlgebra.ιMulti ℂ s.card
    ((Pi.basisFun ℂ _) ∘ Set.powersetCard.ofFinEmbEquiv.symm t) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  have h : List.ofFn (Set.powersetCard.ofFinEmbEquiv.symm t :
      Fin s.card → Fin (2 * n)) = s.sort := by
    apply List.SortedLT.eq_of_mem_iff
    · exact (Set.powersetCard.ofFinEmbEquiv.symm t).strictMono.sortedLT_ofFn
    · exact s.sortedLT_sort
    · intro i
      rw [List.mem_ofFn, Finset.mem_sort]
      exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t i
  simpa only [Function.comp_def, List.map_ofFn] using
    congrArg (fun l => (l.map fun i => ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ _ i)).prod) h

/-- Apply an order-preserving coordinate embedding to the ordered exterior monomial basis. -/
private theorem map_monomialBasis {n d : ℕ} (e : Fin (2 * n) ↪ Fin (2 * d))
    (he : StrictMono e) (s : Finset (Fin (2 * n))) :
    ExteriorAlgebra.map ((Pi.basisFun ℂ (Fin (2 * n))).constr ℂ
      fun j => Pi.basisFun ℂ (Fin (2 * d)) (e j)) (monomialBasis n s) =
      monomialBasis d (s.map e) := by
  rw [monomialBasis_sort, monomialBasis_sort, sort_map_of_strictMono _ _ he, map_list_prod]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ _) = ExteriorAlgebra.ι ℂ _
  rw [ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis]

private noncomputable def wedgeList {n : ℕ} (l : List (GeneratorSpace n)) : Algebra n :=
  (l.map (ExteriorAlgebra.ι ℂ)).prod

private theorem generator_mul_wedgeList {n : ℕ}
    (v : GeneratorSpace n) (l : List (GeneratorSpace n)) :
    ExteriorAlgebra.ι ℂ v * wedgeList l =
      (-1 : ℂ) ^ l.length • (wedgeList l * ExteriorAlgebra.ι ℂ v) := by
  induction l with
  | nil => simp [wedgeList]
  | cons w l ih =>
    change ExteriorAlgebra.ι ℂ v * (ExteriorAlgebra.ι ℂ w * wedgeList l) =
      (-1 : ℂ) ^ (l.length + 1) •
        ((ExteriorAlgebra.ι ℂ w * wedgeList l) * ExteriorAlgebra.ι ℂ v)
    rw [← mul_assoc, generator_anticommute n v w, neg_mul, mul_assoc, ih,
      mul_smul_comm, ← smul_neg, ← mul_assoc, pow_succ, mul_neg_one, neg_smul, smul_neg]

private theorem wedgeList_swap {n : ℕ} (l r : List (GeneratorSpace n)) :
    wedgeList l * wedgeList r =
      (-1 : ℂ) ^ (l.length * r.length) • (wedgeList r * wedgeList l) := by
  induction l with
  | nil => simp [wedgeList]
  | cons v l ih =>
    change (ExteriorAlgebra.ι ℂ v * wedgeList l) * wedgeList r =
      (-1 : ℂ) ^ ((l.length + 1) * r.length) •
        (wedgeList r * (ExteriorAlgebra.ι ℂ v * wedgeList l))
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, generator_mul_wedgeList,
      smul_mul_assoc, smul_smul, mul_assoc, Nat.add_mul, one_mul, pow_add]

private theorem monomialBasis_swap {n : ℕ} (s t : Finset (Fin (2 * n))) :
    monomialBasis n s * monomialBasis n t =
      (-1 : ℂ) ^ (s.card * t.card) • (monomialBasis n t * monomialBasis n s) := by
  rw [monomialBasis_sort s, monomialBasis_sort t]
  have h := wedgeList_swap (s.sort.map (Pi.basisFun ℂ (Fin (2 * n))))
    (t.sort.map (Pi.basisFun ℂ (Fin (2 * n))))
  have hs : (s.sort).length = s.card := s.length_sort _
  have ht : (t.sort).length = t.card := t.length_sort _
  rw [List.length_map, List.length_map, hs, ht] at h
  simpa only [wedgeList, List.map_map, Function.comp_def] using h

private theorem monomialBasis_union_of_lt {n : ℕ} (s t : Finset (Fin (2 * n)))
    (h : ∀ i ∈ s, ∀ j ∈ t, i < j) :
    monomialBasis n (s ∪ t) = monomialBasis n s * monomialBasis n t := by
  rw [monomialBasis_sort, sort_union_of_lt s t h, List.map_append, List.prod_append,
    monomialBasis_sort, monomialBasis_sort]

private noncomputable def splitFastLinear (m k : ℕ) : GeneratorSpace m →ₗ[ℂ] GeneratorSpace (m + k) :=
  (Pi.basisFun ℂ _).constr ℂ fun i => Pi.basisFun ℂ _ (firstStepFastGeneratorEmbedding m k i)

private noncomputable def splitSlowLinear (m k : ℕ) : GeneratorSpace k →ₗ[ℂ] GeneratorSpace (m + k) :=
  (Pi.basisFun ℂ _).constr ℂ fun i => Pi.basisFun ℂ _ (firstStepSlowGeneratorEmbedding m k i)

private theorem splitMonomial {m k : ℕ} (s : Finset (Fin (2 * (m + k)))) :
    monomialBasis (m + k) s = firstStepGaussianReorderingSign m k s •
      (ExteriorAlgebra.map (splitFastLinear m k)
        (monomialBasis m (firstStepGaussianFastCoordinates m k s)) *
        ExteriorAlgebra.map (splitSlowLinear m k)
          (monomialBasis k (firstStepGaussianSlowCoordinates m k s))) := by
  let ef := firstStepFastGeneratorEmbedding m k
  let es := firstStepSlowGeneratorEmbedding m k
  let sf := firstStepGaussianFastCoordinates m k s
  let ss := firstStepGaussianSlowCoordinates m k s
  let fb := (sf.filter fun i => i.val < m).map ef
  let fw := (sf.filter fun i => m ≤ i.val).map ef
  let sb := (ss.filter fun i => i.val < k).map es
  let sw := (ss.filter fun i => k ≤ i.val).map es
  have hf : fb ∪ fw = sf.map ef := by
    unfold fb fw
    rw [← Finset.map_union]
    simp only [← not_lt]
    exact congrArg (fun t => Finset.map ef t) (Finset.filter_union_filter_not_eq _ sf)
  have hs : sb ∪ sw = ss.map es := by
    unfold sb sw
    rw [← Finset.map_union]
    simp only [← not_lt]
    exact congrArg (fun t => Finset.map es t) (Finset.filter_union_filter_not_eq _ ss)
  have hfmem {i : Fin (2 * m)} : i ∈ sf ↔ ef i ∈ s := by
    simp [sf, ef, firstStepGaussianFastCoordinates]
  have hsmem {i : Fin (2 * k)} : i ∈ ss ↔ es i ∈ s := by
    simp [ss, es, firstStepGaussianSlowCoordinates]
  have hu : sf.map ef ∪ ss.map es = s := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        exact hfmem.mp hi
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        exact hsmem.mp hi
    · intro hj
      apply Finset.mem_union.mpr
      rcases h : firstStepSplitGeneratorIndex m k j with i | i
      · have he : ef i = j := (Equiv.symm_apply_eq _).mpr h.symm
        exact Or.inl (Finset.mem_map.mpr ⟨i, hfmem.mpr (he ▸ hj), he⟩)
      · have he : es i = j := (Equiv.symm_apply_eq _).mpr h.symm
        exact Or.inr (Finset.mem_map.mpr ⟨i, hsmem.mpr (he ▸ hj), he⟩)
  have hfb {i} (hi : i ∈ fb) : i.val < m := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have h := (Finset.mem_filter.mp hj).2
    simpa [ef, splitFast_val, h] using h
  have hfw {i} (hi : i ∈ fw) : m + k ≤ i.val ∧ i.val < m + m + k := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have h := (Finset.mem_filter.mp hj).2
    simp [ef, splitFast_val, show ¬j.val < m by omega]
    have := j.isLt
    omega
  have hsb {i} (hi : i ∈ sb) : m ≤ i.val ∧ i.val < m + k := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have h := (Finset.mem_filter.mp hj).2
    simp [es, splitSlow_val, h]
  have hsw {i} (hi : i ∈ sw) : m + m + k ≤ i.val := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have h := (Finset.mem_filter.mp hj).2
    simp [es, splitSlow_val, show ¬j.val < k by omega]
    omega
  have hsort : s = ((fb ∪ sb) ∪ (fw ∪ sw)) := by
    rw [← hu, ← hf, ← hs]
    ac_rfl
  change monomialBasis (m + k) s =
    _ • (ExteriorAlgebra.map (splitFastLinear m k) (monomialBasis m sf) *
      ExteriorAlgebra.map (splitSlowLinear m k) (monomialBasis k ss))
  rw [splitFastLinear, splitSlowLinear, map_monomialBasis _ (splitFast_strictMono m k),
    map_monomialBasis _ (splitSlow_strictMono m k)]
  change monomialBasis (m + k) s =
    _ • (monomialBasis (m + k) (sf.map ef) * monomialBasis (m + k) (ss.map es))
  have hfOrder : ∀ i ∈ fb, ∀ j ∈ fw, i < j := by
    intro i hi j hj
    have h₁ := hfb hi
    have h₂ := (hfw hj).1
    exact Fin.lt_def.mpr (by omega)
  have hsOrder : ∀ i ∈ sb, ∀ j ∈ sw, i < j := by
    intro i hi j hj
    have h₁ := (hsb hi).2
    have h₂ := hsw hj
    exact Fin.lt_def.mpr (by omega)
  have hbs : ∀ i ∈ fb, ∀ j ∈ sb, i < j := by
    intro i hi j hj
    exact Fin.lt_def.mpr (lt_of_lt_of_le (hfb hi) (hsb hj).1)
  have hws : ∀ i ∈ fw, ∀ j ∈ sw, i < j := by
    intro i hi j hj
    exact Fin.lt_def.mpr (lt_of_lt_of_le (hfw hi).2 (hsw hj))
  have hcolor : ∀ i ∈ fb ∪ sb, ∀ j ∈ fw ∪ sw, i < j := by
    intro i hi j hj
    have h₁ : i.val < m + k := by
      rcases Finset.mem_union.mp hi with hi | hi
      · have := hfb hi
        omega
      · exact (hsb hi).2
    have h₂ : m + k ≤ j.val := by
      rcases Finset.mem_union.mp hj with hj | hj
      · exact (hfw hj).1
      · have := hsw hj
        omega
    exact Fin.lt_def.mpr (lt_of_lt_of_le h₁ h₂)
  conv_lhs => rw [hsort]
  rw [← hf, ← hs, monomialBasis_union_of_lt _ _ hcolor,
    monomialBasis_union_of_lt _ _ hbs, monomialBasis_union_of_lt _ _ hws,
    monomialBasis_union_of_lt _ _ hfOrder, monomialBasis_union_of_lt _ _ hsOrder]
  have hsign : firstStepGaussianReorderingSign m k s = (-1 : ℂ) ^ (sb.card * fw.card) := by
    simp [firstStepGaussianReorderingSign, sb, fw, sf, ss, Nat.mul_comm]
  rw [hsign]
  simp only [mul_assoc]
  rw [← mul_assoc (monomialBasis (m + k) sb) (monomialBasis (m + k) fw),
    monomialBasis_swap sb fw, smul_mul_assoc, mul_smul_comm]
  simp [mul_assoc]

private theorem splitFastLinear_eq (m k : ℕ) :
    splitFastLinear m k = gaussianGeneratorMap (Fin.castAdd k) (Fin.castAdd k) := by
  apply (Pi.basisFun ℂ (Fin (2 * m))).ext
  intro j
  rw [splitFastLinear, Module.Basis.constr_basis]
  by_cases h : j.val < m
  · let i : Fin m := ⟨j.val, h⟩
    have hi : (Pi.basisFun ℂ (Fin (2 * m))) j = blackVector i := by
      simp only [Pi.basisFun_apply, blackVector]
      rfl
    rw [hi, gaussianGeneratorMap_black]
    simp only [Pi.basisFun_apply, blackVector]
    have hj : firstStepFastGeneratorEmbedding m k j =
        (i.castAdd k).castLE (by omega : m + k ≤ 2 * (m + k)) := by
      apply Fin.ext
      simp [splitFast_val, h, i]
    rw [hj]
  · let i : Fin m := ⟨j.val - m, by have := j.isLt; omega⟩
    have hj : j = ⟨m + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hi : (Pi.basisFun ℂ (Fin (2 * m))) j = whiteVector i := by
      simp only [Pi.basisFun_apply, whiteVector, hj]
    rw [hi, gaussianGeneratorMap_white]
    simp only [Pi.basisFun_apply, whiteVector]
    congr 1
    apply Fin.ext
    simp [splitFast_val, h, i]
    omega

private theorem splitSlowLinear_eq (m k : ℕ) :
    splitSlowLinear m k = gaussianGeneratorMap (Fin.natAdd m) (Fin.natAdd m) := by
  apply (Pi.basisFun ℂ (Fin (2 * k))).ext
  intro j
  rw [splitSlowLinear, Module.Basis.constr_basis]
  by_cases h : j.val < k
  · let i : Fin k := ⟨j.val, h⟩
    have hi : (Pi.basisFun ℂ (Fin (2 * k))) j = blackVector i := by
      simp only [Pi.basisFun_apply, blackVector]
      rfl
    rw [hi, gaussianGeneratorMap_black]
    simp only [Pi.basisFun_apply, blackVector]
    congr 1
    apply Fin.ext
    simp [splitSlow_val, h, i, Nat.add_comm]
  · let i : Fin k := ⟨j.val - k, by have := j.isLt; omega⟩
    have hj : j = ⟨k + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hi : (Pi.basisFun ℂ (Fin (2 * k))) j = whiteVector i := by
      simp only [Pi.basisFun_apply, whiteVector, hj]
    rw [hi, gaussianGeneratorMap_white]
    simp only [Pi.basisFun_apply, whiteVector]
    congr 1
    apply Fin.ext
    simp [splitSlow_val, h, i]
    omega

private theorem windowGaussianExpectation_fastMonomial {m k : ℕ}
    (G : Matrix (Fin m) (Fin m) ℂ) (hG : G.transpose = G)
    (s : Finset (Fin (2 * (m + k)))) :
    windowGaussianExpectation G (firstStepGaussianFastMonomial (m := m) (k := k) s) =
      gaussianCovarianceFunctional G (monomialBasis m (firstStepGaussianFastCoordinates m k s)) := by
  rw [firstStepGaussianFastMonomial,
    ← map_monomialBasis _ (splitFast_strictMono m m)]
  change windowGaussianExpectation G
    (ExteriorAlgebra.map (splitFastLinear m m)
      (monomialBasis m (firstStepGaussianFastCoordinates m k s))) = _
  rw [splitFastLinear_eq]
  let X := ExteriorAlgebra.map (gaussianGeneratorMap (Fin.castAdd m) (Fin.castAdd m))
    (monomialBasis m (firstStepGaussianFastCoordinates m k s))
  change windowGaussianExpectation G X = _
  calc
    _ = windowGaussianExpectation G.transpose X :=
      congrArg (fun C => windowGaussianExpectation C X) hG.symm
    _ = _ := by
      simp only [gaussianCovarianceFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        gaussianExpectationLinearMap_apply, windowGaussianExpectation, X]
      rfl

/-- Joint covariance of independent fast and slow pairs in the numbered split carrier. -/
noncomputable def firstStepSplitCovariance {m k : ℕ} (G : Matrix (Fin m) (Fin m) ℂ)
    (H : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (m + k)) (Fin (m + k)) ℂ :=
  (Matrix.fromBlocks G 0 0 H).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The existing normalized fast partial followed by the slow expectation equals the
joint normalized expectation for independent covariance blocks. This calculation on the
ordered monomial basis checks the sign when fast white fields cross slow black fields. -/
theorem firstStepGaussianConvolutionPartial_then_gaussian {m k : ℕ}
    (G : Matrix (Fin m) (Fin m) ℂ) (hG : G.transpose = G)
    (H : Matrix (Fin k) (Fin k) ℂ) (F : Algebra (m + k)) :
    gaussianCovarianceFunctional H (firstStepGaussianConvolutionPartial m k G F) =
      gaussianCovarianceFunctional (firstStepSplitCovariance G H) F := by
  have h : (gaussianCovarianceFunctional H).comp (firstStepGaussianConvolutionPartial m k G) =
      gaussianCovarianceFunctional (firstStepSplitCovariance G H) := by
    apply (monomialBasis (m + k)).ext
    intro s
    rw [LinearMap.comp_apply, firstStepGaussianConvolutionPartial_basis,
      windowGaussianExpectation_fastMonomial G hG, map_smul]
    conv_rhs => rw [splitMonomial s, splitFastLinear_eq, splitSlowLinear_eq, map_smul]
    let C := firstStepSplitCovariance G H
    let bf : Fin m → Fin (m + k) := Fin.castAdd k
    let bs : Fin k → Fin (m + k) := Fin.natAdd m
    have h₁ (i j) : C (bf i) (bs j) = 0 := by simp [C, bf, bs, firstStepSplitCovariance]
    have h₂ (i j) : C (bs i) (bf j) = 0 := by simp [C, bf, bs, firstStepSplitCovariance]
    have hf : C.submatrix bf bf = G := by
      ext i j
      simp [C, bf, firstStepSplitCovariance]
    have hs : C.submatrix bs bs = H := by
      ext i j
      simp [C, bs, firstStepSplitCovariance]
    rw [gaussianCovarianceFunctional_independent C bf bf bs bs h₁ h₂, hf, hs]
    simp only [smul_eq_mul, mul_assoc]
  exact LinearMap.congr_fun h F

/-- Read the fast and slow generator coordinates from the numbered
convolution carrier, preserving their original signs and colours. -/
noncomputable def firstStepJointGeneratorSplit (m k : ℕ) :
    GeneratorSpace (m+k) →ₗ[ℂ] (GeneratorSpace m × GeneratorSpace k) where
  toFun z := (fun i => z (firstStepFastGeneratorEmbedding m k i),
    fun j => z (firstStepSlowGeneratorEmbedding m k j))
  map_add' x y := by rfl
  map_smul' c x := by rfl

private theorem firstStepJointGeneratorSplit_comp_fast (m k : ℕ) :
    (firstStepJointGeneratorSplit m k).comp (splitFastLinear m k) =
      LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k) := by
  apply (Pi.basisFun ℂ (Fin (2*m))).ext
  intro i
  rw [LinearMap.comp_apply, splitFastLinear, Module.Basis.constr_basis]
  apply Prod.ext
  · funext j
    change (Pi.basisFun ℂ (Fin (2*(m+k)))) (firstStepFastGeneratorEmbedding m k i)
      (firstStepFastGeneratorEmbedding m k j) = (Pi.basisFun ℂ (Fin (2*m))) i j
    simp [Pi.basisFun_apply, Pi.single_apply, (firstStepFastGeneratorEmbedding m k).injective.eq_iff]
  · funext j
    have h : firstStepSlowGeneratorEmbedding m k j ≠ firstStepFastGeneratorEmbedding m k i := by
      intro h
      change (firstStepSplitGeneratorIndex m k).symm (Sum.inr j) =
        (firstStepSplitGeneratorIndex m k).symm (Sum.inl i) at h
      have he := (firstStepSplitGeneratorIndex m k).symm.injective h
      cases he
    change (Pi.basisFun ℂ (Fin (2*(m+k)))) (firstStepFastGeneratorEmbedding m k i)
      (firstStepSlowGeneratorEmbedding m k j) = 0
    simp [Pi.basisFun_apply, h]

private theorem firstStepJointGeneratorSplit_comp_slow (m k : ℕ) :
    (firstStepJointGeneratorSplit m k).comp (splitSlowLinear m k) =
      LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k) := by
  apply (Pi.basisFun ℂ (Fin (2*k))).ext
  intro j
  rw [LinearMap.comp_apply, splitSlowLinear, Module.Basis.constr_basis]
  apply Prod.ext
  · funext i
    have h : firstStepFastGeneratorEmbedding m k i ≠ firstStepSlowGeneratorEmbedding m k j := by
      intro h
      change (firstStepSplitGeneratorIndex m k).symm (Sum.inl i) =
        (firstStepSplitGeneratorIndex m k).symm (Sum.inr j) at h
      have he := (firstStepSplitGeneratorIndex m k).symm.injective h
      cases he
    change (Pi.basisFun ℂ (Fin (2*(m+k)))) (firstStepSlowGeneratorEmbedding m k j)
      (firstStepFastGeneratorEmbedding m k i) = 0
    simp [Pi.basisFun_apply, h]
  · funext i
    change (Pi.basisFun ℂ (Fin (2*(m+k)))) (firstStepSlowGeneratorEmbedding m k j)
      (firstStepSlowGeneratorEmbedding m k i) = (Pi.basisFun ℂ (Fin (2*k))) j i
    simp [Pi.basisFun_apply, Pi.single_apply, (firstStepSlowGeneratorEmbedding m k).injective.eq_iff]

/-- The numbered fast–slow convolution and the external-valued Gaussian
functional agree on the whole joined exterior algebra. This identity
keeps the retained slow polynomial unevaluated (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem firstStepGaussianConvolutionPartial_eq_external {m k : ℕ}
    (G : Matrix (Fin m) (Fin m) ℂ) (hG : G.transpose = G) (F : Algebra (m+k)) :
    firstStepGaussianConvolutionPartial m k G F =
      externalCovarianceFunctional G (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k) F) := by
  have h : firstStepGaussianConvolutionPartial m k G =
      (externalCovarianceFunctional G).comp (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k)).toLinearMap := by
    apply (monomialBasis (m+k)).ext
    intro s
    rw [firstStepGaussianConvolutionPartial_basis, windowGaussianExpectation_fastMonomial G hG]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    conv_rhs => rw [splitMonomial s, map_smul, map_mul]
    rw [map_smul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      firstStepJointGeneratorSplit_comp_fast,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      firstStepJointGeneratorSplit_comp_slow,
      externalCovarianceFunctional_separated, smul_smul]
  exact LinearMap.congr_fun h F

/-- The fast functional is a right module map over the retained exterior
algebra. The retained quadratic factor can be kept outside fast integration. -/
theorem firstStepExternalCovarianceFunctional_mul_slow {m k : ℕ}
    (G : Matrix (Fin m) (Fin m) ℂ) (X : GaussianExternalAlgebra m k) (S : Algebra k) :
    externalCovarianceFunctional G
      (X * ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)) S) =
      externalCovarianceFunctional G X * S := by
  let slow := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k))
  let left := (externalCovarianceFunctional G).comp
    (LinearMap.mulRight ℂ (slow S))
  let right := (LinearMap.mulRight ℂ S).comp (externalCovarianceFunctional G)
  have h : left = right := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span m k)
    rintro _ ⟨r,s,t,u,v,e,_,_,rfl⟩
    change externalCovarianceFunctional G
      (gaussianExternalWord u v e * slow S) = externalCovarianceFunctional G
        (gaussianExternalWord u v e) * S
    rw [gaussianExternalWord, mul_assoc, ← map_mul slow,
      externalCovarianceFunctional_separated, externalCovarianceFunctional_separated,
      smul_mul_assoc]
  exact LinearMap.congr_fun h X

/-- The numbered convolution leaves all retained factors intact, even
a slow quadratic factor with vanishing diagonal entries. -/
theorem firstStepGaussianConvolutionPartial_mul_slow {m k : ℕ}
    (G : Matrix (Fin m) (Fin m) ℂ) (hG : G.transpose = G) (X : Algebra (m+k))
    (S : Algebra k) :
    firstStepGaussianConvolutionPartial m k G
      (X * ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift (n := m) (k := k)) S) =
      firstStepGaussianConvolutionPartial m k G X * S := by
  have hs : torusFirstTreesSlowExteriorLift (n := m) (k := k) = splitSlowLinear m k := by
    apply (Pi.basisFun ℂ (Fin (2*k))).ext
    intro i
    rw [torusFirstTreesSlowExteriorLift, splitSlowLinear, Module.Basis.constr_basis,
      Module.Basis.constr_basis, Pi.basisFun_apply]
  rw [hs, firstStepGaussianConvolutionPartial_eq_external G hG,
    firstStepGaussianConvolutionPartial_eq_external G hG, map_mul,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, firstStepJointGeneratorSplit_comp_slow]
  exact firstStepExternalCovarianceFunctional_mul_slow G _ S

/-- Restriction of both mode colours to the strictly positive-cutoff indices. -/
noncomputable def firstStepRetainedGeneratorProjection {m k : ℕ}
    (slow : Fin k ↪ Fin m) : GeneratorSpace m →ₗ[ℂ] GeneratorSpace k := by
  let L : ((Fin m → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] ((Fin k → ℂ) × (Fin k → ℂ)) :=
    { toFun := fun b => (b.1 ∘ slow, b.2 ∘ slow)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (torusFirstStepGeneratorColorEquiv k).symm.toLinearMap.comp
    (L.comp (torusFirstStepGeneratorColorEquiv m).toLinearMap)

/-- Split the numbered copy into the entire original mode field and
its restriction to retained modes. The same map handles both colours. -/
theorem firstStepJointGeneratorSplit_colourLift {m k : ℕ}
    (slow : Fin k ↪ Fin m) (v : GeneratorSpace m) :
    let E := torusFirstStepGeneratorColorEquiv
    let L := torusFirstTreesColorConvolutionLift slow
    firstStepJointGeneratorSplit m k ((E (m+k)).symm ((L.prodMap L) (E m v))) =
      (v,firstStepRetainedGeneratorProjection slow v) := by
  intro E L
  apply Prod.ext
  · funext i
    let j := firstStepFastGeneratorEmbedding m k i
    have hj := splitFast_val m k i
    change ((E (m+k)).symm ((L.prodMap L) (E m v))) j = v i
    by_cases hi : i.val < m
    · have hj' : j.val = i.val := by simpa [j,hi] using hj
      have hj₀ : j.val < m+k := by omega
      simp [E,L,torusFirstStepGeneratorColorEquiv,torusFirstTreesColorConvolutionLift,
        hj',show i.val < m+k by omega,hi,Fin.ext_iff]
    · have hj' : j.val = i.val+k := by simpa [j,hi] using hj
      have hj₀ : ¬j.val < m+k := by omega
      have hsub : j.val - (m+k) = i.val - m := by omega
      have hi' : i.val-m < m := by omega
      have he : m + (i.val - m) = i.val := by omega
      simp [E,L,torusFirstStepGeneratorColorEquiv,torusFirstTreesColorConvolutionLift,
        hj₀,hsub,hi',he,Fin.ext_iff]
  · funext i
    let j := firstStepSlowGeneratorEmbedding m k i
    have hj := splitSlow_val m k i
    change ((E (m+k)).symm ((L.prodMap L) (E m v))) j =
      firstStepRetainedGeneratorProjection slow v i
    by_cases hi : i.val < k
    · have hj' : j.val = m+i.val := by simpa [j,hi] using hj
      have hj₀ : j.val < m+k := by omega
      have hjm : ¬j.val < m := by omega
      have hsub : j.val - m = i.val := by omega
      simp [E,L,torusFirstStepGeneratorColorEquiv,torusFirstTreesColorConvolutionLift,
        firstStepRetainedGeneratorProjection,hj₀,hjm,hsub,hi,Function.comp_def,Fin.ext_iff]
    · have hj' : j.val = m+m+i.val := by simpa [j,hi] using hj
      have hj₀ : ¬j.val < m+k := by omega
      have hsub : j.val - (m+k) = m + (i.val-k) := by omega
      have hs₀ : ¬j.val - (m+k) < m := by omega
      have hs : j.val - (m+k) - m = i.val-k := by omega
      simp [E,L,torusFirstStepGeneratorColorEquiv,torusFirstTreesColorConvolutionLift,
        firstStepRetainedGeneratorProjection,hj₀,hs₀,hs,hi,Function.comp_def,Fin.ext_iff]

/-- Reindex both fast and slow colours and then read off the two
blocks. The two restrictions retain separate copies at an overlap. -/
theorem firstStepJointGeneratorSplit_colourReindex {n m k : ℕ}
    (f : Fin (m+k) → Fin n) (b : Fin m ↪ Fin n) (s : Fin k ↪ Fin n)
    (hf : ∀ i, f (Fin.castAdd k i) = b i) (hs : ∀ i, f (Fin.natAdd m i) = s i)
    (v : GeneratorSpace n) :
    let E := torusFirstStepGeneratorColorEquiv
    let z := E n v
    firstStepJointGeneratorSplit m k ((E (m+k)).symm (z.1 ∘ f,z.2 ∘ f)) =
      (firstStepRetainedGeneratorProjection b v,firstStepRetainedGeneratorProjection s v) := by
  intro E z
  apply Prod.ext
  · funext i
    let j := firstStepFastGeneratorEmbedding m k i
    change ((E (m+k)).symm (z.1 ∘ f,z.2 ∘ f)) j =
      firstStepRetainedGeneratorProjection b v i
    have hj := splitFast_val m k i
    by_cases hi : i.val < m
    · have hj' : j.val = i.val := by simpa [j,hi] using hj
      have hj₀ : j.val < m+k := by omega
      have he : (⟨j.val,hj₀⟩ : Fin (m+k)) = Fin.castAdd k ⟨i.val,hi⟩ :=
        Fin.ext hj'
      simp [E,z,torusFirstStepGeneratorColorEquiv,firstStepRetainedGeneratorProjection,
        hj₀,hi,he,Function.comp_def]
      rw [show f (⟨i.val,by omega⟩ : Fin (m+k)) = b ⟨i.val,hi⟩ from hf ⟨i.val,hi⟩]
    · have hj' : j.val = i.val+k := by simpa [j,hi] using hj
      have hj₀ : ¬j.val < m+k := by omega
      have hsub : j.val-(m+k) = i.val-m := by omega
      have he : (⟨j.val-(m+k),by omega⟩ : Fin (m+k)) =
          Fin.castAdd k ⟨i.val-m,by omega⟩ := Fin.ext hsub
      simp [E,z,torusFirstStepGeneratorColorEquiv,firstStepRetainedGeneratorProjection,
        hj₀,hi,he,Function.comp_def]
      apply congrArg v
      apply Fin.ext
      exact congrArg (fun t : Fin n => n+t.val) (hf ⟨i.val-m,by omega⟩)
  · funext i
    let j := firstStepSlowGeneratorEmbedding m k i
    change ((E (m+k)).symm (z.1 ∘ f,z.2 ∘ f)) j =
      firstStepRetainedGeneratorProjection s v i
    have hj := splitSlow_val m k i
    by_cases hi : i.val < k
    · have hj' : j.val = m+i.val := by simpa [j,hi] using hj
      have hj₀ : j.val < m+k := by omega
      have he : (⟨j.val,hj₀⟩ : Fin (m+k)) = Fin.natAdd m ⟨i.val,hi⟩ :=
        Fin.ext hj'
      simp [E,z,torusFirstStepGeneratorColorEquiv,firstStepRetainedGeneratorProjection,
        hj₀,hi,he,Function.comp_def]
      rw [show f (⟨m+i.val,by omega⟩ : Fin (m+k)) = s ⟨i.val,hi⟩ from hs ⟨i.val,hi⟩]
    · have hj' : j.val = m+m+i.val := by simpa [j,hi] using hj
      have hj₀ : ¬j.val < m+k := by omega
      have hsub : j.val-(m+k) = m+(i.val-k) := by omega
      have he : (⟨j.val-(m+k),by omega⟩ : Fin (m+k)) =
          Fin.natAdd m ⟨i.val-k,by omega⟩ := Fin.ext hsub
      simp [E,z,torusFirstStepGeneratorColorEquiv,firstStepRetainedGeneratorProjection,
        hj₀,hi,he,Function.comp_def]
      apply congrArg v
      apply Fin.ext
      exact congrArg (fun t : Fin n => n+t.val) (hs ⟨i.val-k,by omega⟩)

end TiltedIsing.Impl.RG

end
