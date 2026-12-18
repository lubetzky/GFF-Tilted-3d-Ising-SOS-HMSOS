-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalBlocks

/-! # Diagonal quadratic absorption on the entire surviving algebra -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Set.powersetCard

private def coordinateMode {n : ℕ} (j : Fin (2*n)) : Fin n :=
  if h : j.val < n then ⟨j.val,h⟩ else ⟨j.val-n,by omega⟩

private theorem coordinateGenerator_mem_mode {n : ℕ} (j : Fin (2*n)) (i : Fin n)
    (hji : coordinateMode j = i) :
    ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ (Fin (2*n))) j) ∈
      Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n))) := by
  subst i
  by_cases hj : j.val < n
  · have he : (Pi.basisFun ℂ (Fin (2*n))) j = blackVector (coordinateMode j) := by
      rw [Pi.basisFun_apply,blackVector,coordinateMode,dite_eq_left hj]
      congr 1
    rw [he]
    exact blackGenerator_mem_siteWords _ (Set.mem_singleton _)
  · have he : (Pi.basisFun ℂ (Fin (2*n))) j = whiteVector (coordinateMode j) := by
      rw [Pi.basisFun_apply,whiteVector,coordinateMode,dite_eq_right hj]
      congr 1
      exact Fin.ext (by dsimp; omega)
    rw [he]
    exact whiteGenerator_mem_siteWords _ (Set.mem_singleton _)

private theorem modeWedge_mem {n r : ℕ} (i : Fin n) (v : Fin r → GeneratorSpace n)
    (hv : ∀ j, ExteriorAlgebra.ι ℂ (v j) ∈
      Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n)))) :
    ExteriorAlgebra.ιMulti ℂ r v ∈ Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n))) := by
  induction r with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    exact gaussianColourWordsOn_one _
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    exact gaussianColourWordsOn_mul _ (hv 0) (ih _ (fun j => hv j.succ))

private theorem modeBasis_mem {n : ℕ} (s : Finset (Fin (2*n))) (i : Fin n) :
    monomialBasis n (s.filter fun j => coordinateMode j = i) ∈
      Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n))) := by
  let t := s.filter fun j => coordinateMode j = i
  let u := ofCard (s := t) (n := t.card) rfl
  change (Pi.basisFun ℂ (Fin (2*n))).ExteriorAlgebra t ∈ _
  rw [ExteriorAlgebra.basis_apply_ofCard _ (s_card := (rfl : t.card = t.card))]
  apply modeWedge_mem
  intro k
  apply coordinateGenerator_mem_mode
  have hk : ofFinEmbEquiv.symm u k ∈ u := by
    apply (mem_range_ofFinEmbEquiv_symm_iff_mem u _).mp
    exact ⟨k,rfl⟩
  exact (Finset.mem_filter.mp (show _ ∈ t from hk)).2

private theorem modeBasis_product {n : ℕ} (s : Finset (Fin (2*n))) (modes : List (Fin n))
    (hmodes : modes.Nodup) :
    ∃ c : ℂ, c ≠ 0 ∧
      (modes.map (fun i => monomialBasis n (s.filter fun j => coordinateMode j = i))).prod =
        c • monomialBasis n (s.filter fun j => coordinateMode j ∈ modes) := by
  classical
  let b := Pi.basisFun ℂ (Fin (2*n))
  induction modes with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    simp only [List.map_nil,List.prod_nil,List.not_mem_nil,Finset.filter_false,one_smul]
    change 1 = b.ExteriorAlgebra ∅
    rw [ExteriorAlgebra.basis_apply_ofCard b Finset.card_empty]
    exact (ExteriorAlgebra.ιMulti_zero_apply _).symm
  | cons i modes ih =>
    obtain ⟨hi, hm⟩ := List.nodup_cons.mp hmodes
    obtain ⟨c,hc,hprod⟩ := ih hm
    let u := s.filter fun j => coordinateMode j = i
    let v := s.filter fun j => coordinateMode j ∈ modes
    have hd : Disjoint u v := by
      apply Finset.disjoint_left.mpr
      intro j hu hv
      exact hi ((Finset.mem_filter.mp hu).2 ▸ (Finset.mem_filter.mp hv).2)
    let p := ofCard (s := u) (n := u.card) rfl
    let q := ofCard (s := v) (n := v.card) rfl
    let h : Disjoint p.val q.val := hd
    let sign : ℂ := ((permOfDisjoint h).sign : ℤ)
    have hsign : sign ≠ 0 := by simp [sign]
    have hmul : monomialBasis n u * monomialBasis n v =
        sign • monomialBasis n (s.filter fun j => coordinateMode j ∈ i :: modes) := by
      have he : (disjUnion h : Finset (Fin (2*n))) =
          s.filter fun j => coordinateMode j ∈ i :: modes := by
        ext j
        simp only [coe_disjUnion,Finset.mem_disjUnion,Finset.mem_filter,List.mem_cons,u,v,p,q,val_ofCard]
        tauto
      have hmul := ExteriorAlgebra.basis_mul_of_disjoint b p q h
      rw [he] at hmul
      exact hmul
    refine ⟨c * sign, mul_ne_zero hc hsign, ?_⟩
    rw [List.map_cons,List.prod_cons,hprod,mul_smul_comm,hmul,smul_smul]

/-- Absorption of a diagonal compensating jet holds on every exterior
insertion. The factor uses each integrated mode once. The residual
quadratic and the generator rescaling are on the surviving side. -/
theorem physicalTorusField_shellMoment_diagonal_absorb {n : ℕ}
    (g a : Fin n → ℂ) (hden : ∀ i, 1 + g i * a i ≠ 0) (X : Algebra n) :
    let den i := 1 + g i * a i
    let P := physicalTorusFieldDiagonalScaling fun i => (den i)⁻¹
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id LinearMap.id
      (X * bilinearExp n (Matrix.diagonal a)) =
      (∏ i, den i) • (bilinearExp n (Matrix.diagonal fun i => a i / den i) *
        finiteVolumeShellMoment (Matrix.diagonal fun i => g i / den i) LinearMap.id P X) := by
  intro den P
  let lhs := (externalCovarianceFunctional (d := n) (Matrix.diagonal g)).comp
    ((ExteriorAlgebra.map ((LinearMap.id (R := ℂ) (M := GeneratorSpace n)).prod LinearMap.id)).toLinearMap.comp
      (LinearMap.mulRight ℂ (bilinearExp n (Matrix.diagonal a))))
  let rhs := (∏ i, den i) • (LinearMap.mulLeft ℂ (bilinearExp n (Matrix.diagonal fun i => a i / den i))).comp
    ((externalCovarianceFunctional (Matrix.diagonal fun i => g i / den i)).comp
      (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap)
  have he : lhs = rhs := by
    apply (monomialBasis n).ext
    intro s
    let Xs (i : Fin n) := monomialBasis n (s.filter fun j => coordinateMode j = i)
    let Z := ((List.finRange n).map Xs).prod
    obtain ⟨c,hc,hprod⟩ := modeBasis_product s (List.finRange n) (List.nodup_finRange n)
    have hZ : Z = c • monomialBasis n s := by
      simpa only [List.mem_finRange,Finset.filter_true] using hprod
    have hk : lhs Z = rhs Z := physicalTorusField_shellMoment_diagonalModeProduct_absorb
      g a hden Xs (modeBasis_mem s)
    rw [hZ,map_smul,map_smul] at hk
    have inv := congrArg (fun Y : Algebra n => c⁻¹ • Y) hk
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using inv
  exact LinearMap.congr_fun he X

end TiltedIsing.Impl.RG.Packet3

