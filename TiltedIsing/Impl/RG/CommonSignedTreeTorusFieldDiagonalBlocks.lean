-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalPair
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # Independent diagonal shell blocks on the surviving algebra -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem blackGenerator_mem_siteWords {n : ℕ} (S : Set (Fin n))
    {i : Fin n} (hi : i ∈ S) :
    ExteriorAlgebra.ι ℂ (blackVector i) ∈ Submodule.span ℂ (gaussianColourWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWordsOn S)
    ⟨1, 0, (fun _ => i), Fin.elim0, (fun _ => hi), (fun j => j.elim0), rfl⟩
  simpa [gaussianColourWord,ExteriorAlgebra.ιMulti_succ_apply] using h

private theorem whiteGenerator_mem_siteWords {n : ℕ} (S : Set (Fin n))
    {i : Fin n} (hi : i ∈ S) :
    ExteriorAlgebra.ι ℂ (whiteVector i) ∈ Submodule.span ℂ (gaussianColourWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWordsOn S)
    ⟨0, 1, Fin.elim0, (fun _ => i), (fun j => j.elim0), (fun _ => hi), rfl⟩
  simpa [gaussianColourWord,ExteriorAlgebra.ιMulti_succ_apply] using h

private theorem shellMoment_map_mem_siteSupport {n d : ℕ} (S : Set (Fin n))
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) {X : Algebra n}
    (hX : X ∈ Submodule.span ℂ (gaussianColourWordsOn S)) :
    ExteriorAlgebra.map (LinearMap.id.prod P) X ∈ Submodule.span ℂ (gaussianExternalWordsOn S) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,s,b,w,hb,hw,rfl⟩ := hx
    simp only [gaussianColourWord,map_mul,ExteriorAlgebra.map_apply_ιMulti]
    exact gaussianExternalWordsOn_mul S
      (gaussianExternalWordsOn_monomial S _ (fun j => blackGenerator_mem_siteWords S (hb j)))
      (gaussianExternalWordsOn_monomial S _ (fun j => whiteGenerator_mem_siteWords S (hw j)))
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

/-- A diagonal shell action factors on distinct actual mode blocks in
the given product order. The outgoing projection may mix those
modes. The proof factors only the integrated Gaussian and leaves the
order of all surviving odd fields intact. -/
theorem physicalTorusField_shellMoment_diagonal_blockProduct
    {n d : ℕ} (g : Fin n → ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (modes : List (Fin n)) (hmode : modes.Nodup) (X : Fin n → Algebra n)
    (hX : ∀ i ∈ modes, X i ∈ Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n)))) :
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P (modes.map X).prod =
      (modes.map (fun i => finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P (X i))).prod := by
  let f i := ExteriorAlgebra.map (LinearMap.id.prod P) (X i)
  have hcross : modes.Pairwise (fun i j => ∀ a ∈ ({i} : Set (Fin n)), ∀ b ∈ ({j} : Set (Fin n)),
      Matrix.diagonal g a b = 0 ∧ Matrix.diagonal g b a = 0) := by
    apply hmode.imp
    intro i j hij a ha b hb
    have ha' := Set.mem_singleton_iff.mp ha
    have hb' := Set.mem_singleton_iff.mp hb
    subst a
    subst b
    exact ⟨Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)⟩
  have h := externalCovarianceFunctional_independent_family (Matrix.diagonal g)
    (fun i => ({i} : Set (Fin n))) f modes
    (fun i hi => shellMoment_map_mem_siteSupport _ P (hX i hi)) hcross
  unfold finiteVolumeShellMoment
  rw [map_list_prod,List.map_map]
  exact h

end TiltedIsing.Impl.RG.Packet3

