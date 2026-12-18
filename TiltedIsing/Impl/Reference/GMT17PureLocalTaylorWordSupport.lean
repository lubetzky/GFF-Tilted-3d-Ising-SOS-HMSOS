-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementExpansion
public import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import Mathlib.Tactic

/-! # Exterior support of a Taylor word

A repeated generator gives a zero word. Otherwise there is a single
nonzero exterior coefficient and all occurrence labels can be counted
on its support.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

namespace TaylorTrimLeg

variable {N : ℕ}

/-- Generator index corresponding to a Taylor leg's color and site. -/
noncomputable def index (a : TaylorTrimLeg N) : Fin (2 * taylorJetDim N) :=
  if a.plus then siteWhiteIndex (taylorJetEquiv N a.site)
  else siteBlackIndex (taylorJetEquiv N a.site)

/-- Reading the site of an exterior index recovers the original label. -/
theorem genSite_index (a : TaylorTrimLeg N) :
    genSite a.index = taylorJetEquiv N a.site := by
  unfold index
  split <;> ext <;> simp [siteWhiteIndex, siteBlackIndex, genSite]

/-- Reading the color of an exterior index recovers its original label. -/
theorem genBlack_index (a : TaylorTrimLeg N) : genBlack a.index = !a.plus := by
  cases a with
  | mk plus s => cases plus <;> simp [index, siteWhiteIndex, siteBlackIndex, genBlack]

/-- Leg fields are individual exterior generators. -/
theorem field_eq_generator (a : TaylorTrimLeg N) :
    a.field = ExteriorAlgebra.ι ℂ (Pi.single a.index 1) := by
  unfold field taylorJetGenerator index
  split_ifs <;> rfl

end TaylorTrimLeg

/-- A nonzero coefficient of an ordered generator word has exactly the
word's exterior support, with no repeated generator indices. -/
theorem coord_taylorWord_ne_zero_support {N : ℕ} (word : List (TaylorTrimLeg N))
    (T : Finset (Fin (2 * taylorJetDim N)))
    (hT : (monomialBasis (taylorJetDim N)).repr (word.map TaylorTrimLeg.field).prod T ≠ 0) :
    Function.Injective (fun i : Fin word.length => (word.get i).index) ∧
      Finset.univ.image (fun i : Fin word.length => (word.get i).index) = T := by
  classical
  let f (i : Fin word.length) := (word.get i).index
  let W := ExteriorAlgebra.ιMulti ℂ word.length
    (fun i => (Pi.single (f i) 1 : GeneratorSpace (taylorJetDim N)))
  have hW : W = (word.map TaylorTrimLeg.field).prod := by
    unfold W
    rw [ExteriorAlgebra.ιMulti_apply]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [f, TaylorTrimLeg.field_eq_generator, List.get_eq_getElem]
  change Function.Injective f ∧ Finset.univ.image f = T
  rw [← hW] at hT
  have hf : Function.Injective f := by
    by_contra hinj
    have hz : W = 0 := ExteriorAlgebra.ιMulti_eq_zero_of_not_inj (fun h =>
      hinj (fun _ _ hij => h (congrArg (fun a => (Pi.single a 1 : GeneratorSpace (taylorJetDim N))) hij)))
    exact hT (by simp [hz])
  refine ⟨hf, ?_⟩
  let S := Finset.univ.image f
  have hcard : S.card = word.length := by simp [S, Finset.card_image_of_injective _ hf]
  obtain ⟨sgn, he⟩ := prod_ι_single_eq_sign_smul S word.length hcard f hf
    (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i))
  rw [← ExteriorAlgebra.ιMulti_apply] at he
  change W = _ at he
  by_contra hne
  apply hT
  rw [he, map_smul, Module.Basis.repr_self]
  simp [show T ≠ S from Ne.symm hne]

/-- The derivative and color/chirality label counts of an ordered
nonzero word are the corresponding counts on the exterior support.
The function may select any grade or charge of a leg. -/
theorem sum_taylorWord_labels_of_coord_ne_zero {N : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin (2 * taylorJetDim N) → A) (word : List (TaylorTrimLeg N))
    (T : Finset (Fin (2 * taylorJetDim N)))
    (hT : (monomialBasis (taylorJetDim N)).repr (word.map TaylorTrimLeg.field).prod T ≠ 0) :
    ∑ i ∈ T, f i = (word.map fun a => f a.index).sum := by
  classical
  obtain ⟨hinj, h⟩ := coord_taylorWord_ne_zero_support word T hT
  rw [← h, Finset.sum_image (fun i _ j _ hij => hinj hij)]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

end TiltedIsing.Impl.Reference.GMT20Parameters
