-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrenceWords
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic

/-! # The concatenation sign is invariant under the placement of even children -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- If both concatenations cover the original labels, exchanging
complete even child words preserves the Wick concatenation sign. -/
theorem physicalT3_correctionConcatSign_eq_of_evenBlocks {m N : ℕ} (hN : N = 2*m)
    {blocks blocks' : List (List (Fin N))} (hperm : blocks.Perm blocks')
    (hlen : ∀ l ∈ blocks, Even l.length)
    (h : blocks.flatten.Perm (List.finRange N))
    (h' : blocks'.flatten.Perm (List.finRange N)) :
    ((gaussianOccurrencePermutation _ h).sign : ℂ) =
      ((gaussianOccurrencePermutation _ h').sign : ℂ) := by
  subst N
  classical
  let b := Pi.basisFun ℂ (Fin (2*m))
  let gen (i : Fin (2*m)) := ExteriorAlgebra.ι ℂ (b i)
  let word (l : List (Fin (2*m))) := (l.map gen).prod
  have he (l : List (Fin (2*m))) (hl : l ∈ blocks) : GrassmannEven (word l) := by
    have hw : word l = ExteriorAlgebra.ιMulti ℂ l.length (b ∘ l.get) := by
      rw [ExteriorAlgebra.ιMulti_apply]
      change word l = (List.ofFn (gen ∘ l.get)).prod
      rw [← List.map_ofFn, List.ofFn_get]
    rw [hw]
    exact grassmannEven_of_mem_exteriorPower (hlen l hl)
      (ExteriorAlgebra.ιMulti_range ℂ _ ⟨_, rfl⟩)
  have hp : (blocks.map word).Pairwise Commute := by
    rw [List.pairwise_map]
    exact List.pairwise_of_forall_mem_list (fun a ha b _ => (he a ha).commute (word b))
  have hprod := List.Perm.prod_eq' (hperm.map word) hp
  have hword (L : List (List (Fin (2*m)))) : (L.map word).prod = (L.flatten.map gen).prod := by
    rw [List.map_flatten, List.prod_flatten, List.map_map]
    rfl
  rw [hword, hword, gaussianOccurrenceWord_product _ h b,
    gaussianOccurrenceWord_product _ h' b] at hprod
  have ht : topCoefficient m (ExteriorAlgebra.ιMulti ℂ (2*m) b) = 1 := by
    rw [← monomialBasis_univ]
    simp [topCoefficient]
  simpa only [map_smul, ht, smul_eq_mul, mul_one] using congrArg (topCoefficient m) hprod

/-- Within each child the original order supplies its own sign. The
concatenation carries their product, with both permutations evaluated
on the same complete set of occurrence labels. -/
theorem physicalT3_correctionConcatSign_of_slotPerms {m N : ℕ} (hN : N = 2*m)
    (B : List (Σ l : List (Fin N), Equiv.Perm (Fin l.length)))
    (h : (B.map Sigma.fst).flatten.Perm (List.finRange N))
    (h' : (B.map (fun k => List.ofFn (k.1.get ∘ k.2))).flatten.Perm (List.finRange N)) :
    ((gaussianOccurrencePermutation _ h').sign : ℂ) =
      (B.map (fun k => (k.2.sign : ℂ))).prod * ((gaussianOccurrencePermutation _ h).sign : ℂ) := by
  subst N
  classical
  let b := Pi.basisFun ℂ (Fin (2*m))
  let gen (i : Fin (2*m)) := ExteriorAlgebra.ι ℂ (b i)
  let word (l : List (Fin (2*m))) := (l.map gen).prod
  have hw (l : List (Fin (2*m))) :
      word l = ExteriorAlgebra.ιMulti ℂ l.length (b ∘ l.get) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    change word l = (List.ofFn (gen ∘ l.get)).prod
    rw [← List.map_ofFn, List.ofFn_get]
  have hs (l : List (Fin (2*m))) (σ : Equiv.Perm (Fin l.length)) :
      word (List.ofFn (l.get ∘ σ)) = (σ.sign : ℂ) • word l := by
    rw [hw l]
    have he := (ExteriorAlgebra.ιMulti ℂ l.length).map_perm (b ∘ l.get) σ
    have hcomp : word (List.ofFn (l.get ∘ σ)) =
        ExteriorAlgebra.ιMulti ℂ l.length ((b ∘ l.get) ∘ σ) := by
      rw [ExteriorAlgebra.ιMulti_apply]
      exact congrArg List.prod (List.map_ofFn (f := l.get ∘ σ) (g := gen))
    simpa only [← hcomp, Units.smul_def, Int.cast_smul_eq_zsmul] using he
  have hp (B : List (Σ l : List (Fin (2*m)), Equiv.Perm (Fin l.length))) :
      word (B.map (fun k => List.ofFn (k.1.get ∘ k.2))).flatten =
      (B.map (fun k => (k.2.sign : ℂ))).prod • word (B.map Sigma.fst).flatten := by
    induction B with
    | nil => simp
    | cons k B ih =>
      simp only [List.map_cons, List.flatten_cons, List.prod_cons,
        show ∀ l r, word (l ++ r) = word l * word r from fun l r => by
          simp only [word, List.map_append, List.prod_append]]
      rw [hs, ih, smul_mul_assoc, mul_smul_comm, mul_smul]
  have hprod := hp B
  change ((_ : List (Fin (2*m))).map gen).prod =
    _ • ((_ : List (Fin (2*m))).map gen).prod at hprod
  rw [gaussianOccurrenceWord_product _ h' b, gaussianOccurrenceWord_product _ h b] at hprod
  have ht : topCoefficient m (ExteriorAlgebra.ιMulti ℂ (2*m) b) = 1 := by
    rw [← monomialBasis_univ]
    simp [topCoefficient]
  simpa only [map_smul, ht, smul_eq_mul, mul_one] using congrArg (topCoefficient m) hprod

end TiltedIsing.Impl.RG.Packet3
