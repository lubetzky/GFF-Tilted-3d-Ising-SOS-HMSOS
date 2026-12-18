-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityWickGraphs
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
public import TiltedIsing.Impl.RG.JetKernelLocalization
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # Anchoring the local reference Wick expansion at its external leg -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

private def referenceWickPositions {q : ℕ}
    (x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ)) : Fin (q + q + 2) → ℤ × ℤ :=
  Fin.append x.1 ![0, x.2]

private noncomputable def referenceWickSitesEquiv
    {r q : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (howner : ∀ v, ∃ i, A.owner i = v) :
    {y : Fin r → ℤ × ℤ // y (A.owner (Fin.natAdd (q + q) 0)) = 0} ≃
      {x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ) //
        ∀ i j, A.owner i = A.owner j → referenceWickPositions x i = referenceWickPositions x j} where
  toFun y := ⟨(fun i => y.val (A.owner (Fin.castAdd 2 i)),
    y.val (A.owner (Fin.natAdd (q + q) 1))), by
      have h : referenceWickPositions
          ((fun i => y.val (A.owner (Fin.castAdd 2 i))),
            y.val (A.owner (Fin.natAdd (q + q) 1))) = y.val ∘ A.owner := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [referenceWickPositions]
        · fin_cases j <;> simp [referenceWickPositions, y.property]
      intro i j hij
      rw [h]
      exact congrArg y.val hij⟩
  invFun x := ⟨fun v => referenceWickPositions x.val (Classical.choose (howner v)), by
    change referenceWickPositions x.val
      (Classical.choose (howner (A.owner (Fin.natAdd (q + q) 0)))) = 0
    have he := Classical.choose_spec (howner (A.owner (Fin.natAdd (q + q) 0)))
    rw [x.property _ _ he]
    simp [referenceWickPositions]⟩
  left_inv y := by
    apply Subtype.ext
    funext v
    let i := Classical.choose (howner v)
    have hi : A.owner i = v := Classical.choose_spec (howner v)
    change referenceWickPositions
      ((fun j => y.val (A.owner (Fin.castAdd 2 j))),
        y.val (A.owner (Fin.natAdd (q + q) 1))) i = y.val v
    rw [← hi]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [referenceWickPositions]
    · fin_cases j <;> simp [referenceWickPositions, y.property]
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext (funext fun j => ?_) ?_
    · let i := Fin.castAdd 2 j
      change referenceWickPositions x.val (Classical.choose (howner (A.owner i))) = x.val.1 j
      rw [x.property _ _ (Classical.choose_spec (howner (A.owner i)))]
      simp [referenceWickPositions, i]
    · let i := Fin.natAdd (q + q) (1 : Fin 2)
      change referenceWickPositions x.val (Classical.choose (howner (A.owner i))) = x.val.2
      rw [x.property _ _ (Classical.choose_spec (howner (A.owner i)))]
      simp [referenceWickPositions, i]

/-- Exactly reindex the joint anchored position sum for a signed local
reference word. The pinned site is the owner of the retained black leg.
The internal occurrences keep their Wick order, and the retained white
site is evaluated at its own vertex, even if the two retained legs
share a vertex (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem GaussianOccurrenceFamily.referenceWick_tsum_anchored_sites
    {r q : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (hword : ∀ v, 0 < (A.words v).length)
    (F : (Fin (q + q + 2) → ℤ × ℤ) → ℂ)
    (hsite : ∀ x, (∃ i j, A.owner i = A.owner j ∧ x i ≠ x j) → F x = 0) :
    (∑' x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ), F (Fin.append x.1 ![0, x.2])) =
      ∑' y : {y : Fin r → ℤ × ℤ // y (A.owner (Fin.natAdd (q + q) 0)) = 0},
        F (y.val ∘ A.owner) := by
  let S : Set ((Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ)) :=
    {x | ∀ i j, A.owner i = A.owner j → referenceWickPositions x i = referenceWickPositions x j}
  have hsub : Function.support (fun x => F (referenceWickPositions x)) ⊆ S := by
    intro x hx i j hij
    by_contra hne
    exact hx (hsite _ ⟨i, j, hij, hne⟩)
  have howner (v : Fin r) : ∃ i, A.owner i = v :=
    ⟨(A.words v).get ⟨0, hword v⟩, A.support v _ (List.get_mem _ _)⟩
  let E : {y : Fin r → ℤ × ℤ // y (A.owner (Fin.natAdd (q + q) 0)) = 0} ≃ S :=
    referenceWickSitesEquiv A howner
  change (∑' x, F (referenceWickPositions x)) = _
  rw [← tsum_subtype_eq_of_support_subset hsub]
  refine (E.tsum_eq (fun x : S => F (referenceWickPositions x.val))).symm.trans ?_
  apply tsum_congr
  intro y
  congr 1
  funext i
  change referenceWickPositions
      ((fun j => y.val (A.owner (Fin.castAdd 2 j))),
        y.val (A.owner (Fin.natAdd (q + q) 1))) i = y.val (A.owner i)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [referenceWickPositions]
  · fin_cases j <;> simp [referenceWickPositions, y.property]

private theorem onsite_value_const_positions
    (p : Fin 2 → ℝ × ℝ) (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (t : ℤ × ℤ) :
    (JetKernel.onsite p d hd he b hb hm c).value n a (fun _ => t) =
      (JetKernel.onsite p d hd he b hb hm c).value n a (fun _ => 0) := by
  by_cases h : n = d
  · subst n
    simp [JetKernel.onsite_value]
  · simp [JetKernel.onsite, h]

private theorem localize_value_const_positions
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    (n : ℕ) (a : Fin n → JetLeg) (t : ℤ × ℤ) :
    (JetKernel.localize p s l).value n a (fun _ => t) =
      (JetKernel.localize p s l).value n a (fun _ => 0) := by
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
    jetLocalQuartic, onsite_value_const_positions p _ _ _ _ _ _ _ n a t]

/-- An anchored Taylor test on the complete local Wick coefficient is
the same test on the signed connected graph expansion at the sites
of its vertices. The internal label word is fixed, and both exterior
signs are kept. The actual localized quadratic and quartic factors
evaluate at the origin and factor out of the anchored graph sum
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem jetKernelOneStepLocalWick_anchoredMoment_eq_connected
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (hword : ∀ v, 0 < (A.words v).length) (heven : ∀ v, Even (A.words v).length)
    (s : ℝ) (l : Fin r → JetLocalCoefficients)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (a : Fin (q + q + 2) → JetLeg) (test : ℤ × ℤ → ℂ) :
    let K (v : Fin r) := JetKernel.localize p s (l v)
    let V (x : Fin (q + q + 2) → ℤ × ℤ) :=
      jetKernelOneStepInputProduct A (fun v => (K v).value (A.words v).length)
        (fun i => (a i, x i))
    let C (x : Fin (q + q + 2) → ℤ × ℤ) :=
      jetKernelOneStepCovariance g (fun i => (a (Fin.castAdd 2 i), x (Fin.castAdd 2 i)))
    (∑' x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ),
      let b := Fin.append x.1 ![0, x.2]
      V b * renormalizedVertexCumulant A (C b) * test x.2) =
    V (fun _ => 0) * ∑' y : {y : Fin r → ℤ × ℤ // y (A.owner (Fin.natAdd (q + q) 0)) = 0},
      let b := y.val ∘ A.owner
      (A.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
        then gaussianMomentCoefficient (C b) σ else 0) * test (b (Fin.natAdd (q + q) 1)) := by
  intro K V C
  let _ : Nonempty (Fin r) := ⟨A.owner (Fin.natAdd (q + q) 0)⟩
  have hcum (M : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant A M = A.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
        then gaussianMomentCoefficient M σ else 0 := by
    rw [renormalizedVertexCumulant,
      A.physical_cumulant id id (renormalizedExternalVectors 2) M heven,
      Matrix.submatrix_id_id, renormalizedExternalVectors_monomial, map_smul,
      diracReplicaConnectedMoment_wick_graph_sum]
    change (A.wickSign * _) *
      (Grassmann.monomialBasis 2).coord (renormalizedExternalMonomial 2)
        (Grassmann.monomialBasis 2 (renormalizedExternalMonomial 2)) = _
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, ↓reduceIte, mul_one]
    rfl
  simp only [← hcum]
  let F (x : Fin (q + q + 2) → ℤ × ℤ) :=
    V x * renormalizedVertexCumulant A (C x) * test (x (Fin.natAdd (q + q) 1))
  have hsite (x : Fin (q + q + 2) → ℤ × ℤ)
      (hx : ∃ i j, A.owner i = A.owner j ∧ x i ≠ x j) :
      F x = 0 := by
    obtain ⟨i, j, howner, hne⟩ := hx
    let v := A.owner i
    have hl : (A.words v).get (A.wordSlot i) = i := A.get_wordSlot i
    obtain ⟨m, hm⟩ := A.exists_word_slot j
    have hm' : ∃ m : Fin (A.words v).length, (A.words v).get m = j := by
      dsimp only [v]
      rw [howner]
      exact ⟨m, hm⟩
    obtain ⟨m', hm'⟩ := hm'
    have hz : (K v).value (A.words v).length
        (fun k => a ((A.words v).get k)) (fun k => x ((A.words v).get k)) = 0 :=
      JetKernel.localize_isOnsite p s (l v) _ _ _
        (fun h => hne (by simpa only [hl, hm'] using h (A.wordSlot i) m'))
    have hV : V x = 0 := by
      unfold V jetKernelOneStepInputProduct
      exact Finset.prod_eq_zero (Finset.mem_univ v) hz
    simp only [F, hV, zero_mul]
  have hV0 (y : Fin r → ℤ × ℤ) : V (y ∘ A.owner) = V (fun _ => 0) := by
    unfold V jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro v _
    have hx : (fun i : Fin (A.words v).length => (y ∘ A.owner) ((A.words v).get i)) =
        fun _ => y v := by
      funext i
      exact congrArg y (A.support v _ (List.get_mem _ _))
    change (K v).value _ (fun i => a ((A.words v).get i)) (fun i => (y ∘ A.owner)
      ((A.words v).get i)) = _
    rw [hx]
    exact localize_value_const_positions p s (l v) _ _ (y v)
  rw [← tsum_mul_left]
  have hext (x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ)) :
      F (Fin.append x.1 ![0, x.2]) =
        V (Fin.append x.1 ![0, x.2]) *
          renormalizedVertexCumulant A (C (Fin.append x.1 ![0, x.2])) * test x.2 := by
    simp only [F, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp only [← hext]
  refine (A.referenceWick_tsum_anchored_sites hword F hsite).trans ?_
  apply tsum_congr
  intro y
  simp only [F, hV0, mul_assoc]

end TiltedIsing.Impl.RG
