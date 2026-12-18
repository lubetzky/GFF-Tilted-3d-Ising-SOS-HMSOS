-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedDegreeTranslations
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchTreeFiber
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementSummation
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import Mathlib.Tactic

/-! # Reassembling a fixed printed branching tree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private abbrev BranchChildSources {n d : ℕ}
    (m : Fin (n + 2) → ℕ) (child : Fin (n + 2) → SecondPrintedChildDatum) :=
  (Fin (2 * (d + 1)) ↪ PlaneSlot m) × (∀ i, SecondPrintedChildSource (m i) (child i))

private def branchPlacementEquiv {n : ℕ} (c : Fin (n + 2) → Unit ⊕ ShellTree 0) :
    ((∀ i, secondPrintedChildPositions (c i)) × (Fin (n + 1) → Position)) ≃
      ShellTree.Positions 1 (.inr ⟨n, c⟩) :=
  (show _ ≃ ChildPositions (fun i => secondPrintedChildPositions (c i)) from
    { toFun := fun ⟨p, x⟩ => (p 0, fun i => (x i, p i.succ))
      invFun := fun p => (Fin.cases p.1 (fun i => (p.2 i).2), fun i => (p.2 i).1)
      left_inv := by
        rintro ⟨p, x⟩
        apply Prod.ext
        · funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        · rfl
      right_inv := by
        rintro ⟨p, x⟩
        apply Prod.ext
        · simp
        · funext i
          simp }).trans (Equiv.cast (secondPrintedBranchPositions_eq c).symm)

private theorem cast_childPositions {n : ℕ} {P Q : Fin (n + 1) → Type}
    (h : P = Q) (p : ChildPositions P) :
    cast (congrArg ChildPositions h) p =
      (cast (congrFun h 0) p.1, fun i => ((p.2 i).1, cast (congrFun h i.succ) (p.2 i).2)) := by
  subst Q
  rfl

private theorem secondBranchWords_eq_contract {n : ℕ}
    (a w z : ℝ) (c : Fin (n + 2) → Unit ⊕ ShellTree 0)
    (p : ∀ i, secondPrintedChildPositions (c i)) (x : Fin (n + 1) → Position) :
    secondTreeFastWords a ![(bareCoordinate a, 0), (w, z)] (.inr ⟨n, c⟩) 0
        (branchPlacementEquiv c (p, x)) =
      contractFastChildren 1 z (fun i => secondPlacedChildWords a w z (c i) (p i) (Fin.cases 0 x i)) := by
  rw [secondTreeFastWords, ShellTree.words]
  unfold placedChildren
  rw [contractChildren, ite_eq_right (Nat.succ_ne_zero n), List.nil_append]
  congr 1
  funext i
  let raw (C : Unit ⊕ ShellTree 0) :=
    ShellTree.Positions.match_1 0 (fun _ => Type) C (fun _ => Unit) (ShellTree.Positions 0)
  have hRaw : secondPrintedChildPositions = raw := by
    funext C
    cases C <;> rfl
  have hF : (fun i => secondPrintedChildPositions (c i)) = (fun i => raw (c i)) :=
    congrArg (fun F => F ∘ c) hRaw
  let f (C : Unit ⊕ ShellTree 0) : Position → raw C → TreeWords :=
    ShellTree.Positions.match_1 0 (fun C => Position → raw C → TreeWords) C
      (fun _ y _ => localWord w y)
      (fun τ y u =>
        (τ.words a 0 ((![(bareCoordinate a, 0), (w, z)] : ShellHistory 1) ∘ Fin.castSucc) y u).flatMap
          (prepareWord z))
  have hw (C : Unit ⊕ ShellTree 0) (y : Position) (u : secondPrintedChildPositions C) :
      f C y (cast (congrFun hRaw C) u) = secondPlacedChildWords a w z C u y := by
    cases C with
    | inl u => rfl
    | inr τ =>
      obtain ⟨m, endpoints⟩ := τ
      change ((ShellTree.words a 0 ((![(bareCoordinate a, 0), (w, z)] : ShellHistory 1) ∘ Fin.castSucc)
        ⟨m, endpoints⟩ y (cast _ u)).flatMap (prepareWord z)) =
        (ShellTree.words a 0 (fun _ => (w, 0)) ⟨m, endpoints⟩ y u).flatMap (prepareWord z)
      have hu : ∀ h : secondPrintedChildPositions (.inr ⟨m, endpoints⟩) =
          ShellTree.Positions 0 ⟨m, endpoints⟩, cast h u = u := fun h => cast_eq h u
      have htop : (ShellTree.words a 0 ((![(bareCoordinate a, 0), (w, z)] : ShellHistory 1) ∘ Fin.castSucc)
          ⟨m, endpoints⟩ y u).flatMap (prepareWord z) =
          (ShellTree.words a 0 (fun _ => (w, 0)) ⟨m, endpoints⟩ y u).flatMap (prepareWord z) := by
        rfl
      exact (congrArg (fun v => (ShellTree.words a 0
        ((![(bareCoordinate a, 0), (w, z)] : ShellHistory 1) ∘ Fin.castSucc)
        ⟨m, endpoints⟩ y v).flatMap (prepareWord z)) (hu _)).trans htop
  simp only [branchPlacementEquiv, Equiv.trans_apply, Equiv.cast_apply, Equiv.coe_fn_mk]
  have hW : (![(bareCoordinate a, 0), (w, z)] (Fin.last (0 + 1))).1 = w := rfl
  have hZ : (![(bareCoordinate a, 0), (w, z)] (Fin.last (0 + 1))).2 = z := rfl
  simp only [hW, hZ]
  generalize_proofs hInst hCast at ⊢
  have hcast : cast hCast (p 0, fun i => (x i, p i.succ)) =
      (cast (congrFun hRaw (c 0)) (p 0),
        fun i => (x i, cast (congrFun hRaw (c i.succ)) (p i.succ))) :=
    cast_childPositions hF _
  have h₀ := congrArg Prod.fst hcast
  have hₛ (j : Fin (n + 1)) := congrArg (fun t => t.2 j) hcast
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero]
    exact (congrArg (f (c 0) 0) h₀).trans (hw (c 0) 0 (p 0))
  · simp only [Fin.cases_succ]
    have hh := congrArg (fun t : Position × raw (c j.succ) => f (c j.succ) (0 + t.1) t.2) (hₛ j)
    exact hh.trans (by simpa only [zero_add] using hw (c j.succ) (x j) (p j.succ))

private def branchSourcesEquiv {n d : ℕ} (c : Fin (n + 2) → Unit ⊕ ShellTree 0) :
    (Σ p : ∀ i, secondPrintedChildPositions (c i),
      Σ m : Fin (n + 2) → ℕ, (Fin (n + 1) → Position) ×
        BranchChildSources (d := d) m (fun i => ⟨c i, p i⟩)) ≃
      SecondBranchTreeSources d c where
  toFun u :=
    ⟨u.2.1, u.2.2.2.1,
      (fun i => ⟨(u.2.2.2.2 i).val, congrArg Sigma.fst (u.2.2.2.2 i).property⟩), u.2.2.1⟩
  invFun u := by
    obtain ⟨m, e, src, x⟩ := u
    let pp (i : Fin (n + 2)) : secondPrintedChildPositions (c i) :=
      cast (congrArg secondPrintedChildPositions (src i).property)
        (secondCompletePrintedChildPosition (m i) (src i).val)
    exact ⟨pp, m, x, e, fun i => ⟨(src i).val, by
      apply Sigma.ext (src i).property
      exact (cast_heq _ _).symm⟩⟩
  left_inv u := by
    obtain ⟨p, m, x, e, src⟩ := u
    let p' (i : Fin (n + 2)) : secondPrintedChildPositions (c i) :=
      cast (congrArg secondPrintedChildPositions (congrArg Sigma.fst (src i).property))
        (secondCompletePrintedChildPosition (m i) (src i).val)
    have hh (i : Fin (n + 2)) : p' i = p i :=
      eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj (src i).property).2)
    have H (u v : ∀ i, secondPrintedChildPositions (c i)) (huv : u = v)
        (s : ∀ i, SecondPrintedChildSource (m i) ⟨c i, u i⟩)
        (t : ∀ i, SecondPrintedChildSource (m i) ⟨c i, v i⟩)
        (ht : ∀ i, (s i).val = (t i).val) :
        HEq (⟨m, x, e, s⟩ : Σ m', (Fin (n + 1) → Position) ×
          BranchChildSources (d := d) m' (fun i => ⟨c i, u i⟩))
          (⟨m, x, e, t⟩ : Σ m', (Fin (n + 1) → Position) ×
            BranchChildSources (d := d) m' (fun i => ⟨c i, v i⟩)) := by
      subst v
      rw [show s = t from funext fun i => Subtype.ext (ht i)]
    exact Sigma.ext (funext hh) (H p' p (funext hh) _ src (fun _ => rfl))
  right_inv u := by
    obtain ⟨m, e, src, x⟩ := u
    rfl

private theorem secondBranchDegreeTests_tsum_eq {n d : ℕ} (a w z : ℝ)
    (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (c : Fin (n + 2) → Unit ⊕ ShellTree 0)
    (p : ∀ i, secondPrintedChildPositions (c i)) (q : Probe 2 (2 * (d + 1))) :
    (∑' x : Fin (n + 1) → Position, torusPairing q
      ((contractFastChildren 1 z
        (fun i => secondPlacedChildWords a w z (c i) (p i) (Fin.cases 0 x i))).symbol d q.color)) =
    ∑' m : Fin (n + 2) → ℕ, ((n + 2).factorial : ℂ)⁻¹ * secondParentJointChildTest z q
      (fun i => secondPrintedChildPointCoefficients a w z (m i) (c i) (p i)) := by
  classical
  let child (i : Fin (n + 2)) : SecondPrintedChildDatum := ⟨c i, p i⟩
  let J (m : Fin (n + 2) → ℕ) :=
    ((n + 2).factorial : ℂ)⁻¹ * secondParentJointChildTest z q
      (fun i => secondPrintedChildPointCoefficients a w z (m i) (c i) (p i))
  change _ = ∑' m, J m
  let B i := secondPrintedChildCap (c i)
  let P (x : Fin (n + 1) → Position) (i : Fin (n + 2)) :=
    secondPlacedChildWords a w z (c i) (p i) (Fin.cases 0 x i)
  have hZero (m : Fin (n + 2) → ℕ) (hm : ¬∀ i, m i < B i) : J m = 0 := by
    push Not at hm
    obtain ⟨i, hi⟩ := hm
    apply mul_eq_zero_of_right
    apply (secondParentJointChildTest z q).map_coord_zero i
    have hAt (C : Unit ⊕ ShellTree 0) (pc : secondPrintedChildPositions C) :
        secondPrintedChildPointCoefficients a w z (m i) C pc =
          secondTreeWordsPointCoefficients (m i) (secondPlacedChildWords a w z C pc 0) := by
      cases C <;> rfl
    rw [hAt]
    ext u
    rw [secondTreeWordsPointCoefficients_apply, Finsupp.zero_apply]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hv
    have hn := secondPlacedChildWords_degree_lt a w z (c i) (p i) 0 M hM
    have hne : M.1 ≠ m i := fun h => (not_lt_of_ge hi) (h ▸ hn)
    simp only [dite_eq_right hne]
  let A := ∀ i, Fin (B i)
  let cap : A ≃ {m : Fin (n + 2) → ℕ // ∀ i, m i < B i} :=
    (Equiv.piCongrRight fun i => (Fin.equivSubtype (n := B i))).trans
      (Equiv.subtypePiEquivPi (p := fun i (m : ℕ) => m < B i)).symm
  have hcap : (∑' m, J m) = ∑ t : A, J (fun i => (t i).val) := by
    have hS : Function.support J ⊆ {m | ∀ i, m i < B i} := by
      intro m hm
      exact Classical.not_not.mp (fun hh => hm (hZero m hh))
    rw [← tsum_subtype_eq_of_support_subset hS]
    change (∑' m : {m : Fin (n + 2) → ℕ // ∀ i, m i < B i}, J m.val) = _
    rw [← cap.tsum_eq (fun m => J m.val), tsum_fintype]
    rfl
  rw [hcap]
  exact ((hasSum_sum (s := Finset.univ) (fun t (_ : t ∈ Finset.univ) =>
    secondPrintedDegreeTest_hasSum (s := n + 1) a w z hD hZ (fun i => (t i).val) child q)).congr_fun
      (fun x => contractFastChildren_test_eq_sum_degrees z q (P x) B
        (fun i => secondPlacedChildWords_degree_lt a w z (c i) (p i) (Fin.cases 0 x i)))).tsum_eq

/-- A whole branching tree equals the complete source fibres assigned to
it. The child substitutions occur under the joint placement sum. The
resolved bound is `secondCompleteRelativeTest_summable_norm_order` and
the printed bound is `secondTree_summable_symbolMass_parts`. -/
theorem secondPrinted_branch_tree_fibers_eq {n d : ℕ} (a w z : ℝ)
    (hz : ‖(z : ℂ)‖ ≤ 1 / 2)
    (c : Fin (n + 2) → Unit ⊕ ShellTree 0) (q : Probe 2 (2 * (d + 1)))
    (hF : Summable (fun A : SecondCompleteRelativeIndex (n + 1) d =>
      torusPairing q (secondCompletePrintedSymbol a w z A q.color))) :
    let τ : {τ : ShellTree 1 // secondParentOrder τ = n + 1} := ⟨.inr ⟨n, c⟩, rfl⟩
    (∑' p : τ.val.Positions 1, ∑' A :
      {A : SecondCompleteRelativeIndex (n + 1) d // secondCompletePrintedPlacement A = some ⟨τ, p⟩},
      torusPairing q (secondCompletePrintedSymbol a w z A.val q.color)) =
    torusPairing q (fun k => ∑' p : τ.val.Positions 1,
      (secondTreeFastWords a ![(bareCoordinate a, 0), (w, z)] τ.val 0 p).symbol d q.color k) := by
  classical
  intro τ
  let F (A : SecondCompleteRelativeIndex (n + 1) d) :=
    torusPairing q (secondCompletePrintedSymbol a w z A q.color)
  let S := SecondBranchTreeSources d c
  let Q (u : S) := secondCompleteRelativeOfPrinted u.2.1 u.2.2.2 (fun i => (u.2.2.1 i).val)
  let E := branchSourcesEquiv (d := d) c
  rw [secondCompleteBranchTreeSources_tsum_eq c F hF]
  have hQ : Function.Injective Q :=
    Subtype.val_injective.comp (secondCompleteBranchTreeSourcesEquiv d c).injective
  have hE : Summable (F ∘ Q ∘ E) := hF.comp_injective (hQ.comp E.injective)
  change (∑' u : S, (F ∘ Q) u) = _
  rw [← E.tsum_eq (F ∘ Q)]
  change (∑' v, (F ∘ Q ∘ E) v) = _
  rw [hE.tsum_sigma' hE.sigma_factor]
  let hist : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  have hz₀ : |z| ≤ 1 / 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
  have hZ : 0 < 1 + z := by linarith only [(abs_le.mp hz₀).1]
  have hD : dressingDefined 1 z := fun k _ => (dressedDenominator_pos_of_positive_divisor hZ k).ne'
  have hHistZ : ∀ i : Fin 2, 1 + (hist i).2 ≠ 0 := by
    intro i
    fin_cases i
    · norm_num [hist]
    · exact hZ.ne'
  have hHistD : ∀ i : Fin 2, dressingDefined i.val (hist i).2 := by
    intro i
    fin_cases i
    · intro k _
      change 1 + 0 * cutoffLift 0 k ≠ 0
      simp
    · exact hD
  let f (p : τ.val.Positions 1) :=
    torusPairing q ((secondTreeFastWords a hist τ.val 0 p).symbol d q.color)
  let hCount : Countable (τ.val.Positions 1) := τ.val.countable_positions 1
  have hp := treeWords_hasSum_torusPairing_of_symbolMass (secondTreeFastWords a hist τ.val 0) q
    (secondTree_summable_symbolMass_parts a hist hHistZ hHistD τ.val d).2
  rw [← hp.tsum_eq, ← (branchPlacementEquiv c).tsum_eq f]
  have hf : Summable (fun t => f (branchPlacementEquiv c t)) :=
    hp.summable.comp_injective (branchPlacementEquiv c).injective
  rw [hf.tsum_prod' hf.prod_factor]
  apply tsum_congr
  intro p
  let child (i : Fin (n + 2)) : SecondPrintedChildDatum := ⟨c i, p i⟩
  let V (m : Fin (n + 2) → ℕ) (x : Fin (n + 1) → Position) (t : BranchChildSources (d := d) m child) :=
    F (secondCompleteRelativeOfPrinted t.1 x (fun i => (t.2 i).val))
  let J (m : Fin (n + 2) → ℕ) :=
    ((n + 2).factorial : ℂ)⁻¹ * secondParentJointChildTest z q
      (fun i => secondPrintedChildPointCoefficients a w z (m i) (c i) (p i))
  have hV : Summable (fun t : Σ m, (Fin (n + 1) → Position) × BranchChildSources (d := d) m child =>
      V t.1 t.2.1 t.2.2) := hE.sigma_factor p
  change (∑' t : Σ m, (Fin (n + 1) → Position) × BranchChildSources (d := d) m child,
      V t.1 t.2.1 t.2.2) = ∑' x, f (branchPlacementEquiv c (p, x))
  have hJ (m : Fin (n + 2) → ℕ) : (∑' t : (Fin (n + 1) → Position) × BranchChildSources (d := d) m child,
      V m t.1 t.2) = J m := by
    have h := hV.sigma_factor m
    rw [h.tsum_prod' h.prod_factor]
    exact (secondPrintedBranchDegreeFiber_hasSum_prepared a w z hD hZ.ne'
      (hz.trans_lt (by norm_num)) m child q).tsum_eq
  rw [hV.tsum_sigma' hV.sigma_factor]
  simp only [hJ]
  rw [← secondBranchDegreeTests_tsum_eq a w z hD hZ.ne' c p q]
  apply tsum_congr
  intro x
  rw [show f (branchPlacementEquiv c (p, x)) =
    torusPairing q ((contractFastChildren 1 z
      (fun i => secondPlacedChildWords a w z (c i) (p i) (Fin.cases 0 x i))).symbol d q.color) from
      congrArg (fun W : TreeWords => torusPairing q (W.symbol d q.color))
        (secondBranchWords_eq_contract a w z c p x)]

end TiltedIsing.Impl.Reference.GMT17Printed
