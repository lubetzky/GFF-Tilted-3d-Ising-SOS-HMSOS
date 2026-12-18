-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRecursiveModeGraphs

/-! # Boundary assignments of the ordered Wick shapes

A diagonal pairing identifies two endpoint labels. Once the retained
labels are fixed, its assignment fibre can be indexed by one label
per contracted line and the uniquely determined boundary data of each
child. This is a reindexing of the signed finite sum in GMT20
Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG

/-- Prescribe a common label for both ends of every diagonal line and
the given labels for the retained slots. The result is expressed in
the original slot ordering of the child words. -/
@[expose] noncomputable def wickPairedSlotLabels {N : ℕ} {P : Type*}
    {colour : Fin N → Bool} (E : BalancedWickChoice colour)
    (σ : ModePairings E) (line : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack) → P)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P) :
    Fin N → P :=
  let role := firstTreeChoiceRole colour E.val
  (Fin.addCases (Fin.addCases (line ∘ σ.symm) line) ext) ∘
    (firstTreeBalancedRoleEnum role E.property).symm

private theorem wickPairedSlotLabels_black {N : ℕ} {P : Type*}
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (line : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack) → P)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P) (j : _) :
    wickPairedSlotLabels E σ line ext (firstTreeRoleBlackSlot _ E.property j) = line (σ.symm j) := by
  simp only [wickPairedSlotLabels, firstTreeRoleBlackSlot, Function.comp_apply,
    Equiv.symm_apply_apply, Fin.addCases_left]

private theorem wickPairedSlotLabels_white {N : ℕ} {P : Type*}
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (line : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack) → P)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P) (j : _) :
    wickPairedSlotLabels E σ line ext (firstTreeRoleWhiteSlot _ E.property j) = line j := by
  simp only [wickPairedSlotLabels, firstTreeRoleWhiteSlot, Function.comp_apply,
    Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]

private theorem wickPairedSlotLabels_external {N : ℕ} {P : Type*}
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (line : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack) → P)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P) (j : _) :
    wickPairedSlotLabels E σ line ext (firstTreeRoleExternalSlot _ E.property j) = ext j := by
  simp only [wickPairedSlotLabels, firstTreeRoleExternalSlot, Function.comp_apply,
    Equiv.symm_apply_apply, Fin.addCases_right]

/-- With fixed external labels, the diagonal endpoint equations
are equivalent to the original slot labels being reconstructed from
the white line labels. This equivalence keeps the assigned child
configuration, so it preserves any signed weight on that configuration. -/
private noncomputable def wickDiagonalAssignmentEquiv {N : ℕ} {P A : Type*}
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (labels : A → Fin N → P)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P) :
    let role := firstTreeChoiceRole colour E.val
    let B := firstTreeRoleBlackSlot role E.property
    let W := firstTreeRoleWhiteSlot role E.property
    let S := firstTreeRoleExternalSlot role E.property
    {a : A // (∀ i, labels a (B (σ i)) = labels a (W i)) ∧ (∀ j, labels a (S j) = ext j)} ≃
      Σ p : Fin (firstTreeRoleCount role .fastBlack) → P,
        {a : A // labels a = wickPairedSlotLabels E σ p ext} := by
  intro role B W S
  refine
    { toFun := fun a => ⟨labels a.val ∘ W,⟨a.val,?_⟩⟩
      invFun := fun x => ⟨x.2.val,?_⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := ?_ }
  · funext j
    let e := firstTreeBalancedRoleEnum role E.property
    obtain ⟨i,rfl⟩ := e.surjective j
    refine Fin.addCases (motive := fun i => labels a.val (e i) =
      wickPairedSlotLabels E σ (labels a.val ∘ W) ext (e i)) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive := fun i => labels a.val (e (Fin.castAdd _ i)) =
        wickPairedSlotLabels E σ (labels a.val ∘ W) ext (e (Fin.castAdd _ i))) ?_ ?_ i
      · intro k
        change labels a.val (B k) = wickPairedSlotLabels E σ _ ext (B k)
        rw [wickPairedSlotLabels_black]
        simpa only [Equiv.apply_symm_apply, Function.comp_apply] using a.property.1 (σ.symm k)
      · intro k
        change labels a.val (W k) = wickPairedSlotLabels E σ _ ext (W k)
        rw [wickPairedSlotLabels_white]
        rfl
    · intro k
      change labels a.val (S k) = wickPairedSlotLabels E σ _ ext (S k)
      rw [wickPairedSlotLabels_external]
      exact a.property.2 k
  · constructor
    · intro i
      rw [x.2.property, wickPairedSlotLabels_black, wickPairedSlotLabels_white, Equiv.symm_apply_apply]
    · intro j
      rw [x.2.property, wickPairedSlotLabels_external]
  · intro x
    have h : labels x.2.val ∘ W = x.1 := by
      funext i
      change labels x.2.val (W i) = x.1 i
      rw [x.2.property, wickPairedSlotLabels_white]
    refine Sigma.ext h (Subtype.heq_iff_coe_eq ?_ |>.mpr rfl)
    intro a
    change labels a = wickPairedSlotLabels E σ (labels x.2.val ∘ W) ext ↔
      labels a = wickPairedSlotLabels E σ x.1 ext
    rw [h]

open Classical in
/-- Sum the coefficients of one shape at the prescribed retained modes. -/
@[expose] noncomputable def OrderedModeExpansion.boundaryWeight {D : ℝ → ℕ}
    (G : OrderedModeExpansion D) (L : ℝ) (a : G.Shape)
    (ext : Fin (G.valence a) → Fin (D L)) : ℂ :=
  ∑ m : {m : G.Assignment L a // ∀ j, genSite (G.label L a m j) = ext j}, G.weight L a m.val

open Classical in
private theorem wickDiagonalAssignment_sum {N : ℕ} {P A : Type*} [Fintype A] [Fintype P] [DecidableEq P]
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (labels : A → Fin N → P) (w : A → ℂ)
    (g : P → ℂ) (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P) :
    let role := firstTreeChoiceRole colour E.val
    let B := firstTreeRoleBlackSlot role E.property
    let Q := firstTreeRoleWhiteSlot role E.property
    let S := firstTreeRoleExternalSlot role E.property
    (∑ m : {m : A // ∀ j, labels m (S j) = ext j},
      if ∀ i, labels m.val (B (σ i)) = labels m.val (Q i) then
        w m.val * ∏ i, g (labels m.val (Q i)) else 0) =
      ∑ p : Fin (firstTreeRoleCount role .fastBlack) → P,
        ∑ m : {m : A // labels m = wickPairedSlotLabels E σ p ext}, w m.val * ∏ i, g (p i) := by
  intro role B Q S
  let pair (m : A) := ∀ i, labels m (B (σ i)) = labels m (Q i)
  let boundary (m : A) := ∀ j, labels m (S j) = ext j
  change (∑ m : {m : A // boundary m}, if pair m.val then w m.val * ∏ i, g (labels m.val (Q i)) else 0) = _
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
  let e : ↥((Finset.univ : Finset {m : A // boundary m}).filter (fun m => pair m.val)) ≃
      {m : A // pair m ∧ boundary m} :=
    { toFun := fun m => ⟨m.val.val, (Finset.mem_filter.mp m.property).2, m.val.property⟩
      invFun := fun m => ⟨⟨m.val,m.property.2⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,m.property.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (e.trans (wickDiagonalAssignmentEquiv E σ labels ext)) _ _
    (fun _ => rfl)

open Classical in
private theorem wickDiagonalAssignment_sum_of_connected {N : ℕ} {P A : Type*}
    [Fintype A] [Fintype P] [DecidableEq P] {colour : Fin N → Bool}
    (E : BalancedWickChoice colour) (σ : ModePairings E)
    (labels : A → Fin N → P) (w : A → ℂ)
    (g : P → ℂ) (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P)
    (connected : Prop) :
    let role := firstTreeChoiceRole colour E.val
    let B := firstTreeRoleBlackSlot role E.property
    let Q := firstTreeRoleWhiteSlot role E.property
    let S := firstTreeRoleExternalSlot role E.property
    (∑ m : {m : A // ∀ j, labels m (S j) = ext j},
      if connected then
        if ∀ i, labels m.val (B (σ i)) = labels m.val (Q i) then
          w m.val * ∏ i, g (labels m.val (Q i)) else 0
      else 0) =
      if connected then ∑ p : Fin (firstTreeRoleCount role .fastBlack) → P,
        ∑ m : {m : A // labels m = wickPairedSlotLabels E σ p ext}, w m.val * ∏ i, g (p i)
      else 0 := by
  intro role B Q S
  by_cases hc : connected
  · simp only [ite_eq_left hc]
    exact wickDiagonalAssignment_sum E σ labels w g ext
  · simp only [ite_eq_right hc, Finset.sum_const_zero]

open Classical in
/-- Keep the paired endpoint equations and the prescribed external
labels in the coefficient of a connected Wick shape. -/
@[expose] noncomputable def wickBoundaryCoefficient {N : ℕ} {P A : Type*} [Fintype A] [DecidableEq P]
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (labels : A → Fin N → P) (w : A → ℂ)
    (g : P → ℂ) (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P)
    (connected : Prop) : ℂ :=
  let role := firstTreeChoiceRole colour E.val
  let S := firstTreeRoleExternalSlot role E.property
  ∑ m : {m : A // ∀ j, labels m (S j) = ext j},
    wickPairedAssignmentWeight E σ (labels m.val) (w m.val) g connected

open Classical in
/-- The actual boundary weight of a shell shape is its diagonal Wick
coefficient at the prescribed external modes. -/
theorem OrderedModeExpansion.boundaryWeight_shell_eq_wickBoundaryCoefficient {D : ℝ → ℕ}
    (W : ℕ → OrderedModeExpansion D) (g : (L : ℝ) → Fin (D L) → ℂ)
    (n : ℕ) (L : ℝ) (j : ModeOrderTuple n) (a : ModeChildShapes W j.val)
    (E : BalancedWickChoice (modeChildColour W j.val a)) (σ : ModePairings E) :
    let G := OrderedModeExpansion.shell W g n
    let u := j.val
    let role := firstTreeChoiceRole (modeChildColour W u a) E.val
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u a)) E
    let M := (i : Fin (u.1+1)) → (W (u.2 i)).Assignment L (a i)
    let lbl (m : M) k :=
      let y := modeOwner W u a k
      genSite ((W (u.2 y.1)).label L (a y.1) (m y.1) y.2)
    let pre (m : M) :=
      (((u.1+1).factorial : ℂ)⁻¹ * ∏ i, (W (u.2 i)).weight L (a i) (m i)) *
        f.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ)
    ∀ ext : Fin (firstTreeRoleCount role .external) → Fin (D L),
      G.boundaryWeight L ⟨j,a,E,σ⟩ ext =
        @wickBoundaryCoefficient _ (Fin (D L)) M (G.finiteAssignment L ⟨j,a,E,σ⟩) inferInstance
          _ E σ lbl pre (g L) ext
          ((diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤) := by
  intro G u role f M lbl pre ext
  unfold OrderedModeExpansion.boundaryWeight wickBoundaryCoefficient
  dsimp only [G, OrderedModeExpansion.shell, M, u, lbl, role, f, pre, Function.comp_apply]
  rfl

private theorem sum_prod_orderedChildBoundary {r : ℕ} {d : Fin r → ℕ}
    {A : Fin r → Type} [∀ i, Fintype (A i)] {B : Type} [DecidableEq B]
    (lbl : (i : Fin r) → A i → Fin (d i) → B) (w : (i : Fin r) → A i → ℂ)
    (v : Fin (∑ i, d i) → B) :
    (∑ a : {a : (i : Fin r) → A i // ∀ j, let o := (finSigmaFinEquiv (n := d)).symm j
      lbl o.1 (a o.1) o.2 = v j}, ∏ i, w i (a.val i)) =
      ∏ i, ∑ a : {a : A i // ∀ j, lbl i a j = v (finSigmaFinEquiv ⟨i,j⟩)}, w i a.val := by
  classical
  let e := finSigmaFinEquiv (n := d)
  let S := {a : (i : Fin r) → A i // ∀ j, let o := e.symm j; lbl o.1 (a o.1) o.2 = v j}
  let T (i : Fin r) := {a : A i // ∀ j, lbl i a j = v (e ⟨i,j⟩)}
  let q : S ≃ ((i : Fin r) → T i) :=
    { toFun := fun a i => ⟨a.val i, by
        intro j
        let t : Σ i : Fin r, Fin (d i) := ⟨i,j⟩
        have h := a.property (e t)
        change (let o := e.symm (e t); lbl o.1 (a.val o.1) o.2) = v (e t) at h
        rw [e.symm_apply_apply t] at h
        exact h⟩
      invFun := fun a => ⟨fun i => (a i).val, fun j => by
        let o := e.symm j
        change lbl o.1 (a o.1).val o.2 = v j
        exact ((a o.1).property o.2).trans (congrArg v (e.apply_symm_apply j))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv q _ _ (fun _ => rfl)

open Classical in
/-- A Wick coefficient with ordered children is a sum over the
diagonal lines, with one scalar boundary sum for each child. -/
theorem wickBoundaryCoefficient_eq_prod_children {r : ℕ} {d : Fin r → ℕ}
    {A : Fin r → Type} [∀ i, Fintype (A i)] {P : Type} [Fintype P] [DecidableEq P]
    {colour : Fin (∑ i, d i) → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (lbl : (i : Fin r) → A i → Fin (d i) → P) (w : (i : Fin r) → A i → ℂ)
    (g : P → ℂ) (c : ℂ)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P)
    (connected : Prop) :
    let role := firstTreeChoiceRole colour E.val
    let labels (m : (i : Fin r) → A i) k :=
      let o := (finSigmaFinEquiv (n := d)).symm k
      lbl o.1 (m o.1) o.2
    wickBoundaryCoefficient E σ labels (fun m => c * ∏ i, w i (m i)) g ext connected =
      if connected then ∑ p : Fin (firstTreeRoleCount role .fastBlack) → P,
        let x := wickPairedSlotLabels E σ p ext
        (c * ∏ i, g (p i)) *
          ∏ i, ∑ m : {m : A i // ∀ j, lbl i m j = x (finSigmaFinEquiv ⟨i,j⟩)}, w i m.val
      else 0 := by
  intro role labels
  unfold wickBoundaryCoefficient wickPairedAssignmentWeight
  dsimp only [Function.comp_apply]
  rw [wickDiagonalAssignment_sum_of_connected E σ labels (fun m => c * ∏ i, w i (m i)) g ext connected]
  split_ifs <;> try rfl
  apply Finset.sum_congr rfl
  intro p _
  let x := wickPairedSlotLabels E σ p ext
  let S := {m : (i : Fin r) → A i // labels m = x}
  let T := {m : (i : Fin r) → A i // ∀ j, (labels m) j = x j}
  let e : S ≃ T :=
    { toFun := fun m => ⟨m.val,congrFun m.property⟩
      invFun := fun m => ⟨m.val,funext m.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let scale := c * ∏ i, g (p i)
  calc
    _ = ∑ m : T, scale * ∏ i, w i (m.val i) := by
      apply Fintype.sum_equiv e
      intro m
      change c * (∏ i, w i (m.val i)) * (∏ i, g (p i)) = scale * ∏ i, w i (m.val i)
      rw [mul_right_comm]
    _ = _ := by
      rw [← Finset.mul_sum]
      rw [sum_prod_orderedChildBoundary lbl w x]

end TiltedIsing.Impl.Reference.SiteCluster
