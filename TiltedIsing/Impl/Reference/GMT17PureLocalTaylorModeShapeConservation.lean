-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeBoundaryReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLineRouting
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeBoundary
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeProjection
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalBetaEstimate
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWickVertexParity
import Mathlib.Tactic

/-! # Momentum conservation of signed mode shapes

The signed shape weights of the prescribed mode recursion conserve
momentum assignment by assignment. The child-boundary factorization
therefore keeps the vertex equations required to route the finite
sums of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG

/-- Give the two field colours opposite momentum signs. -/
@[expose] def orientedMomentum {A : Type*} [AddCommGroup A] (black : Bool) (p : A) : A :=
  if black then -p else p

/-- A nonzero ordered assignment has zero total signed boundary momentum. -/
@[expose] def OrderedModeExpansion.Conserves {D : ℝ → ℕ} {A : Type*} [AddCommGroup A]
    (G : OrderedModeExpansion D) (p : (L : ℝ) → Fin (D L) → A) : Prop :=
  ∀ L a m, G.weight L a m ≠ 0 →
    ∑ j, orientedMomentum (G.colour a j) (p L (genSite (G.label L a m j))) = 0

private theorem black_of_role {N : ℕ} {colour : Fin N → Bool}
    (E : BalancedWickChoice colour) {j : Fin N}
    (h : firstTreeChoiceRole colour E.val j = .fastBlack) : colour j = true := by
  unfold firstTreeChoiceRole at h
  split at h
  · split at h <;> simp_all
  · cases h

private theorem white_of_role {N : ℕ} {colour : Fin N → Bool}
    (E : BalancedWickChoice colour) {j : Fin N}
    (h : firstTreeChoiceRole colour E.val j = .fastWhite) : colour j = false := by
  unfold firstTreeChoiceRole at h
  split at h
  · split at h <;> simp_all
  · cases h

private theorem sum_orientedMomenta_external {N : ℕ} {A : Type*} [AddCommGroup A]
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E) (p : Fin N → A)
    (hpair : ∀ i, p (firstTreeRoleBlackSlot _ E.property (σ i)) =
      p (firstTreeRoleWhiteSlot _ E.property i)) :
    (∑ j, orientedMomentum (colour j) (p j)) =
      ∑ i, orientedMomentum (colour (firstTreeRoleExternalSlot _ E.property i))
        (p (firstTreeRoleExternalSlot _ E.property i)) := by
  let role := firstTreeChoiceRole colour E.val
  let F j := orientedMomentum (colour j) (p j)
  let e := firstTreeBalancedRoleEnum role E.property
  change ∑ j, F j = _
  rw [← Fintype.sum_equiv e (F ∘ e) F (fun _ => rfl), Fin.sum_univ_add, Fin.sum_univ_add]
  change (∑ i, F (firstTreeRoleBlackSlot role E.property i)) +
    (∑ i, F (firstTreeRoleWhiteSlot role E.property i)) +
    (∑ i, F (firstTreeRoleExternalSlot role E.property i)) = _
  have hb i := black_of_role E (firstTreeRoleBlackSlot_role role E.property i)
  have hw i := white_of_role E (firstTreeRoleWhiteSlot_role role E.property i)
  simp only [F, hb, hw, orientedMomentum, Bool.false_eq_true, ite_true, ite_false]
  rw [← Fintype.sum_equiv σ
    (fun i => -p (firstTreeRoleBlackSlot role E.property (σ i)))
    (fun i => -p (firstTreeRoleBlackSlot role E.property i)) (fun _ => rfl), Finset.sum_neg_distrib]
  have htotal : (∑ i, p (firstTreeRoleBlackSlot role E.property (σ i))) =
      ∑ i, p (firstTreeRoleWhiteSlot role E.property i) :=
    Finset.sum_congr rfl (fun i _ => hpair i)
  rw [htotal, neg_add_cancel, zero_add]

/-- A diagonal shell joins conserving words and preserves their
momentum constraint on the retained slots. -/
theorem OrderedModeExpansion.Conserves.shell {D : ℝ → ℕ} {A : Type*} [AddCommGroup A]
    {p : (L : ℝ) → Fin (D L) → A} (W : ℕ → OrderedModeExpansion D)
    (hW : ∀ n, (W n).Conserves p) (g : (L : ℝ) → Fin (D L) → ℂ) (n : ℕ) :
    (OrderedModeExpansion.shell W g n).Conserves p := by
  classical
  intro L s m hm
  rcases s with ⟨u,a,E,σ⟩
  let d := modeChildValence W u.val a
  let e := finSigmaFinEquiv (n := d)
  let lbl (j : Fin (∑ i, d i)) :=
    let y := e.symm j
    genSite ((W (u.val.2 y.1)).label L (a y.1) (m y.1) y.2)
  let role := firstTreeChoiceRole (modeChildColour W u.val a) E.val
  have hpair : ∀ i, lbl (firstTreeRoleBlackSlot role E.property (σ i)) =
      lbl (firstTreeRoleWhiteSlot role E.property i) := by
    dsimp only [OrderedModeExpansion.shell, wickPairedAssignmentWeight] at hm
    split at hm
    · split at hm
      · assumption
      · exact (hm rfl).elim
    · exact (hm rfl).elim
  have hchild (i : Fin (u.val.1+1)) : (W (u.val.2 i)).weight L (a i) (m i) ≠ 0 := by
    intro h
    have hz : ∏ j, (W (u.val.2 j)).weight L (a j) (m j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h
    apply hm
    dsimp only [OrderedModeExpansion.shell, wickPairedAssignmentWeight]
    split_ifs <;> simp only [hz, mul_zero, zero_mul]
  change (∑ j, orientedMomentum (modeChildColour W u.val a
    (firstTreeRoleExternalSlot role E.property j))
    (p L (lbl (firstTreeRoleExternalSlot role E.property j)))) = 0
  rw [← sum_orientedMomenta_external E σ (fun j => p L (lbl j))
    (fun i => congrArg (p L) (hpair i))]
  let F j := orientedMomentum (modeChildColour W u.val a j) (p L (lbl j))
  change ∑ j, F j = 0
  rw [← Fintype.sum_equiv e (fun x => F (e ⟨x.1,x.2⟩)) F (fun x => by cases x; rfl),
    Fintype.sum_sigma' (fun i j => F (e ⟨i,j⟩))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := hW (u.val.2 i) L (a i) (m i) (hchild i)
  convert hi using 1
  apply Finset.sum_congr rfl
  intro j _
  change (let y := e.symm (e ⟨i,j⟩); orientedMomentum ((W (u.val.2 y.1)).colour (a y.1) y.2)
    (p L (genSite ((W (u.val.2 y.1)).label L (a y.1) (m y.1) y.2)))) = _
  rw [e.symm_apply_apply]

/-- A boundary coefficient vanishes outside the shape's conserved
momentum sector. -/
theorem OrderedModeExpansion.Conserves.boundary {D : ℝ → ℕ} {A : Type*} [AddCommGroup A]
    {G : OrderedModeExpansion D} {p : (L : ℝ) → Fin (D L) → A} (hG : G.Conserves p)
    (L : ℝ) (a : G.Shape) (b : Fin (G.valence a) → Fin (D L))
    (h : G.boundaryWeight L a b ≠ 0) :
    ∑ j, orientedMomentum (G.colour a j) (p L (b j)) = 0 := by
  classical
  unfold OrderedModeExpansion.boundaryWeight at h
  by_contra hz
  apply h
  refine Finset.sum_eq_zero fun m _ => not_not.mp fun hm => hz ?_
  simpa only [m.property] using hG L a m.val hm

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference.GMT20Parameters

private theorem sum_wickPaired_charge {N : ℕ} {A V : Type*} [AddCommGroup A] [DecidableEq V]
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (line : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack) → A)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → A)
    (owner : Fin N → V) (v : V) :
    let role := firstTreeChoiceRole colour E.val
    let B := firstTreeRoleBlackSlot role E.property
    let Q := firstTreeRoleWhiteSlot role E.property
    let S := firstTreeRoleExternalSlot role E.property
    (∑ j, if owner j = v then
      orientedMomentum (colour j) (wickPairedSlotLabels E σ line ext j) else 0) =
      (∑ j, if owner (S j) = v then orientedMomentum (colour (S j)) (ext j) else 0) -
      wickLineDivergence (owner ∘ B) (owner ∘ Q) σ line v := by
  intro role B Q S
  let r := firstTreeBalancedRoleEnum role E.property
  let F j := if owner j = v then orientedMomentum (colour j) (wickPairedSlotLabels E σ line ext j) else 0
  change (∑ j, F j) = _
  rw [← Fintype.sum_equiv r (F ∘ r) F (fun _ => rfl), Fin.sum_univ_add, Fin.sum_univ_add]
  change (∑ j, F (B j)) + (∑ j, F (Q j)) + (∑ j, F (S j)) = _
  have hb j := black_of_role E (firstTreeRoleBlackSlot_role role E.property j)
  have hw j := white_of_role E (firstTreeRoleWhiteSlot_role role E.property j)
  have hB j : F (B j) = -(if owner (B j) = v then line (σ.symm j) else 0) := by
    dsimp only [F, B]
    rw [wickPairedSlotLabels_black, hb]
    split_ifs <;> simp [orientedMomentum]
  have hQ j : F (Q j) = if owner (Q j) = v then line j else 0 := by
    dsimp only [F, Q]
    rw [wickPairedSlotLabels_white, hw]
    simp [orientedMomentum]
  have hS j : F (S j) = if owner (S j) = v then orientedMomentum (colour (S j)) (ext j) else 0 := by
    dsimp only [F, S]
    rw [wickPairedSlotLabels_external]
  simp only [hB, hQ, hS, wickLineDivergence, Function.comp_apply, Finset.sum_sub_distrib]
  rw [← Fintype.sum_equiv σ
    (fun j => -(if owner (B (σ j)) = v then line (σ.symm (σ j)) else 0))
    (fun j => -(if owner (B j) = v then line (σ.symm j) else 0)) (fun _ => rfl)]
  simp only [Equiv.symm_apply_apply, Finset.sum_neg_distrib]
  abel

private theorem map_wickPairedSlotLabels {N : ℕ} {A P : Type*}
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (line : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack) → P)
    (ext : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) → P)
    (f : P → A) :
    ∀ j, f (wickPairedSlotLabels E σ line ext j) = wickPairedSlotLabels E σ (f ∘ line) (f ∘ ext) j := by
  intro j
  let e := firstTreeBalancedRoleEnum _ E.property
  obtain ⟨i,rfl⟩ := e.surjective j
  refine Fin.addCases (motive := fun i => f (wickPairedSlotLabels E σ line ext (e i)) =
    wickPairedSlotLabels E σ (f ∘ line) (f ∘ ext) (e i)) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive := fun i => f (wickPairedSlotLabels E σ line ext (e (Fin.castAdd _ i))) =
      wickPairedSlotLabels E σ (f ∘ line) (f ∘ ext) (e (Fin.castAdd _ i))) ?_ ?_ i
    · intro j
      change f (wickPairedSlotLabels E σ line ext (firstTreeRoleBlackSlot _ E.property j)) =
        wickPairedSlotLabels E σ (f ∘ line) (f ∘ ext) (firstTreeRoleBlackSlot _ E.property j)
      simp only [wickPairedSlotLabels_black, Function.comp_apply]
    · intro j
      change f (wickPairedSlotLabels E σ line ext (firstTreeRoleWhiteSlot _ E.property j)) =
        wickPairedSlotLabels E σ (f ∘ line) (f ∘ ext) (firstTreeRoleWhiteSlot _ E.property j)
      simp only [wickPairedSlotLabels_white, Function.comp_apply]
  · intro j
    change f (wickPairedSlotLabels E σ line ext (firstTreeRoleExternalSlot _ E.property j)) =
      wickPairedSlotLabels E σ (f ∘ line) (f ∘ ext) (firstTreeRoleExternalSlot _ E.property j)
    simp only [wickPairedSlotLabels_external, Function.comp_apply]

/-- A nonzero term of the child-boundary product obeys the vertex
equations on the same line and external labels as the Wick shape. -/
theorem OrderedModeExpansion.Conserves.vertexEquations {D : ℝ → ℕ}
    {A : Type*} [AddCommGroup A] {p : (L : ℝ) → Fin (D L) → A}
    (W : ℕ → OrderedModeExpansion D) (hW : ∀ n, (W n).Conserves p)
    (L : ℝ) (u : PositiveIncomingOrders) (a : ModeChildShapes W u)
    (E : BalancedWickChoice (modeChildColour W u a)) (σ : ModePairings E) :
    let role := firstTreeChoiceRole (modeChildColour W u a) E.val
    let B := firstTreeRoleBlackSlot role E.property
    let Q := firstTreeRoleWhiteSlot role E.property
    let S := firstTreeRoleExternalSlot role E.property
    let owner j := (modeOwner W u a j).1
    ∀ (line : Fin (firstTreeRoleCount role .fastBlack) → Fin (D L))
      (ext : Fin (firstTreeRoleCount role .external) → Fin (D L)),
      let x := wickPairedSlotLabels E σ line ext
      (∏ i, (W (u.2 i)).boundaryWeight L (a i) (fun j => x (finSigmaFinEquiv ⟨i,j⟩))) ≠ 0 →
      ∀ v, wickLineDivergence (owner ∘ B) (owner ∘ Q) σ (p L ∘ line) v =
        ∑ j, if owner (S j) = v then
          orientedMomentum (modeChildColour W u a (S j)) (p L (ext j)) else 0 := by
  classical
  intro role B Q S owner line ext x h v
  let d := modeChildValence W u a
  let e := finSigmaFinEquiv (n := d)
  let colour := modeChildColour W u a
  let F j := if owner j = v then orientedMomentum (colour j) (p L (x j)) else 0
  have hF (i : Fin (u.1+1)) : (∑ j : Fin (d i), F (e ⟨i,j⟩)) = 0 := by
    have hi : (W (u.2 i)).boundaryWeight L (a i) (fun j => x (e ⟨i,j⟩)) ≠ 0 :=
      fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    have hc := (hW (u.2 i)).boundary L (a i) (fun j => x (e ⟨i,j⟩)) hi
    have hf (j : Fin (d i)) :
        F (e ⟨i,j⟩) = if i = v then
          orientedMomentum ((W (u.2 i)).colour (a i) j) (p L (x (e ⟨i,j⟩))) else 0 := by
      change (let y := e.symm (e ⟨i,j⟩); if y.1 = v then
        orientedMomentum ((W (u.2 y.1)).colour (a y.1) y.2) (p L (x (e ⟨i,j⟩))) else 0) = _
      rw [e.symm_apply_apply]
    simp only [hf]
    by_cases hi' : i = v
    · simpa only [ite_eq_left hi'] using hc
    · simp only [ite_eq_right hi', Finset.sum_const_zero]
  have hz : ∑ j, F j = 0 := by
    rw [← Fintype.sum_equiv e (fun x => F (e ⟨x.1,x.2⟩)) F (fun x => by cases x; rfl),
      Fintype.sum_sigma' (fun i j => F (e ⟨i,j⟩))]
    exact Finset.sum_eq_zero fun i _ => hF i
  have hsum := sum_wickPaired_charge E σ (p L ∘ line) (p L ∘ ext) owner v
  simp only [Function.comp_apply, ← map_wickPairedSlotLabels E σ line ext (p L)] at hsum
  have hd : (∑ j, F j) =
      (∑ j, if owner (S j) = v then orientedMomentum (colour (S j)) (p L (ext j)) else 0) -
        wickLineDivergence (owner ∘ B) (owner ∘ Q) σ (p L ∘ line) v := hsum
  rw [hz] at hd
  exact (sub_eq_zero.mp hd.symm).symm

open Classical in
/-- The child-boundary sum can be restricted to vertex-conserving
line assignments with its signed covariance weight unchanged. -/
theorem OrderedModeExpansion.Conserves.sum_childBoundary_eq_sum_vertexEquations
    {D : ℝ → ℕ} {A : Type*} [AddCommGroup A] {p : (L : ℝ) → Fin (D L) → A}
    (W : ℕ → OrderedModeExpansion D) (hW : ∀ n, (W n).Conserves p)
    (L : ℝ) (u : PositiveIncomingOrders) (a : ModeChildShapes W u)
    (E : BalancedWickChoice (modeChildColour W u a)) (σ : ModePairings E) :
    let role := firstTreeChoiceRole (modeChildColour W u a) E.val
    let B := firstTreeRoleBlackSlot role E.property
    let Q := firstTreeRoleWhiteSlot role E.property
    let S := firstTreeRoleExternalSlot role E.property
    let owner i := (modeOwner W u a i).1
    ∀ (ext : Fin (firstTreeRoleCount role .external) → Fin (D L))
      (w : (Fin (firstTreeRoleCount role .fastBlack) → Fin (D L)) → ℂ),
      let F line := w line * ∏ i, (W (u.2 i)).boundaryWeight L (a i)
        (fun k => wickPairedSlotLabels E σ line ext (finSigmaFinEquiv ⟨i,k⟩))
      (∑ line, F line) = ∑ line, if ∀ v,
        wickLineDivergence (owner ∘ B) (owner ∘ Q) σ (p L ∘ line) v =
          ∑ k, if owner (S k) = v then
            orientedMomentum (modeChildColour W u a (S k)) (p L (ext k)) else 0
        then F line else 0 := by
  intro role B Q S owner ext w F
  apply Finset.sum_congr rfl
  intro line _
  split_ifs with h
  · rfl
  · have hz : (∏ i, (W (u.2 i)).boundaryWeight L (a i)
          (fun k => wickPairedSlotLabels E σ line ext (finSigmaFinEquiv ⟨i,k⟩))) = 0 := by
        by_contra hp
        exact h (OrderedModeExpansion.Conserves.vertexEquations W hW L u a E σ line ext hp)
    simp only [F, hz, mul_zero]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The doubled momentum label before multiplying by `π / L`. -/
@[expose] noncomputable def doubledModeMomentum (c0 L : ℝ) (j : Fin (irDim c0 L)) : ℤ × ℤ :=
  let n := ((irEquiv c0 L).symm j).1.val
  (2 * n.1 + 1, 2 * n.2 + 1)

private theorem genSite_modeLabel {d : ℕ} (b : Bool) (j : Fin d) :
    genSite (modeLabel b j) = j := by
  apply Fin.ext
  have h : ¬ d + j.val < d := by omega
  cases b <;> simp [modeLabel, genSite, j.isLt, h]

private theorem doubledModeMomentum_irEquiv (c0 L : ℝ)
    (m : irModes c0 L) (w : ℤˣ) :
    doubledModeMomentum c0 L (irEquiv c0 L (m,w)) = (2*m.val.1+1, 2*m.val.2+1) := by
  simp only [doubledModeMomentum, Equiv.symm_apply_apply]

private theorem quarticModeExpansion_conserves (c0 : ℝ) (c : ℝ → ℂ) :
    (quarticModeExpansion c0 c).Conserves (doubledModeMomentum c0) := by
  intro L a m hm
  have h : m.2.2.2.val = m.1.val - m.2.1.val + m.2.2.1.val := by
    by_contra hz
    exact hm (ite_eq_right hz)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (∑ j : Fin 4, orientedMomentum (![false,true,false,true] j)
    (doubledModeMomentum c0 L (genSite (modeLabel (![false,true,false,true] j) (irEquiv c0 L
      (![m.1,m.2.1,m.2.2.1,m.2.2.2] j, ![1,1,-1,-1] j)))))) = 0
  rw [Fin.sum_univ_four]
  simp only [genSite_modeLabel]
  let p (m : irModes c0 L) (w : ℤˣ) := doubledModeMomentum c0 L (irEquiv c0 L (m,w))
  change p m.1 1 + (-p m.2.1 1) + p m.2.2.1 (-1) + (-p m.2.2.2 (-1)) = 0
  simp only [p, doubledModeMomentum_irEquiv]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢ <;> omega

private theorem quadraticModeExpansion_conserves (c0 : ℝ) (c : ℝ → ℂ) (r : ℝ → LocalValues) :
    (quadraticModeExpansion c0 c r).Conserves (doubledModeMomentum c0) := by
  intro L a m _
  change (∑ j : Fin 2, orientedMomentum (![false,true] j)
    (doubledModeMomentum c0 L (genSite (modeLabel (![false,true] j) (irEquiv c0 L (m,a)))))) = 0
  rw [Fin.sum_univ_two]
  simp only [genSite_modeLabel]
  let p := doubledModeMomentum c0 L (irEquiv c0 L (m,a))
  change p + -p = 0
  exact add_neg_cancel p

/-- Each nonzero assignment of the actual normalized restart
conserves doubled momentum at its boundary, including assignments
with repeated retained labels. -/
theorem taylorModeInputExpansion_conserves (P : GMT20Parameters)
    (c0 t : ℝ) (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ) :
    (P.taylorModeInputExpansion c0 t z r k n).Conserves (doubledModeMomentum c0) := by
  have hbare (n : ℕ) :
      (if n = 0 then quarticModeExpansion c0 (fun _ => (t : ℂ)) else .zero _ :
        OrderedModeExpansion (irDim c0)).Conserves (doubledModeMomentum c0) := by
    split_ifs
    · exact quarticModeExpansion_conserves _ _
    · intro L a
      exact Empty.elim a
  induction k generalizing n with
  | zero =>
    rw [taylorModeInputExpansion]
    exact hbare n
  | succ k ih =>
    rw [taylorModeInputExpansion]
    let u L := (1+z L (k+1))⁻¹
    let G := OrderedModeExpansion.shell (P.taylorModeInputExpansion c0 t z r k)
      (fun L => P.shellCovariance c0 L k (z L k)) (n+1)
    have hG : G.Conserves (doubledModeMomentum c0) := OrderedModeExpansion.Conserves.shell _ ih _ _
    have hR : (G.reweight (fun L d => if d = 0 then 0 else (u L)^(d/2))).Conserves
        (doubledModeMomentum c0) := by
      intro L a m hm
      exact hG L a m (right_ne_zero_of_mul hm)
    intro L a m hm
    rcases a with ⟨j,a⟩
    fin_cases j
    · exact hR L a m hm
    · exact quadraticModeExpansion_conserves _ _ _ L a m hm
    · exact quarticModeExpansion_conserves _ _ L a m hm
    · exact hbare n L a m hm

/-- The mode indices in the four centered two-point samples, in both
chiralities. The quartic test only uses the first of these corners. -/
@[expose] noncomputable def taylorReadoutCornerSites (c0 L : ℝ) : Finset (Fin (irDim c0 L)) :=
  Finset.univ.filter fun j => ((irEquiv c0 L).symm j).1.val ∈
    ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ))

open TiltedIsing.Impl.RG in
private theorem readout_orderedModeWord_eq_zero_of_noncorner
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) (i : LocalValuesComponent)
    {d : ℕ} (colour : Fin d → Bool) (p : Fin d → Fin (irDim c0 L))
    (j : Fin d) (hj : p j ∉ taylorReadoutCornerSites c0 L) :
    i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
      (ExteriorAlgebra.ιMulti ℂ d (fun k => Pi.single (modeLabel (colour k) (p k)) 1)))) = 0 := by
  let S := taylorReadoutCornerSites c0 L
  let X : Algebra (irDim c0 L) := ExteriorAlgebra.ιMulti ℂ d
    (fun k => Pi.single (modeLabel (colour k) (p k)) 1)
  have hS (n : ℤ × ℤ) (hn : n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ))) :
      ∃ hm : n ∈ irModes c0 L, ∀ w, irEquiv c0 L (⟨n, hm⟩, w) ∈ S := by
    obtain ⟨hm,_⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL k hsize n hn
    refine ⟨hm, fun w => ?_⟩
    simp only [S, taylorReadoutCornerSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply]
    exact hn
  have hX : restrictSiteModes S X = 0 := by
    rw [show X = ExteriorAlgebra.ιMulti ℂ d (fun k => Pi.single (modeLabel (colour k) (p k)) (1 : ℂ)) from rfl,
      restrictSiteModes, ExteriorAlgebra.map_apply_ιMulti]
    apply (ExteriorAlgebra.ιMulti ℂ d).map_coord_zero j
    simp only [Function.comp_apply]
    rw [← fastVector_eq (modeLabel (colour j) (p j)), genBlack_modeLabel, genSite_modeLabel]
    simp only [apply_ite, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white]
    have hmask (l : Fin (irDim c0 L)) : modeMask S (p j) l = 0 := by
      simp [modeMask, show p j ∉ S from hj]
    simp only [hmask, zero_smul, Finset.sum_const_zero, ite_self]
  change i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L) X)) = 0
  rw [← finiteLocalValues_projectPureLocalModes c0 S _ hS,
    projectPureLocalModes_embedSplitModes, hX, map_zero, finiteLocalValues_zero']
  cases i <;> rfl

/-- A conserving ordered expansion contributes only corner-supported
boundary assignments satisfying momentum conservation. -/
theorem finiteLocalValues_modeExpansion_eq_conservingBoundaryReadout
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (G : OrderedModeExpansion (irDim c0)) (hG : G.Conserves (doubledModeMomentum c0))
    (i : LocalValuesComponent) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L) (G.eval L))) =
      ∑ a : G.Shape, ∑ p ∈ (Finset.univ : Finset (Fin (G.valence a) → Fin (irDim c0 L))).filter
          (fun p => (∀ j, p j ∈ taylorReadoutCornerSites c0 L) ∧
            (∑ j, orientedMomentum (G.colour a j) (doubledModeMomentum c0 L (p j))) = 0),
        G.boundaryWeight L a p *
          i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
            (ExteriorAlgebra.ιMulti ℂ (G.valence a)
              (fun j => Pi.single (modeLabel (G.colour a j) (p j)) 1)))) := by
  classical
  rw [finiteLocalValues_modeExpansion_eq_boundaryReadout]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · rfl
  · by_cases hcorners : ∀ j, p j ∈ taylorReadoutCornerSites c0 L
    · have h : G.boundaryWeight L a p = 0 := by
        by_contra h
        exact hp ⟨hcorners, hG.boundary L a p h⟩
      rw [h, zero_mul]
    · obtain ⟨j, hj⟩ := not_forall.mp hcorners
      rw [readout_orderedModeWord_eq_zero_of_noncorner c0 hc hL k hsize i (G.colour a) p j hj,
        mul_zero]

/-- The fixed-order shell readout sums only conserving boundary
assignments in the four-corner mode set, with the original signed coefficient in every fibre. -/
theorem finiteLocalValues_taylorUnaveragedModeShellOrder_eq_conservingBoundaryReadout
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ)
    (i : LocalValuesComponent) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    let G := P.taylorModeShellExpansion c0 t z r k n
    i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L (z L) (r L) k n)) =
      ∑ a : G.Shape, ∑ p ∈ (Finset.univ : Finset (Fin (G.valence a) → Fin (irDim c0 L))).filter
          (fun p => (∀ j, p j ∈ taylorReadoutCornerSites c0 L) ∧
            (∑ j, orientedMomentum (G.colour a j) (doubledModeMomentum c0 L (p j))) = 0),
        G.boundaryWeight L a p *
          i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
            (ExteriorAlgebra.ιMulti ℂ (G.valence a)
              (fun j => Pi.single (modeLabel (G.colour a j) (p j)) 1)))) := by
  classical
  intro G
  have hG : G.Conserves (doubledModeMomentum c0) :=
    OrderedModeExpansion.Conserves.shell _ (P.taylorModeInputExpansion_conserves c0 t z r k) _ _
  rw [P.finiteLocalValues_taylorUnaveragedModeShellOrder_eq_boundaryReadout c0 t hc hL z r k n i hsize]
  have he := finiteLocalValues_modeExpansion_eq_conservingBoundaryReadout c0 hc hL k G hG i hsize
  rw [finiteLocalValues_modeExpansion_eq_boundaryReadout] at he
  exact he

/-- The four antiperiodic corners with their chirality. This indexing
type is independent of the period and the shell. -/
abbrev TaylorReadoutCorner :=
  ↥({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)) × ℤˣ

/-- Embed the fixed set of corners in the modes of any admissible volume. -/
@[expose] noncomputable def taylorReadoutCornerEquiv
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    TaylorReadoutCorner ≃ taylorReadoutCornerSites c0 L := by
  let hm (x : TaylorReadoutCorner) : x.1.val ∈ irModes c0 L := by
    obtain ⟨h,_⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL k hsize x.1.val x.1.property
    exact h
  let e := irEquiv c0 L
  refine
    { toFun := fun x => ⟨e (⟨x.1.val, hm x⟩, x.2), ?_⟩
      invFun := fun x => (⟨(e.symm x.val).1.val, (Finset.mem_filter.mp x.property).2⟩, (e.symm x.val).2)
      left_inv := ?_
      right_inv := ?_ }
  · simp only [taylorReadoutCornerSites, Finset.mem_filter, Finset.mem_univ, true_and, e,
      Equiv.symm_apply_apply]
    exact x.1.property
  · intro x
    apply Prod.ext
    · apply Subtype.ext
      change (e.symm (e (⟨x.1.val, hm x⟩, x.2))).1.val = x.1.val
      rw [Equiv.symm_apply_apply]
    · change (e.symm (e (⟨x.1.val, hm x⟩, x.2))).2 = x.2
      rw [Equiv.symm_apply_apply]
  · intro x
    apply Subtype.ext
    exact e.apply_symm_apply x.val

private theorem sum_cornerSiteWords_eq_sum_fixedCorners
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) {d : ℕ} {F : (Fin d → Fin (irDim c0 L)) → ℂ} :
    (∑ p ∈ (Finset.univ : Finset (Fin d → Fin (irDim c0 L))).filter
      (fun p => ∀ j, p j ∈ taylorReadoutCornerSites c0 L), F p) =
        ∑ p : Fin d → TaylorReadoutCorner, F (fun j => (taylorReadoutCornerEquiv c0 hc hL k hsize (p j)).val) := by
  classical
  let M := (Finset.univ : Finset (Fin d → Fin (irDim c0 L))).filter
    (fun p => ∀ j, p j ∈ taylorReadoutCornerSites c0 L)
  let e : M ≃ (Fin d → taylorReadoutCornerSites c0 L) :=
    { toFun := fun p j => ⟨p.val j, (Finset.mem_filter.mp p.property).2 j⟩
      invFun := fun p => ⟨fun j => (p j).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (p j).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let q := Equiv.piCongrRight (fun _ : Fin d => taylorReadoutCornerEquiv c0 hc hL k hsize)
  change ∑ p ∈ M, F p = _
  rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv (q.trans e.symm).symm _ _ (fun p => by
    change F p.val = F ((q.trans e.symm) ((q.trans e.symm).symm p)).val
    rw [Equiv.apply_symm_apply])

open Classical in
/-- The boundary sum of the actual fixed-order test has a set of
ordered corner words independent of the volume. The exact conserving
sector and the signed exterior tests are retained. -/
theorem finiteLocalValues_taylorUnaveragedModeShellOrder_eq_fixedCornerReadout
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ)
    (i : LocalValuesComponent) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    let G := P.taylorModeShellExpansion c0 t z r k n
    i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L (z L) (r L) k n)) =
      ∑ a : G.Shape, ∑ c : Fin (G.valence a) → TaylorReadoutCorner,
        let p j := (taylorReadoutCornerEquiv c0 hc hL k hsize (c j)).val
        if (∑ j, orientedMomentum (G.colour a j) (doubledModeMomentum c0 L (p j))) = 0 then
          G.boundaryWeight L a p *
            i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
              (ExteriorAlgebra.ιMulti ℂ (G.valence a)
                (fun j => Pi.single (modeLabel (G.colour a j) (p j)) 1))))
        else 0 := by
  intro G
  rw [P.finiteLocalValues_taylorUnaveragedModeShellOrder_eq_conservingBoundaryReadout c0 t hc hL z r k n i hsize]
  change (∑ a : G.Shape, _) = ∑ a : G.Shape, _
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.filter_filter, Finset.sum_filter]
  exact sum_cornerSiteWords_eq_sum_fixedCorners c0 hc hL k hsize

private theorem orientedDoubledModeMomentum_odd (c0 L : ℝ) (b : Bool)
    (j : Fin (irDim c0 L)) :
    Odd (orientedMomentum b (doubledModeMomentum c0 L j)).1 ∧
      Odd (orientedMomentum b (doubledModeMomentum c0 L j)).2 := by
  let m := ((irEquiv c0 L).symm j).1.val
  have h₁ : Odd (2*m.1+1) := ⟨m.1, rfl⟩
  have h₂ : Odd (2*m.2+1) := ⟨m.2, rfl⟩
  cases b
  · exact ⟨h₁,h₂⟩
  · exact ⟨h₁.neg,h₂.neg⟩

open TiltedIsing.Impl.RG in
/-- The connected shell shape chooses its independent loop slots once.
Every conserving boundary word at every volume gives a unique
antiperiodic extension of the free doubled loop labels. -/
theorem exists_shellShape_routing {c0 : ℝ} (W : ℕ → OrderedModeExpansion (irDim c0))
    (u : PositiveIncomingOrders) (a : ModeChildShapes W u)
    (E : BalancedWickChoice (modeChildColour W u a)) (σ : ModePairings E)
    (root : Fin (u.1+1)) :
    let colour := modeChildColour W u a
    let role := firstTreeChoiceRole colour E.val
    let q := firstTreeRoleCount role .fastBlack
    let d := firstTreeRoleCount role .external
    let S := firstTreeRoleExternalSlot role E.property
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u a)) E
    let B := f.blackVertex
    let Q := f.whiteVertex
    (diracWickContractionGraph B Q σ).Connected →
    ∃ e : ({v : Fin (u.1+1) // v ≠ root} ⊕ Fin (q+1-Fintype.card (Fin (u.1+1)))) ≃ Fin q,
      ∀ (L : ℝ) (ext : Fin d → Fin (irDim c0 L)),
        let x j := orientedMomentum (colour (S j)) (doubledModeMomentum c0 L (ext j))
        (∑ j, x j = 0) →
        ∀ m : Fin (q+1-Fintype.card (Fin (u.1+1))) → ℤ × ℤ,
          (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
          ∃! line : Fin q → ℤ × ℤ,
            (∀ v, wickLineDivergence B Q σ line v =
              ∑ j, if (modeOwner W u a (S j)).1 = v then x j else 0) ∧
            (∀ j, line (e (.inr j)) = m j) ∧ (∀ j, Odd (line j).1 ∧ Odd (line j).2) := by
  intro colour role q d S f B Q hc
  have heven : ∀ i, Even (f.words i).length := by
    apply firstTreeOccurrenceRelabel_even
    intro i
    simpa only [orderedModeOccurrenceFamily, List.length_ofFn] using (W (u.2 i)).even_valence (a i)
  obtain ⟨e, he⟩ := exists_wickAntiperiodicPlaneRouting_of_even_words f heven σ root hc
  refine ⟨e, ?_⟩
  intro L ext x hx m hm
  exact he x hx (fun j => orientedDoubledModeMomentum_odd c0 L (colour (S j)) (ext j)) m hm

end TiltedIsing.Impl.Reference.GMT20Parameters
