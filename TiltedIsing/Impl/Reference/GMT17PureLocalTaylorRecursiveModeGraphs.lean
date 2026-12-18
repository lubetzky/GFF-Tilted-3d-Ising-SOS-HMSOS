-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeShapeSum
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorHistoryOrders

/-! # Signed mode graphs at fixed total order

A shell graph shape records the incoming orders and shapes, a choice
of retained slots, and a pairing. These indices do not depend on
the finite-volume mode carrier. Momentum assignments remain inside
each signed shape. See GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open Classical

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- A family of exterior words whose shapes are independent of the mode carrier. -/
structure OrderedModeExpansion (D : ℝ → ℕ) where
  Shape : Type
  finiteShape : Fintype Shape
  valence : Shape → ℕ
  even_valence : ∀ a, Even (valence a)
  colour : (a : Shape) → Fin (valence a) → Bool
  Assignment : ℝ → Shape → Type
  finiteAssignment : ∀ L a, Fintype (Assignment L a)
  label : (L : ℝ) → (a : Shape) → Assignment L a → Fin (valence a) → Fin (2 * D L)
  label_colour : ∀ L a m j, genBlack (label L a m j) = colour a j
  weight : (L : ℝ) → (a : Shape) → Assignment L a → ℂ

attribute [instance] OrderedModeExpansion.finiteShape OrderedModeExpansion.finiteAssignment

/-- Interpret the signed ordered words in the exterior algebra at volume `L`. -/
@[expose] noncomputable def OrderedModeExpansion.eval {D : ℝ → ℕ}
    (F : OrderedModeExpansion D) (L : ℝ) : Algebra (D L) :=
  ∑ a : F.Shape, ∑ m : F.Assignment L a,
    F.weight L a m • ExteriorAlgebra.ιMulti ℂ (F.valence a) (fun j => Pi.single (F.label L a m j) 1)

variable {D : ℝ → ℕ} (W : ℕ → OrderedModeExpansion D)

abbrev ModeOrderTuple (n : ℕ) := ↥(positiveIncomingOrdersOfDegree n)

abbrev ModeChildShapes (u : PositiveIncomingOrders) :=
  (i : Fin (u.1+1)) → (W (u.2 i)).Shape

abbrev modeChildValence (u : PositiveIncomingOrders) (a : ModeChildShapes W u)
    (i : Fin (u.1+1)) : ℕ := (W (u.2 i)).valence (a i)

abbrev modeOwner (u : PositiveIncomingOrders) (a : ModeChildShapes W u) :=
  (finSigmaFinEquiv (n := modeChildValence W u a)).symm

abbrev modeChildColour (u : PositiveIncomingOrders) (a : ModeChildShapes W u)
    (j : Fin (∑ i, modeChildValence W u a i)) : Bool :=
  let y := modeOwner W u a j
  (W (u.2 y.1)).colour (a y.1) y.2

abbrev ModePairings {N : ℕ} {c : Fin N → Bool} (E : BalancedWickChoice c) :=
  Equiv.Perm (Fin (firstTreeRoleCount (firstTreeChoiceRole c E.val) .fastBlack))

abbrev ModeShellShapes (n : ℕ) :=
  Σ u : ModeOrderTuple n, Σ a : ModeChildShapes W u.val,
    Σ E : BalancedWickChoice (modeChildColour W u.val a), ModePairings E

theorem even_firstTreeRoleCount_external {N : ℕ} (hN : Even N)
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) :
    Even (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .external) := by
  have h := Fintype.card_congr (firstTreeBalancedRoleEnum _ E.property)
  simp only [Fintype.card_fin] at h
  obtain ⟨k, hk⟩ := hN
  refine ⟨k - firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack, ?_⟩
  omega

/-- The scalar weight of a diagonal Wick assignment, including its
connection and endpoint constraints. -/
@[expose] noncomputable def wickPairedAssignmentWeight {N : ℕ} {P : Type*} [DecidableEq P]
    {colour : Fin N → Bool} (E : BalancedWickChoice colour) (σ : ModePairings E)
    (labels : Fin N → P) (w : ℂ) (g : P → ℂ) (connected : Prop) : ℂ :=
  let role := firstTreeChoiceRole colour E.val
  let b := labels ∘ firstTreeRoleBlackSlot role E.property
  let q := labels ∘ firstTreeRoleWhiteSlot role E.property
  if connected then
    if ∀ i, b (σ i) = q i then w * ∏ i, g (q i) else 0
  else 0

/-- Join ordered child words along the paired slots of one shell.
The covariance only appears in the weight. The retained slot
ordering is the one used by the signed Wick polynomial. -/
@[expose] noncomputable def OrderedModeExpansion.shell {D : ℝ → ℕ}
    (W : ℕ → OrderedModeExpansion D) (g : (L : ℝ) → Fin (D L) → ℂ)
    (n : ℕ) : OrderedModeExpansion D where
  Shape := ModeShellShapes W n
  finiteShape := inferInstance
  valence s := firstTreeRoleCount (firstTreeChoiceRole _ s.2.2.1.val) .external
  even_valence s := even_firstTreeRoleCount_external
    (Finset.even_sum _ fun i _ => (W (s.1.val.2 i)).even_valence (s.2.1 i)) s.2.2.1
  colour s j := modeChildColour W s.1.val s.2.1
    (firstTreeRoleExternalSlot _ s.2.2.1.property j)
  Assignment L s := (i : Fin (s.1.val.1+1)) → (W (s.1.val.2 i)).Assignment L (s.2.1 i)
  finiteAssignment _ _ := inferInstance
  label L s m j :=
    let y := modeOwner W s.1.val s.2.1 (firstTreeRoleExternalSlot _ s.2.2.1.property j)
    (W (s.1.val.2 y.1)).label L (s.2.1 y.1) (m y.1) y.2
  label_colour L _ _ _ := (W _).label_colour L _ _ _
  weight L s m :=
    let u := s.1.val
    let a := s.2.1
    let E := s.2.2.1
    let σ := s.2.2.2
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u a)) E
    let p j :=
      let y := modeOwner W u a j
      genSite ((W (u.2 y.1)).label L (a y.1) (m y.1) y.2)
    let pre := (((u.1+1).factorial : ℂ)⁻¹ * ∏ i, (W (u.2 i)).weight L (a i) (m i)) *
      f.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ)
    wickPairedAssignmentWeight E σ p pre (g L)
      ((diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤)

/-- The joined graph family evaluates to the complete signed
fixed-order shell coefficient. The factorial belongs to the
current shell and the result includes the scalar words. -/
theorem OrderedModeExpansion.eval_shell {D : ℝ → ℕ}
    (W : ℕ → OrderedModeExpansion D) (g : (L : ℝ) → Fin (D L) → ℂ)
    (n : ℕ) (L : ℝ) :
    (OrderedModeExpansion.shell W g n).eval L =
      siteLogTotalOrder (Matrix.diagonal (g L)) (fun q => (W q).eval L) n := by
  classical
  let G := OrderedModeExpansion.shell W g n
  let term (s : ModeShellShapes W n) : Algebra (D L) :=
    ∑ m ∈ @Finset.univ (G.Assignment L s) (G.finiteAssignment L s),
      G.weight L s m • ExteriorAlgebra.ιMulti ℂ (G.valence s)
        (fun j => Pi.single (G.label L s m j) 1)
  change (∑ s : ModeShellShapes W n, term s) = _
  rw [Fintype.sum_sigma term]
  unfold siteLogTotalOrder
  symm
  rw [← Finset.sum_coe_sort (positiveIncomingOrdersOfDegree n)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_sigma (fun x => term ⟨u,x⟩)]
  simp only [OrderedModeExpansion.eval]
  rw [siteMixedLogCoefficient_diagonal_eq_shapeSum_of_orderedModes (g L)
    (fun i => (W (u.val.2 i)).valence) (fun i => (W (u.val.2 i)).colour)
    (fun i => (W (u.val.2 i)).weight L) (fun i => (W (u.val.2 i)).label L)
    (fun i => (W (u.val.2 i)).even_valence) (fun i => (W (u.val.2 i)).label_colour L)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_sigma (fun x => term ⟨u,a,x⟩)]
  apply Finset.sum_congr rfl
  intro E _
  dsimp only
  rw [sum_weighted_balancedWickGraphPolynomial_diagonal_eq_pairingShapes]
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only [term, G, OrderedModeExpansion.shell, wickPairedAssignmentWeight]
  split_ifs
  · apply Finset.sum_congr rfl
    intro m _
    let role := firstTreeChoiceRole (modeChildColour W u.val a) E.val
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u.val a)) E
    let label (j : Fin (∑ i, modeChildValence W u.val a i)) :=
      let y := modeOwner W u.val a j
      (W (u.val.2 y.1)).label L (a y.1) (m y.1) y.2
    let b := (genSite ∘ label) ∘ firstTreeRoleBlackSlot role E.property
    let w := (genSite ∘ label) ∘ firstTreeRoleWhiteSlot role E.property
    let c := (((u.val.1+1).factorial : ℂ)⁻¹ * ∏ i, (W (u.val.2 i)).weight L (a i) (m i)) *
      f.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, g L (w i)
    let v : Algebra (D L) := ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
      (fun j => Pi.single (label (firstTreeRoleExternalSlot role E.property j)) 1)
    change (if ∀ i, b (σ i) = w i then c • v else 0) =
      (if ∀ i, b (σ i) = w i then c else 0) • v
    by_cases hpair : ∀ i, b (σ i) = w i
    · simp only [ite_eq_left hpair]
    · simp only [ite_eq_right hpair, zero_smul]
  · simp only [zero_smul, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference.SiteCluster
