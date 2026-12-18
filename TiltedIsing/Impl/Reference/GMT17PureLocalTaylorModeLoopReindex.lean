-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeRoutedBoundary
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeBoundary
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRecursiveModeGraphs
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Tactic

/-! # The finite loop reindexing for antiperiodic Wick graphs

The independent loop momenta, together with the chirality of every
line, determine a conserving assignment exactly when all routed
momenta lie in the original mode set (GMT20 Appendix B,
arXiv:1904.07526).
-/

public section

open Classical

namespace TiltedIsing.Impl.Reference.GMT20Parameters

/-- Recover the integer lattice index from the two odd momentum coordinates. -/
abbrev undoubleMomentum (m : ℤ × ℤ) : ℤ × ℤ :=
  (m.1 / 2, m.2 / 2)

private theorem undouble_doubledModeMomentum (c0 L : ℝ) (i : Fin (irDim c0 L)) :
    undoubleMomentum (doubledModeMomentum c0 L i) = ((irEquiv c0 L).symm i).1.val := by
  change undoubleMomentum
    (2 * (((irEquiv c0 L).symm i).1.val).1 + 1,
      2 * (((irEquiv c0 L).symm i).1.val).2 + 1) = _
  apply Prod.ext
  · change (2 * (((irEquiv c0 L).symm i).1.val).1 + 1) / 2 = _
    omega
  · change (2 * (((irEquiv c0 L).symm i).1.val).2 + 1) / 2 = _
    omega

private theorem doubledModeMomentum_decode (c0 L : ℝ) (p : ℤ × ℤ)
    (hp : Odd p.1 ∧ Odd p.2) (h : undoubleMomentum p ∈ irModes c0 L) (ω : ℤˣ) :
    doubledModeMomentum c0 L (irEquiv c0 L (⟨undoubleMomentum p,h⟩,ω)) = p := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hp
  unfold doubledModeMomentum
  rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · change 2 * (p.1 / 2) + 1 = p.1
    omega
  · change 2 * (p.2 / 2) + 1 = p.2
    omega

/-- Reindex the conserving line labels by the free integer modes and one
chirality for each original line. The cutoff tests on the routed lines
remain in the target subtype. -/
private noncomputable def constrainedLineEquivFreeLoops {q ℓ : ℕ} (c0 L : ℝ)
    (slot : Fin ℓ → Fin q) (conserving : (Fin q → ℤ × ℤ) → Prop)
    (route : (Fin ℓ → ℤ × ℤ) → Fin q → ℤ × ℤ)
    (hroute : ∀ m, (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
      conserving (route m) ∧ (∀ j, route m (slot j) = m j) ∧
        (∀ i, Odd (route m i).1 ∧ Odd (route m i).2))
    (hunique : ∀ p, conserving p → (∀ i, Odd (p i).1 ∧ Odd (p i).2) →
      route (p ∘ slot) = p) :
    let mD (m : Fin ℓ → ↥(irModes c0 L)) j := (2 * (m j).val.1 + 1, 2 * (m j).val.2 + 1)
    {a : Fin q → Fin (irDim c0 L) // conserving (doubledModeMomentum c0 L ∘ a)} ≃
      {m : Fin ℓ → ↥(irModes c0 L) // ∀ i, undoubleMomentum (route (mD m) i) ∈ irModes c0 L} ×
        (Fin q → ℤˣ) := by
  intro mD
  let e := irEquiv c0 L
  let mom (a : Fin q → Fin (irDim c0 L)) j := (e.symm (a (slot j))).1
  have hodd (m : Fin ℓ → ↥(irModes c0 L)) (j : Fin ℓ) :
      Odd (mD m j).1 ∧ Odd (mD m j).2 := ⟨⟨(m j).val.1,rfl⟩,⟨(m j).val.2,rfl⟩⟩
  have hdecode a : mD (mom a) = (doubledModeMomentum c0 L ∘ a) ∘ slot := rfl
  have hoddLine (a : Fin q → Fin (irDim c0 L)) (i : Fin q) :
      Odd (doubledModeMomentum c0 L (a i)).1 ∧ Odd (doubledModeMomentum c0 L (a i)).2 :=
    ⟨⟨(e.symm (a i)).1.val.1,rfl⟩,⟨(e.symm (a i)).1.val.2,rfl⟩⟩
  let toFun (a : {a : Fin q → Fin (irDim c0 L) // conserving (doubledModeMomentum c0 L ∘ a)}) :
      {m : Fin ℓ → ↥(irModes c0 L) // ∀ i, undoubleMomentum (route (mD m) i) ∈ irModes c0 L} ×
        (Fin q → ℤˣ) :=
    (⟨mom a.val,fun i => by
        rw [hdecode, hunique _ a.property (hoddLine a.val), Function.comp_apply,
          undouble_doubledModeMomentum]
        exact (e.symm (a.val i)).1.property⟩,
      fun i => (e.symm (a.val i)).2)
  let invLine (m : {m : Fin ℓ → ↥(irModes c0 L) // ∀ i,
      undoubleMomentum (route (mD m) i) ∈ irModes c0 L}) (ω : Fin q → ℤˣ) (i : Fin q) :=
    e (⟨undoubleMomentum (route (mD m.val) i),m.property i⟩,ω i)
  have hinv m ω : doubledModeMomentum c0 L ∘ invLine m ω = route (mD m.val) := by
    funext i
    exact doubledModeMomentum_decode c0 L _ ((hroute _ (hodd m.val)).2.2 i) (m.property i) (ω i)
  refine ⟨toFun,fun x => ⟨invLine x.1 x.2,?_⟩,?_,?_⟩
  · rw [hinv]
    exact (hroute _ (hodd x.1.val)).1
  · intro a
    apply Subtype.ext
    funext i
    change invLine (toFun a).1 (toFun a).2 i = a.val i
    apply e.symm.injective
    simp only [invLine, Equiv.symm_apply_apply, toFun]
    apply Prod.ext
    · apply Subtype.ext
      change undoubleMomentum (route (mD (mom a.val)) i) = _
      rw [hdecode, hunique _ a.property (hoddLine a.val), Function.comp_apply,
        undouble_doubledModeMomentum]
    · rfl
  · intro m
    apply Prod.ext
    · apply Subtype.ext
      funext j
      apply Subtype.ext
      change ((e.symm (invLine m.1 m.2 (slot j))).1).val = (m.1.val j).val
      simp only [invLine, Equiv.symm_apply_apply, (hroute _ (hodd m.1.val)).2.1]
      apply Prod.ext <;> change (2 * _ + 1) / 2 = _ <;> omega
    · funext i
      change (e.symm (invLine m.1 m.2 i)).2 = m.2 i
      simp only [invLine, Equiv.symm_apply_apply]

/-- The routed finite sum keeps the cutoff on every dependent line. -/
@[expose] noncomputable def routedLineSum {q ℓ : ℕ} (c0 L : ℝ)
    (route : (Fin ℓ → ℤ × ℤ) → Fin q → ℤ × ℤ)
    (weight : (Fin q → Fin (irDim c0 L)) → ℂ) : ℂ :=
  let mD (m : Fin ℓ → ↥(irModes c0 L)) k := (2*(m k).val.1+1, 2*(m k).val.2+1)
  ∑ m : {m : Fin ℓ → ↥(irModes c0 L) //
      ∀ i, undoubleMomentum (route (mD m) i) ∈ irModes c0 L},
    ∑ ω : Fin q → ℤˣ,
      weight (fun i => irEquiv c0 L (⟨undoubleMomentum (route (mD m.val) i), m.property i⟩, ω i))

private theorem sum_conservingLines_eq_routedLineSum {q ℓ : ℕ} (c0 L : ℝ)
    (slot : Fin ℓ → Fin q) (conserving : (Fin q → ℤ × ℤ) → Prop)
    (route : (Fin ℓ → ℤ × ℤ) → Fin q → ℤ × ℤ)
    (hroute : ∀ m, (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
      conserving (route m) ∧ (∀ j, route m (slot j) = m j) ∧
        (∀ i, Odd (route m i).1 ∧ Odd (route m i).2))
    (hunique : ∀ p, conserving p → (∀ i, Odd (p i).1 ∧ Odd (p i).2) →
      route (p ∘ slot) = p)
    (weight : (Fin q → Fin (irDim c0 L)) → ℂ) :
    (∑ line, if conserving (doubledModeMomentum c0 L ∘ line) then weight line else 0) =
      routedLineSum c0 L route weight := by
  let allow (line : Fin q → Fin (irDim c0 L)) := conserving (doubledModeMomentum c0 L ∘ line)
  calc
    _ = ∑ line : {line // allow line}, weight line.val := by
      change (∑ line, if allow line then weight line else 0) = _
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := allow) (Finset.univ.filter allow) (by simp) weight
    _ = _ := by
      let reindex := constrainedLineEquivFreeLoops c0 L slot conserving route hroute hunique
      let mD (m : Fin ℓ → ↥(irModes c0 L)) k := (2*(m k).val.1+1, 2*(m k).val.2+1)
      let M := {m : Fin ℓ → ↥(irModes c0 L) //
        ∀ i, undoubleMomentum (route (mD m) i) ∈ irModes c0 L}
      let F (x : M × (Fin q → ℤˣ)) := weight (fun i =>
        irEquiv c0 L (⟨undoubleMomentum (route (mD x.1.val) i), x.1.property i⟩, x.2 i))
      calc
        _ = ∑ x : M × (Fin q → ℤˣ), F x :=
          (Fintype.sum_equiv reindex.symm F (fun line => weight line.val) (fun _ => rfl)).symm
        _ = _ := Fintype.sum_prod_type F

private theorem exists_routedLineSum_eq {q ℓ : ℕ} (c0 L : ℝ)
    (slot : Fin ℓ → Fin q) (conserving : (Fin q → ℤ × ℤ) → Prop)
    (hsolve : ∀ m : Fin ℓ → ℤ × ℤ, (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
      ∃! p, conserving p ∧ (∀ j, p (slot j) = m j) ∧ (∀ i, Odd (p i).1 ∧ Odd (p i).2))
    (weight : (Fin q → Fin (irDim c0 L)) → ℂ) :
    ∃ route : (Fin ℓ → ℤ × ℤ) → Fin q → ℤ × ℤ,
      (∀ m, (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
        conserving (route m) ∧ (∀ j, route m (slot j) = m j) ∧
          (∀ i, Odd (route m i).1 ∧ Odd (route m i).2)) ∧
      (∑ line, if conserving (doubledModeMomentum c0 L ∘ line) then weight line else 0) =
        routedLineSum c0 L route weight := by
  let route m := if hm : ∀ i, Odd (m i).1 ∧ Odd (m i).2 then (hsolve m hm).exists.choose else 0
  have hr m (hm : ∀ i, Odd (m i).1 ∧ Odd (m i).2) :
      conserving (route m) ∧ (∀ i, route m (slot i) = m i) ∧
        (∀ i, Odd (route m i).1 ∧ Odd (route m i).2) := by
    dsimp only [route]
    rw [dite_eq_left hm]
    exact (hsolve m hm).exists.choose_spec
  have hu (p : Fin q → ℤ × ℤ) (hp : conserving p) (ho : ∀ i, Odd (p i).1 ∧ Odd (p i).2) :
      route (p ∘ slot) = p := by
    have hm i := ho (slot i)
    exact (hsolve (p ∘ slot) hm).unique (hr _ hm) ⟨hp,fun _ => rfl,ho⟩
  exact ⟨route,hr,sum_conservingLines_eq_routedLineSum c0 L slot conserving route hr hu weight⟩

open SiteCluster TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

/-- A connected signed shell shape with conserving external labels has
a loop sum on the original finite mode set. The independent slots are
chosen once for the shape, and the cutoff is imposed on each routed line. -/
theorem exists_boundaryWeight_shell_eq_freeLoopSum_of_conserves
    {c0 : ℝ} (W : ℕ → OrderedModeExpansion (irDim c0))
    (hW : ∀ n, (W n).Conserves (doubledModeMomentum c0))
    (g : (L : ℝ) → Fin (irDim c0 L) → ℂ) (n : ℕ) (j : ModeOrderTuple n)
    (a : ModeChildShapes W j.val) (E : BalancedWickChoice (modeChildColour W j.val a))
    (σ : ModePairings E) :
    let u := j.val
    let colour := modeChildColour W u a
    let role := firstTreeChoiceRole colour E.val
    let q := firstTreeRoleCount role .fastBlack
    let d := firstTreeRoleCount role .external
    let s := firstTreeRoleExternalSlot role E.property
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u a)) E
    (diracWickContractionGraph f.blackVertex f.whiteVertex σ).Connected →
    ∃ slot : Fin (q+1-Fintype.card (Fin (u.1+1))) → Fin q, Function.Injective slot ∧
      ∀ (L : ℝ) (ext : Fin d → Fin (irDim c0 L)),
        (∑ k, orientedMomentum (colour (s k)) (doubledModeMomentum c0 L (ext k))) = 0 →
        ∃ route : (Fin (q+1-Fintype.card (Fin (u.1+1))) → ℤ × ℤ) → Fin q → ℤ × ℤ,
          (∀ m, (∀ i, Odd (m i).1 ∧ Odd (m i).2) →
            wickModeVertexLaw W u a E σ (doubledModeMomentum c0 L ∘ ext) (route m) ∧
            (∀ i, route m (slot i) = m i) ∧
            (∀ i, Odd (route m i).1 ∧ Odd (route m i).2)) ∧
          (OrderedModeExpansion.shell W g n).boundaryWeight L ⟨j,a,E,σ⟩ ext =
            routedLineSum c0 L route (wickModeLineWeight W L u a E σ (g L) ext) := by
  intro u colour role q d s f hc
  obtain ⟨e, he⟩ := exists_shellShape_routing W u a E σ 0 hc
  let slot i := e (.inr i)
  refine ⟨slot, fun _ _ h => Sum.inr.inj (e.injective h), ?_⟩
  intro L ext hx
  let conserving := wickModeVertexLaw W u a E σ (doubledModeMomentum c0 L ∘ ext)
  let weight := wickModeLineWeight W L u a E σ (g L) ext
  have hconnected : (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤ :=
    Setoid.ext fun v w => iff_true_intro (hc.preconnected v w)
  have hsum := SiteCluster.OrderedModeExpansion.Conserves.boundaryWeight_shell_eq_constrained
    W hW g n L j a E σ ext
  dsimp only [f, u] at hconnected
  rw [ite_eq_left hconnected] at hsum
  obtain ⟨route, hr, heq⟩ :=
    exists_routedLineSum_eq c0 L slot conserving (he L ext hx) weight
  refine ⟨route, hr, ?_⟩
  exact hsum.trans heq

/-- Doubled momentum of a retained corner, independent of the volume. -/
abbrev TaylorReadoutCorner.doubledMomentum (x : TaylorReadoutCorner) : ℤ × ℤ :=
  (2*x.1.val.1+1, 2*x.1.val.2+1)

private theorem doubledModeMomentum_corner (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (k : ℕ) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) (x : TaylorReadoutCorner) :
    doubledModeMomentum c0 L (taylorReadoutCornerEquiv c0 hc hL k hsize x).val =
      x.doubledMomentum := by
  simp only [doubledModeMomentum, taylorReadoutCornerEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- The actual shell readout is indexed by a finite set of conserving
corner words that is independent of the volume. The same words can
therefore supply the external charge in the loop reindexing at every
admissible volume. -/
theorem finiteLocalValues_taylorUnaveragedModeShellOrder_eq_fixedConservingCorners
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ)
    (i : LocalValuesComponent) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    let G := P.taylorModeShellExpansion c0 t z r k n
    i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L (z L) (r L) k n)) =
      ∑ a : G.Shape, ∑ c ∈ (Finset.univ : Finset (Fin (G.valence a) → TaylorReadoutCorner)).filter
        (fun c => (∑ j, orientedMomentum (G.colour a j) (c j).doubledMomentum) = 0),
        let p j := (taylorReadoutCornerEquiv c0 hc hL k hsize (c j)).val
        G.boundaryWeight L a p *
          i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
            (ExteriorAlgebra.ιMulti ℂ (G.valence a)
              (fun j => Pi.single (modeLabel (G.colour a j) (p j)) 1)))) := by
  intro G
  rw [P.finiteLocalValues_taylorUnaveragedModeShellOrder_eq_fixedCornerReadout c0 t hc hL z r k n i hsize]
  change (∑ a : G.Shape, _) = ∑ a : G.Shape, _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  dsimp only [G]
  simp only [doubledModeMomentum_corner c0 hc hL k hsize]

end TiltedIsing.Impl.Reference.GMT20Parameters
