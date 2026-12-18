-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLoopReindex
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLineRouting
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWickVertexParity
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLoopReindex
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeShapeConservation
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit

/-! # Continuum routing of Wick momenta

The same integer incidence matrix solves the finite-volume and continuum
momentum constraints. This lets one take a loop limit with fixed graph
shape and fixed external corner labels, as in GMT20 Appendix B
(arXiv:1904.07526).
-/

public section

open Classical Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The routing with prescribed loop momenta, using the selected Wick
line for each oriented edge of the rooted spanning tree. -/
@[expose] noncomputable def wickTreeLoopRoute {A : Type*} [AddCommGroup A]
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : V → A) (m : Fin (q+1-Fintype.card V) → A) (i : Fin q) : A :=
  let free j := Sum.elim (fun _ => 0) m (e.symm j)
  let rhs v := charge v - wickLineDivergence b w σ free v
  let r := routeTreeMomentum (diracWickContractionGraph b w σ) hc root rhs
  Sum.elim (fun u : {v : V // v ≠ root} =>
    if b (σ (e (.inl u))) = u.val then r u else -r u) m (e.symm i)

/-- The same route applies before and after an additive change of
momentum coordinates. -/
theorem wickTreeLoopRoute_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : V → A) (m : Fin (q+1-Fintype.card V) → A) (f : A →+ B) (i : Fin q) :
    wickTreeLoopRoute b w σ root hc e (f ∘ charge) (f ∘ m) i =
      f (wickTreeLoopRoute b w σ root hc e charge m i) := by
  have hfree (j : Fin q) :
      Sum.elim (fun _ => 0) (f ∘ m) (e.symm j) =
        f (Sum.elim (fun _ => 0) m (e.symm j)) := by
    cases e.symm j <;> simp [Function.comp_apply]
  have hdiv (v : V) :
      wickLineDivergence b w σ (fun j => Sum.elim (fun _ => 0) (f ∘ m) (e.symm j)) v =
        f (wickLineDivergence b w σ (fun j => Sum.elim (fun _ => 0) m (e.symm j)) v) := by
    rw [funext hfree]
    exact wickLineDivergence_map b w σ _ f v
  unfold wickTreeLoopRoute
  cases e.symm i with
  | inl u =>
    simp only [Sum.elim_inl, routeTreeMomentum, hdiv, Function.comp_apply,
      map_neg, map_sum, map_zsmul, map_sub, apply_ite]
    split_ifs <;> rfl
  | inr j => rfl

private theorem wickLineDivergence_split {A : Type*} [AddCommGroup A]
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (hedge : ∀ u : {v : V // v ≠ root},
      let a := renormalizedAnchorParent (diracWickContractionGraph b w σ) hc root u
      let i := e (.inl u)
      (b (σ i) = u.val ∧ w i = a) ∨ (b (σ i) = a ∧ w i = u.val))
    (p : Fin q → A) (v : V) :
    let line i := (if b (σ i) = v then p i else 0) - if w i = v then p i else 0
    let oriented (u : {v : V // v ≠ root}) :=
      if b (σ (e (.inl u))) = u.val then p (e (.inl u)) else -p (e (.inl u))
    wickLineDivergence b w σ p v =
      treeMomentumDivergence (diracWickContractionGraph b w σ) hc root oriented v +
        ∑ j, line (e (.inr j)) := by
  intro line oriented
  change ∑ i, line i = _
  rw [← Fintype.sum_equiv e (fun j => line (e j)) line (fun _ => rfl),
    Fintype.sum_sum_type, treeMomentumDivergence]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  let a := renormalizedAnchorParent (diracWickContractionGraph b w σ) hc root u
  let i := e (.inl u)
  have hne : a ≠ u.val := (renormalizedAnchorParent_adj _ hc root u).ne.symm
  change ((if b (σ i) = v then p i else 0) - if w i = v then p i else 0) =
    (if u.val = v then oriented u else 0) - if a = v then oriented u else 0
  have hor : oriented u = if b (σ i) = u.val then p i else -p i := rfl
  have he : (b (σ i) = u.val ∧ w i = a) ∨ (b (σ i) = a ∧ w i = u.val) := hedge u
  rcases he with h | h
  · simp only [hor,h.1,h.2,ite_true]
  · rw [hor,h.1,ite_eq_right hne,h.2]
    by_cases hv : a = v <;> by_cases hu : u.val = v <;> simp [hv,hu]

/-- The rooted route is the unique solution of the Wick incidence equations
with its prescribed free lines. -/
theorem wickTreeLoopRoute_spec {A : Type*} [AddCommGroup A]
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (hedge : ∀ u : {v : V // v ≠ root},
      let a := renormalizedAnchorParent (diracWickContractionGraph b w σ) hc root u
      let i := e (.inl u)
      (b (σ i) = u.val ∧ w i = a) ∨ (b (σ i) = a ∧ w i = u.val))
    (charge : V → A) (hcharge : ∑ v, charge v = 0)
    (m : Fin (q+1-Fintype.card V) → A) :
    let p := wickTreeLoopRoute b w σ root hc e charge m
    wickLineDivergence b w σ p = charge ∧
      (∀ j, p (e (.inr j)) = m j) ∧
      ∀ a, wickLineDivergence b w σ a = charge →
        (∀ j, a (e (.inr j)) = m j) → a = p := by
  intro p
  let G := diracWickContractionGraph b w σ
  let free (j : Fin q) : A := Sum.elim (fun _ => 0) m (e.symm j)
  let rhs v := charge v - wickLineDivergence b w σ free v
  have hrhs : ∑ v, rhs v = 0 := by
    simp only [rhs, Finset.sum_sub_distrib, hcharge, wickLineDivergence_sum, sub_zero]
  let r := routeTreeMomentum G hc root rhs
  let orient (u : {v : V // v ≠ root}) (x : A) :=
    if b (σ (e (.inl u))) = u.val then x else -x
  have hpfree j : p (e (.inr j)) = m j := by
    simp only [p, wickTreeLoopRoute, e.symm_apply_apply, Sum.elim_inr]
  have hptree u : orient u (p (e (.inl u))) = r u := by
    simp only [p, wickTreeLoopRoute, e.symm_apply_apply, Sum.elim_inl, orient]
    split_ifs
    · rfl
    · exact neg_neg _
  have hsplit (a : Fin q → A) (v : V) :
      wickLineDivergence b w σ a v =
        treeMomentumDivergence G hc root (fun u => orient u (a (e (.inl u)))) v +
          ∑ j, ((if b (σ (e (.inr j))) = v then a (e (.inr j)) else 0) -
            if w (e (.inr j)) = v then a (e (.inr j)) else 0) :=
    wickLineDivergence_split b w σ root hc e hedge a v
  have hfree v := hsplit free v
  simp only [free, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, orient,
    neg_zero, ite_self, treeMomentumDivergence, sub_zero, Finset.sum_const_zero,
    zero_add] at hfree
  refine ⟨?_, hpfree, ?_⟩
  · funext v
    rw [hsplit, show (fun u => orient u (p (e (.inl u)))) = r from funext hptree,
      treeMomentumDivergence_routeTreeMomentum G hc root rhs hrhs]
    simp only [hpfree, ← hfree v]
    exact sub_add_cancel _ _
  · intro a ha haf
    have ht : (fun u => orient u (a (e (.inl u)))) = r := by
      apply treeMomentumDivergence_injective G hc root
      funext v
      have hv := hsplit a v
      rw [ha] at hv
      simp only [haf, ← hfree v] at hv
      rw [treeMomentumDivergence_routeTreeMomentum G hc root rhs hrhs]
      exact eq_sub_iff_add_eq.mpr hv.symm
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl u =>
      have he := (congrFun ht u).trans (hptree u).symm
      dsimp only [orient] at he
      split_ifs at he
      · exact he
      · exact neg_injective he
    | inr j => exact (haf j).trans (hpfree j).symm

/-- Routed real line momenta are continuous jointly in the imposed vertex
charges and the independent loop momenta. -/
theorem continuous_wickTreeLoopRoute
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (i : Fin q) :
    Continuous (fun x : (V → ℝ × ℝ) × (Fin (q+1-Fintype.card V) → ℝ × ℝ) =>
      wickTreeLoopRoute b w σ root hc e x.1 x.2 i) := by
  have hfree (j : Fin q) : Continuous
      (fun x : (V → ℝ × ℝ) × (Fin (q+1-Fintype.card V) → ℝ × ℝ) =>
        Sum.elim (fun _ => 0) x.2 (e.symm j)) := by
    cases e.symm j
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_snd
  have hdiv (v : V) : Continuous
      (fun x : (V → ℝ × ℝ) × (Fin (q+1-Fintype.card V) → ℝ × ℝ) =>
        wickLineDivergence b w σ (fun j => Sum.elim (fun _ => 0) x.2 (e.symm j)) v) := by
    unfold wickLineDivergence
    refine continuous_finsetSum _ fun j _ => Continuous.sub ?_ ?_
    · split_ifs
      · exact hfree j
      · exact continuous_const
    · split_ifs
      · exact hfree j
      · exact continuous_const
  unfold wickTreeLoopRoute
  cases e.symm i with
  | inl u =>
    simp only [Sum.elim_inl]
    have hr : Continuous
        (fun x : (V → ℝ × ℝ) × (Fin (q+1-Fintype.card V) → ℝ × ℝ) =>
          routeTreeMomentum (diracWickContractionGraph b w σ) hc root
            (fun v => x.1 v -
              wickLineDivergence b w σ (fun j => Sum.elim (fun _ => 0) x.2 (e.symm j)) v) u) := by
      unfold routeTreeMomentum
      exact continuous_finsetSum _ fun v _ =>
        (((continuous_apply v).comp continuous_fst).sub (hdiv v)).const_smul
          (renormalizedGraphAnchorPosition (diracWickContractionGraph b w σ) hc root
            (fun f => if f = u then (1 : ℤ) else 0) v)
    split_ifs
    · exact hr
    · exact hr.neg
  | inr j => exact (continuous_apply j).comp continuous_snd

/-- Convert the doubled integer momenta to physical adapted momenta. -/
@[expose] noncomputable def doubledMomentumToAdapted (L : ℝ) :
    (ℤ × ℤ) →+ (ℝ × ℝ) where
  toFun p := (Real.pi / L * p.1, Real.pi / L * p.2)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp [mul_add]

/-- The doubled label convention uses one half mesh in each direction. -/
theorem doubledMomentumToAdapted_mode (L : ℝ) (n : ℤ × ℤ) :
    doubledMomentumToAdapted L (2*n.1+1,2*n.2+1) = adaptedMode L n := by
  apply Prod.ext <;> simp only [doubledMomentumToAdapted, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, adaptedMode, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] <;> ring

/-- The integer route, after rescaling, evaluates the same continuous
function of the external charges and the free loop momenta. -/
theorem wickTreeLoopRoute_adapted
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (L : ℝ) (charge : V → ℤ × ℤ) (m : Fin (q+1-Fintype.card V) → ℤ × ℤ)
    (hodd : ∀ i, Odd (wickTreeLoopRoute b w σ root hc e charge m i).1 ∧
      Odd (wickTreeLoopRoute b w σ root hc e charge m i).2) (i : Fin q) :
    adaptedMode L (undoubleMomentum (wickTreeLoopRoute b w σ root hc e charge m i)) =
      wickTreeLoopRoute b w σ root hc e (doubledMomentumToAdapted L ∘ charge)
        (doubledMomentumToAdapted L ∘ m) i := by
  rw [wickTreeLoopRoute_map]
  set p := wickTreeLoopRoute b w σ root hc e charge m i
  obtain ⟨⟨a,ha⟩,⟨d,hd⟩⟩ := hodd i
  have hp : p = (2*a+1,2*d+1) := Prod.ext ha hd
  rw [hp, doubledMomentumToAdapted_mode L (a,d)]
  congr 1
  apply Prod.ext
  · change (2*a+1)/2 = a
    omega
  · change (2*d+1)/2 = d
    omega

/-- Each line of a fixed routed graph has a momentum limit when the loop
variables converge and the external doubled charges stay fixed. -/
theorem tendsto_wickTreeLoopRoute_adapted
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : V → ℤ × ℤ) (m : ℝ → Fin (q+1-Fintype.card V) → ℤ × ℤ)
    (hodd : ∀ᶠ L in Filter.atTop, ∀ i, Odd (wickTreeLoopRoute b w σ root hc e charge (m L) i).1 ∧
      Odd (wickTreeLoopRoute b w σ root hc e charge (m L) i).2)
    (u : Fin (q+1-Fintype.card V) → ℝ × ℝ)
    (hm : Filter.Tendsto (fun L => doubledMomentumToAdapted L ∘ m L) Filter.atTop (nhds u))
    (i : Fin q) :
    Filter.Tendsto (fun L => adaptedMode L
      (undoubleMomentum (wickTreeLoopRoute b w σ root hc e charge (m L) i))) Filter.atTop
      (nhds (wickTreeLoopRoute b w σ root hc e 0 u i)) := by
  have hs : Filter.Tendsto (fun L : ℝ => Real.pi / L) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hcharge : Filter.Tendsto (fun L => doubledMomentumToAdapted L ∘ charge)
      Filter.atTop (nhds (0 : V → ℝ × ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro v
    change Filter.Tendsto (fun L : ℝ => (Real.pi/L * (charge v).1, Real.pi/L * (charge v).2))
      Filter.atTop (nhds ((0 : ℝ),(0 : ℝ)))
    simpa only [zero_mul] using (hs.mul_const ((charge v).1 : ℝ)).prodMk_nhds
      (hs.mul_const ((charge v).2 : ℝ))
  exact (((continuous_wickTreeLoopRoute b w σ root hc e i).tendsto (0,u)).comp
    (hcharge.prodMk_nhds hm)).congr' (hodd.mono fun L h =>
      (wickTreeLoopRoute_adapted b w σ root hc e L charge (m L) h i).symm)

private theorem wickTreeLoopRoute_odd {b w : Fin q → V} {σ : Equiv.Perm (Fin q)} {root : V}
    {hc : (diracWickContractionGraph b w σ).Connected}
    {e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q}
    (hedge : ∀ u : {v : V // v ≠ root},
      let a := renormalizedAnchorParent (diracWickContractionGraph b w σ) hc root u
      let i := e (.inl u)
      (b (σ i) = u.val ∧ w i = a) ∨ (b (σ i) = a ∧ w i = u.val))
    (charge : V → ℤ × ℤ) (hcharge : ∑ v, charge v = 0)
    (m : Fin (q+1-Fintype.card V) → ℤ × ℤ)
    (f : (ℤ × ℤ) →+ ℤ)
    (hpar : ∀ v, (f (charge v) : ZMod 2) = wickLineDivergence b w σ (fun _ => 1) v)
    (hm : ∀ j, Odd (f (m j))) :
    ∀ i, Odd (f (wickTreeLoopRoute b w σ root hc e charge m i)) := by
  let p := wickTreeLoopRoute b w σ root hc e charge m
  obtain ⟨hp, hf, _⟩ := wickTreeLoopRoute_spec b w σ root hc e hedge charge hcharge m
  let g := (Int.castAddHom (ZMod 2)).comp f
  have hzero : ∑ v, g (charge v) = 0 := by rw [← map_sum, hcharge, map_zero]
  obtain ⟨_, _, hu⟩ := wickTreeLoopRoute_spec b w σ root hc e hedge (g ∘ charge) hzero
    (fun _ => (1 : ZMod 2))
  have h₁ : wickLineDivergence b w σ (g ∘ p) = g ∘ charge := by
    funext v
    rw [wickLineDivergence_map, hp]
    rfl
  have h₂ : ∀ j, (g ∘ p) (e (.inr j)) = 1 := by
    intro j
    change (f (p (e (.inr j))) : ZMod 2) = 1
    rw [show p (e (.inr j)) = m j from hf j]
    exact (hm j).intCast_zmod_two
  have he := (hu _ h₁ h₂).trans (hu (fun _ => 1) (funext fun v => (hpar v).symm)
    (fun _ => rfl)).symm
  intro i
  exact ZMod.intCast_eq_one_iff_odd.mp (congrFun he i)

open SiteCluster TiltedIsing.Impl.Grassmann TwoBlock

/-- The actual signed shell shape admits the explicit rooted route for every
conserving boundary. Its integer labels can thus be transported to the
continuous real route without choosing a new solution at each volume. -/
theorem exists_boundaryWeight_shell_eq_treeLoopRoute_of_conserves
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
    let G := diracWickContractionGraph f.blackVertex f.whiteVertex σ
    ∀ hc : G.Connected,
    ∃ e : ({v : Fin (u.1+1) // v ≠ 0} ⊕ Fin (q+1-Fintype.card (Fin (u.1+1)))) ≃ Fin q,
      (∀ v : {v : Fin (u.1+1) // v ≠ 0},
        let a := renormalizedAnchorParent G hc 0 v
        let i := e (.inl v)
        (f.blackVertex (σ i) = v.val ∧ f.whiteVertex i = a) ∨
          (f.blackVertex (σ i) = a ∧ f.whiteVertex i = v.val)) ∧
      ∀ (L : ℝ) (ext : Fin d → Fin (irDim c0 L)),
        let x j := orientedMomentum (colour (s j)) (doubledModeMomentum c0 L (ext j))
        let charge v := ∑ j, if (modeOwner W u a (s j)).1 = v then x j else 0
        let route := wickTreeLoopRoute f.blackVertex f.whiteVertex σ 0 hc e charge
        (∑ j, x j) = 0 →
          (∀ m, (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
            ∀ i, Odd (route m i).1 ∧ Odd (route m i).2) ∧
          (∀ m, wickLineDivergence f.blackVertex f.whiteVertex σ (route m) = charge) ∧
          (OrderedModeExpansion.shell W g n).boundaryWeight L ⟨j,a,E,σ⟩ ext =
            routedLineSum c0 L route (wickModeLineWeight W L u a E σ (g L) ext) := by
  intro u colour role q d s f G hc
  obtain ⟨e, hedge, _⟩ := exists_wickTreeLoopEquiv (A := ℤ × ℤ)
    f.blackVertex f.whiteVertex σ 0 hc
  refine ⟨e, hedge, ?_⟩
  intro L ext x charge route hx
  have heven : ∀ i, Even (f.words i).length := by
    apply firstTreeOccurrenceRelabel_even
    intro i
    simpa only [orderedModeOccurrenceFamily, List.length_ofFn] using (W (u.2 i)).even_valence (a i)
  have hcharge : ∑ v, charge v = 0 := by
    dsimp only [charge]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hx
  have hodd (j : Fin d) : Odd (x j).1 ∧ Odd (x j).2 :=
    orientedDoubledModeMomentum_odd c0 L (colour (s j)) (ext j)
  have hpar (F : (ℤ × ℤ) →+ ℤ) (hF : ∀ j, Odd (F (x j))) (v : Fin (u.1+1)) :
      (F (charge v) : ZMod 2) = wickLineDivergence f.blackVertex f.whiteVertex σ (fun _ => 1) v := by
    simp only [charge, map_sum, apply_ite, map_zero]
    exact wick_charge_mod_two f heven σ (fun j => F (x j)) hF v
  have hrouteOdd (m : Fin (q+1-Fintype.card (Fin (u.1+1))) → ℤ × ℤ)
      (hm : ∀ j, Odd (m j).1 ∧ Odd (m j).2) (i : Fin q) :
      Odd (route m i).1 ∧ Odd (route m i).2 := by
    exact ⟨wickTreeLoopRoute_odd hedge charge hcharge m (AddMonoidHom.fst ℤ ℤ)
        (hpar _ fun j => (hodd j).1) (fun j => (hm j).1) i,
      wickTreeLoopRoute_odd hedge charge hcharge m (AddMonoidHom.snd ℤ ℤ)
        (hpar _ fun j => (hodd j).2) (fun j => (hm j).2) i⟩
  refine ⟨hrouteOdd, fun m => (wickTreeLoopRoute_spec f.blackVertex f.whiteVertex σ 0 hc e
    hedge charge hcharge m).1, ?_⟩
  let conserving := wickModeVertexLaw W u a E σ (doubledModeMomentum c0 L ∘ ext)
  have hcon : ∀ line, conserving line ↔ wickLineDivergence f.blackVertex f.whiteVertex σ line =
      charge := by
    intro line
    exact funext_iff.symm
  have hr (m : Fin (q+1-Fintype.card (Fin (u.1+1))) → ℤ × ℤ)
      (hm : ∀ j, Odd (m j).1 ∧ Odd (m j).2) :
      conserving (route m) ∧ (∀ j, route m (e (.inr j)) = m j) ∧
        (∀ i, Odd (route m i).1 ∧ Odd (route m i).2) := by
    obtain ⟨hb,hf,_⟩ := wickTreeLoopRoute_spec f.blackVertex f.whiteVertex σ 0 hc e hedge charge hcharge m
    exact ⟨(hcon _).mpr hb,hf,hrouteOdd m hm⟩
  have hu (p : Fin q → ℤ × ℤ) (hp : conserving p) (_ : ∀ i, Odd (p i).1 ∧ Odd (p i).2) :
      route (p ∘ fun j => e (.inr j)) = p := by
    obtain ⟨_,_,huniq⟩ := wickTreeLoopRoute_spec f.blackVertex f.whiteVertex σ 0 hc e hedge charge hcharge
      (p ∘ fun j => e (.inr j))
    exact (huniq p ((hcon _).mp hp) (fun _ => rfl)).symm
  have hconnected : G.reachableSetoid = ⊤ :=
    Setoid.ext fun v w => iff_true_intro (hc.preconnected v w)
  have hsum := OrderedModeExpansion.Conserves.boundaryWeight_shell_eq_constrained
    W hW g n L j a E σ ext
  dsimp only [G, f, u] at hconnected
  rw [ite_eq_left hconnected] at hsum
  exact hsum.trans (sum_conservingLines_eq_routedLineSum c0 L (fun j => e (.inr j))
    conserving route hr hu (wickModeLineWeight W L u a E σ (g L) ext))

end TiltedIsing.Impl.Reference.GMT20Parameters
