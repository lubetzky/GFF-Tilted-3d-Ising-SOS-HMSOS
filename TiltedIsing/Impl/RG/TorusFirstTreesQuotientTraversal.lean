-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.RG.FirstTreesSupportTraversal
import Mathlib.Tactic

/-! # A covering route in the quotient spatial norm

A route pays each edge at most twice, as in Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Theorem 5.15 [`thm:torus-first-step`]. The route keeps the occurrence labels while its edge
cost uses the quotient positions.
-/

@[expose] public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Length of a finite route with a specified edge cost. -/
noncomputable def torusFirstTreesRouteCost {A : Type*} (cost : A → A → ℝ) : List A → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: l => cost x y + torusFirstTreesRouteCost cost (y :: l)

private theorem route_insert_trip {A : Type*} (cost : A → A → ℝ)
    (hsym : ∀ x y, cost x y = cost y x) (l r : List A) (x y : A) :
    torusFirstTreesRouteCost cost (l ++ x :: y :: x :: r) =
      torusFirstTreesRouteCost cost (l ++ x :: r) + 2 * cost x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, torusFirstTreesRouteCost]
    rw [hsym y x]
    ring
  | cons u l ih =>
    cases l with
    | nil =>
      change cost u x + torusFirstTreesRouteCost cost (x :: y :: x :: r) =
        cost u x + torusFirstTreesRouteCost cost (x :: r) + 2 * cost x y
      simpa only [List.nil_append, ← add_assoc] using congrArg (cost u x + ·) ih
    | cons v l =>
      change cost u v + torusFirstTreesRouteCost cost ((v :: l) ++ x :: y :: x :: r) =
        cost u v + torusFirstTreesRouteCost cost ((v :: l) ++ x :: r) + 2 * cost x y
      rw [ih, ← add_assoc]

/-- A detour adds one specified vertex to a route at twice its incident
edge cost. All existing visits remain. -/
theorem torusFirstTrees_route_add_visit {A : Type*} (cost : A → A → ℝ)
    (hsym : ∀ x y, cost x y = cost y x) (l : List A)
    (x y : A) (hx : x ∈ l) :
    ∃ r : List A, (∀ z, z ∈ r ↔ z = y ∨ z ∈ l) ∧
      torusFirstTreesRouteCost cost r = torusFirstTreesRouteCost cost l + 2 * cost x y := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  refine ⟨s ++ x :: y :: x :: t, ?_, route_insert_trip cost hsym s t x y⟩
  intro z
  simp only [List.mem_append, List.mem_cons]
  tauto

/-- Every finite connected occurrence graph admits a covering route
whose cost is at most twice the total positive edge cost. -/
theorem torusFirstTrees_coveringRoute_le_twiceGraph
    {A : Type*} [Fintype A] (G : SimpleGraph A) (hG : G.Connected)
    (cost : A → A → ℝ) (hsym : ∀ x y, cost x y = cost y x)
    (hn : ∀ x y, 0 ≤ cost x y) :
    ∃ l : List A, (∀ x, x ∈ l) ∧
      torusFirstTreesRouteCost cost l ≤
        2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨cost, hsym⟩ e := by
  let edge := Sym2.lift ⟨cost, hsym⟩
  have he (e : Sym2 A) : 0 ≤ edge e := by
    induction e using Sym2.inductionOn
    exact hn _ _
  let within (U : Finset A) := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)
  let mass (U : Finset A) := ∑ e ∈ within U, edge e
  let good (U : Finset A) : Prop := U.Nonempty ∧ ∃ l : List A,
    (∀ x, x ∈ l ↔ x ∈ U) ∧ torusFirstTreesRouteCost cost l ≤ 2 * mass U
  let candidates := (Finset.univ : Finset (Finset A)).filter good
  obtain ⟨root⟩ := hG.nonempty
  have hbase : {root} ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, [root], by simp, ?_⟩
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => he e)
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨{root}, hbase⟩
  obtain ⟨hne, l, hcover, hl⟩ := (Finset.mem_filter.mp hU).2
  have hfull : U = Finset.univ := by
    by_contra hproper
    obtain ⟨x, hx, y, hy, hxy⟩ := firstTreeSupport_cross_edge G hG U hne hproper
    obtain ⟨r, hr, hcost⟩ := torusFirstTrees_route_add_visit cost hsym l x y ((hcover x).mpr hx)
    let e : Sym2 A := s(x,y)
    have hGedge : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    have hold : e ∉ within U := fun h =>
      hy ((Finset.mem_filter.mp h).2 y (by simp [e]))
    have hsub : insert e (within U) ⊆ within (insert y U) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · refine Finset.mem_filter.mpr ⟨hGedge, fun z hz => ?_⟩
        have hz' : z = x ∨ z = y := by simpa [e] using hz
        rcases hz' with rfl | rfl
        · exact Finset.mem_insert_of_mem hx
        · exact Finset.mem_insert_self _ _
      · obtain ⟨haG, haU⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haG, fun z hz => Finset.mem_insert_of_mem (haU z hz)⟩
    have hm : mass U + cost x y ≤ mass (insert y U) := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => he a)
      simpa only [Finset.sum_insert hold, edge, e, Sym2.lift_mk, mass, add_comm] using hs
    have hnew : insert y U ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, r, ?_, ?_⟩
      · intro z
        rw [hr, hcover, Finset.mem_insert]
      · rw [hcost]
        linarith
    have h := hmax _ hnew
    rw [Finset.card_insert_of_notMem hy] at h
    omega
  refine ⟨l, fun x => (hcover x).mpr (hfull.symm ▸ Finset.mem_univ x), hl.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => he e))
    (by norm_num)

private theorem routeCost_cons_sublist {A : Type*} (cost : A → A → ℝ)
    (hn : ∀ x y, 0 ≤ cost x y) (ht : ∀ x y z, cost x z ≤ cost x y + cost y z)
    (a : A) {l r : List A} (h : l.Sublist r) :
    torusFirstTreesRouteCost cost (a :: l) ≤ torusFirstTreesRouteCost cost (a :: r) := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons b h ih =>
    apply (ih a).trans
    rename_i r
    cases r with
    | nil => simpa [torusFirstTreesRouteCost] using hn a b
    | cons c r =>
      change cost a c + torusFirstTreesRouteCost cost (c :: r) ≤
        cost a b + (cost b c + torusFirstTreesRouteCost cost (c :: r))
      linarith [ht a b c]
  | cons_cons b h ih =>
    simpa only [torusFirstTreesRouteCost] using add_le_add_right (ih b) (cost a b)

/-- Removing internal visits is paid by the triangle inequality, with
no change to the original quotient position of any retained label. -/
theorem torusFirstTrees_routeCost_sublist {A : Type*} (cost : A → A → ℝ)
    (hn : ∀ x y, 0 ≤ cost x y) (ht : ∀ x y z, cost x z ≤ cost x y + cost y z)
    {l r : List A} (h : l.Sublist r) :
    torusFirstTreesRouteCost cost l ≤ torusFirstTreesRouteCost cost r := by
  induction h with
  | slnil => exact le_rfl
  | cons b h ih =>
    apply ih.trans
    rename_i r
    cases r with
    | nil => exact le_rfl
    | cons c r =>
      exact le_add_of_nonneg_left (hn b c)
  | cons_cons b h _ => exact routeCost_cons_sublist cost hn ht b h

private theorem listFinset_cost_le {A : Type*} [DecidableEq A] (f : A → ℝ) (hn : ∀ a, 0 ≤ f a)
    (l : List A) :
    (∑ a ∈ l.toFinset, f a) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ l.toFinset
    · simpa only [List.toFinset_cons, Finset.insert_eq_of_mem ha, List.map_cons,
        List.sum_cons] using ih.trans (le_add_of_nonneg_left (hn a))
    · simpa only [List.toFinset_cons, Finset.sum_insert ha, List.map_cons,
        List.sum_cons] using add_le_add_right ih (f a)

private theorem routeEdges_length {A : Type*} (cost : A → A → ℝ)
    (hs : ∀ x y, cost x y = cost y x) (l : List A) :
    ((firstTreeRouteEdges l).map (Sym2.lift ⟨cost, hs⟩)).sum =
      torusFirstTreesRouteCost cost l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      simpa only [firstTreeRouteEdges_cons_cons, torusFirstTreesRouteCost,
        List.map_cons, List.sum_cons, Sym2.lift_mk] using congrArg (cost x y + ·) ih

private theorem routeCost_map {A X : Type*} (cost : X → X → ℝ)
    (f : A → X) (l : List A) :
    torusFirstTreesRouteCost cost (l.map f) =
      torusFirstTreesRouteCost (fun x y => cost (f x) (f y)) l := by
  induction l using torusFirstTreesRouteCost.induct with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y l ih =>
    change cost (f x) (f y) + torusFirstTreesRouteCost cost ((y::l).map f) =
      cost (f x) (f y) + torusFirstTreesRouteCost (fun x y => cost (f x) (f y)) (y::l)
    rw [ih]

private theorem routeCost_nonneg {A : Type*} (cost : A → A → ℝ)
    (hn : ∀ x y, 0 ≤ cost x y) (l : List A) : 0 ≤ torusFirstTreesRouteCost cost l := by
  induction l using torusFirstTreesRouteCost.induct with
  | case1 => exact le_rfl
  | case2 _ => exact le_rfl
  | case3 _ _ _ ih => exact add_nonneg (hn _ _) ih

private theorem subgraph_edgeFinset_subset_route {A : Type*} [Fintype A]
    (r : List A) (T : SimpleGraph A) (hT : T ≤ firstTreeRouteGraph r) :
    T.edgeFinset ⊆ (firstTreeRouteEdges r).toFinset := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : T.Adj x y := by simpa using he
    have hRoute : (firstTreeRouteGraph r).Adj x y := hT hxy
    have hEdge : s(x,y) ∈ firstTreeRouteEdges r := hRoute.2
    exact List.mem_toFinset.mpr hEdge

private theorem route_exists_tree_le {A : Type*} [Fintype A] [Nonempty A]
    (cost : A → A → ℝ) (hs : ∀ x y, cost x y = cost y x) (hn : ∀ x y, 0 ≤ cost x y)
    (r : List A) (hr : ∀ x, x ∈ r) :
    ∃ T : SimpleGraph A, T.IsTree ∧
      (∑ e ∈ T.edgeFinset, Sym2.lift ⟨cost, hs⟩ e) ≤ torusFirstTreesRouteCost cost r := by
  obtain ⟨T, hTG, hT⟩ := (firstTreeRouteGraph_connected r hr).exists_isTree_le
  let ec := Sym2.lift ⟨cost, hs⟩
  have he (e : Sym2 A) : 0 ≤ ec e := by
    induction e using Sym2.inductionOn
    exact hn _ _
  have hsub := subgraph_edgeFinset_subset_route r T hTG
  have hc : (∑ e ∈ T.edgeFinset, ec e) ≤ ∑ e ∈ (firstTreeRouteEdges r).toFinset, ec e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => he e)
  have hl := listFinset_cost_le ec he (firstTreeRouteEdges r)
  refine ⟨T, hT, ?_⟩
  change (∑ e ∈ T.edgeFinset, ec e) ≤ _
  exact hc.trans (hl.trans_eq (routeEdges_length cost hs r))

private theorem quotientTreeLength_le_typed_route {A : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : A → (ℤ × ℤ) ⧸ Γ)
    (S : Finset A) (hS : S.Nonempty) (r : List {x // x ∈ S}) (hr : ∀ x, x ∈ r) :
    torusFirstTreesQuotientTreeLength Γ position S ≤
      torusFirstTreesRouteCost (fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position x) (position y)) (r.map Subtype.val) := by
  let cost (x y : A) := torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
  letI : Nonempty {x // x ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨T, hT, hc⟩ := route_exists_tree_le (fun x y => cost x.val y.val)
    (fun _ _ => torusFirstTrees_quotientEdgeCost_comm _ _ _)
    (fun _ _ => Real.sqrt_nonneg _) r hr
  apply (torusFirstTrees_quotientTreeLength_le_cost Γ position S T hT).trans
  rw [routeCost_map]
  exact hc

/-- A route that visits the target labels bounds the true quotient
spanning-tree length of those labels. Other visits can be omitted. -/
theorem torusFirstTrees_quotientTreeLength_le_route {A : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : A → (ℤ × ℤ) ⧸ Γ)
    (S : Finset A) (hS : S.Nonempty) (route : List A) (hcover : ∀ a ∈ S, a ∈ route) :
    torusFirstTreesQuotientTreeLength Γ position S ≤
      torusFirstTreesRouteCost (fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position x) (position y)) route := by
  let cost (x y : A) := torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
  let q := route.filter (fun x => x ∈ S)
  have hq (x : A) (hx : x ∈ q) : x ∈ S :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  let r : List {x // x ∈ S} := q.attach.map (fun x => ⟨x.val, hq x.val x.property⟩)
  have hr (x : {x // x ∈ S}) : x ∈ r := by
    have hx : x.val ∈ q := List.mem_filter.mpr ⟨hcover x.val x.property, decide_eq_true x.property⟩
    exact List.mem_map.mpr ⟨⟨x.val,hx⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  have hmap : r.map Subtype.val = q := by
    simp only [r, List.map_map, Function.comp_def]
    change q.attach.map Subtype.val = q
    simpa using (List.attach_map_val (l := q) (f := id))
  calc
    _ ≤ torusFirstTreesRouteCost cost (r.map Subtype.val) :=
      quotientTreeLength_le_typed_route Γ position S hS r hr
    _ = torusFirstTreesRouteCost cost q := by rw [hmap]
    _ ≤ torusFirstTreesRouteCost cost route := torusFirstTrees_routeCost_sublist cost
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ _ => torusFirstTrees_quotientEdgeCost_triangle _ _ _ _)
      List.filter_sublist

/-- Attaching the external slots by detours retains every previous
visit. Repeated output labels may give repeated visits and cost no
additional combinatorial factor. -/
theorem torusFirstTrees_route_add_external {A I : Type*}
    (cost : A → A → ℝ) (hsym : ∀ x y, cost x y = cost y x)
    (route : List A) (slots : Finset I) (centre output : I → A)
    (hcentre : ∀ i ∈ slots, centre i ∈ route) :
    ∃ r : List A, (∀ x ∈ route, x ∈ r) ∧
      (∀ i ∈ slots, output i ∈ r) ∧
      torusFirstTreesRouteCost cost r = torusFirstTreesRouteCost cost route +
        2 * ∑ i ∈ slots, cost (centre i) (output i) := by
  induction slots using Finset.induction_on with
  | empty => exact ⟨route, fun _ h => h, by simp, by simp⟩
  | @insert i slots hi ih =>
    obtain ⟨l, hl, hout, hcost⟩ := ih (fun j hj => hcentre j (Finset.mem_insert_of_mem hj))
    obtain ⟨r, hr, hnew⟩ := torusFirstTrees_route_add_visit cost hsym l (centre i)
      (output i) (hl _ (hcentre i (Finset.mem_insert_self _ _)))
    refine ⟨r, fun x hx => (hr x).mpr (Or.inr (hl x hx)), ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hr _).mpr (Or.inl rfl)
      · exact (hr _).mpr (Or.inr (hout j hj))
    · rw [hnew, hcost, Finset.sum_insert hi]
      ring

/-- The input route already pays for source locations in its visited set.
Attaching external legs then bounds the length of the combined support,
including when every field is contracted (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_quotientTreeLength_le_inputRoute_add_marks {A : Type*} {t : ℕ}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : A → (ℤ × ℤ) ⧸ Γ)
    (route : List A) (marks : Finset A) (hmarks : ∀ x ∈ marks, x ∈ route)
    (centre output : Fin t → A) (hcentre : ∀ i, centre i ∈ route) :
    torusFirstTreesQuotientTreeLength Γ position (marks ∪ Finset.univ.image output) ≤
      torusFirstTreesRouteCost (fun x y => torusFirstTreesQuotientEdgeCost Γ (position x) (position y))
        route + 2 * ∑ i : Fin t, torusFirstTreesQuotientEdgeCost Γ
          (position (centre i)) (position (output i)) := by
  let cost (x y : A) := torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
  let S := marks ∪ Finset.univ.image output
  obtain ⟨r, hin, hr, hcost⟩ := torusFirstTrees_route_add_external cost
    (fun _ _ => torusFirstTrees_quotientEdgeCost_comm _ _ _) route Finset.univ centre output
    (fun i _ => hcentre i)
  have hn := routeCost_nonneg cost (fun _ _ => Real.sqrt_nonneg _) route
  by_cases hS : S.Nonempty
  · change torusFirstTreesQuotientTreeLength Γ position S ≤ _
    rw [← hcost]
    apply torusFirstTrees_quotientTreeLength_le_route Γ position S hS r
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hin x (hmarks x hx)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hr i hi
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change torusFirstTreesQuotientTreeLength Γ position S ≤ _
    rw [he, torusFirstTreesQuotientTreeLength]
    have hset : {r : ℝ | ∃ T : SimpleGraph {x // x ∈ (∅ : Finset A)},
        T.IsTree ∧ r = torusFirstTreesQuotientTreeCost Γ position ∅ T} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨T,hT,_⟩
      obtain ⟨x, hx⟩ := hT.connected.nonempty
      exact Finset.notMem_empty x hx
    rw [hset, Real.sInf_empty]
    exact add_nonneg hn (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Real.sqrt_nonneg _))

/-- A covering route for the inputs plus actual external assignments
pays the quotient spanning-tree length of the external monomial. The
cover covers the centres even when no fast occurrence remains there. -/
theorem torusFirstTrees_quotientTreeLength_le_inputRoute_add_external {A : Type*} {t : ℕ}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : A → (ℤ × ℤ) ⧸ Γ)
    (route : List A) (centre output : Fin t → A)
    (hcentre : ∀ i, centre i ∈ route) :
    torusFirstTreesQuotientTreeLength Γ position (Finset.univ.image output) ≤
      torusFirstTreesRouteCost (fun x y => torusFirstTreesQuotientEdgeCost Γ (position x) (position y))
        route + 2 * ∑ i : Fin t, torusFirstTreesQuotientEdgeCost Γ
          (position (centre i)) (position (output i)) := by
  simpa only [Finset.empty_union] using
    torusFirstTrees_quotientTreeLength_le_inputRoute_add_marks Γ position route ∅
      (fun _ h => (Finset.notMem_empty _ h).elim) centre output hcentre

end TiltedIsing.Impl.RG
