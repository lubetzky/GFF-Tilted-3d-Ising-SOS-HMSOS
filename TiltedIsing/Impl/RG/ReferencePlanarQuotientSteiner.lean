-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferencePlanarPlacedSteinerWeight
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Steiner weights decrease under the quotient projection -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open SimpleGraph

private theorem reachable_map_of_reachable {V W : Type*} {G : SimpleGraph V} (f : V → W)
    {u v : V} (h : G.Reachable u v) : (G.map f).Reachable (f u) (f v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | @cons u v _ huv _ ih =>
    by_cases he : f u = f v
    · exact he ▸ ih
    · have hadj : (G.map f).Adj (f u) (f v) :=
        (SimpleGraph.map_adj' f G _ _).mpr ⟨he, u, v, huv, rfl, rfl⟩
      exact hadj.reachable.trans ih

private theorem steinerTreeCost_image_le {G H : Type*} [PseudoMetricSpace G] [PseudoMetricSpace H]
    [DecidableEq H] (f : G → H) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (Y : Finset G) {T : SimpleGraph {x // x ∈ Y}} (hT : T.IsTree) :
    ∃ U : SimpleGraph {x // x ∈ Y.image f}, U.IsTree ∧
      referenceUV_steinerTreeCost (Y.image f) U ≤ referenceUV_steinerTreeCost Y T := by
  classical
  let p : {x // x ∈ Y} → {x // x ∈ Y.image f} := fun x => ⟨f x.val, Finset.mem_image_of_mem _ x.property⟩
  have hp : Function.Surjective p := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨⟨x, hx⟩, rfl⟩
  have hconn : (T.map p).Connected := by
    haveI : Nonempty {x // x ∈ Y} := hT.connected.nonempty
    haveI : Nonempty {x // x ∈ Y.image f} := Nonempty.map p inferInstance
    refine { preconnected := ?_, nonempty := inferInstance }
    intro x y
    obtain ⟨u, rfl⟩ := hp x
    obtain ⟨v, rfl⟩ := hp y
    exact reachable_map_of_reachable p (hT.connected u v)
  obtain ⟨U, hUT, hU⟩ := hconn.exists_isTree_le
  refine ⟨U, hU, ?_⟩
  letI : Fintype T.edgeSet := Fintype.ofFinite _
  letI : Fintype U.edgeSet := Fintype.ofFinite _
  have hpre (e : Sym2 {x // x ∈ Y.image f}) (he : e ∈ U.edgeFinset) :
      ∃ d ∈ T.edgeFinset, Sym2.map p d = e := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have he' : s(x,y) ∈ U.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      have hxy : U.Adj x y := by simpa only [SimpleGraph.mem_edgeSet] using he'
      obtain ⟨_, a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj' p T x y).mp (hUT hxy)
      exact ⟨s(a,b), SimpleGraph.mem_edgeFinset.mpr (by simpa only [SimpleGraph.mem_edgeSet] using hab), by
        rw [Sym2.map_mk, ha, hb]⟩
  let pre (e : {e // e ∈ U.edgeFinset}) := (hpre e.val e.property).choose
  have hpre_mem (e : {e // e ∈ U.edgeFinset}) : pre e ∈ T.edgeFinset :=
    (hpre e.val e.property).choose_spec.1
  have hpre_val (e : {e // e ∈ U.edgeFinset}) : Sym2.map p (pre e) = e.val :=
    (hpre e.val e.property).choose_spec.2
  let E : {e // e ∈ U.edgeFinset} ↪ Sym2 {x // x ∈ Y} :=
    ⟨pre, fun a b h => Subtype.ext (by rw [← hpre_val a, ← hpre_val b, h])⟩
  have he (d : Sym2 {x // x ∈ Y}) :
      referenceUV_steinerEdgeCost (Y.image f) (Sym2.map p d) ≤ referenceUV_steinerEdgeCost Y d := by
    induction d using Sym2.inductionOn with
    | _ a b => exact Real.sqrt_le_sqrt (hf a.val b.val)
  unfold referenceUV_steinerTreeCost
  change (∑ d ∈ U.edgeFinset, referenceUV_steinerEdgeCost _ d) ≤
    ∑ d ∈ T.edgeFinset, referenceUV_steinerEdgeCost _ d
  calc
    _ = ∑ e ∈ U.edgeFinset.attach, referenceUV_steinerEdgeCost (Y.image f) e.val :=
      (Finset.sum_attach _ _).symm
    _ ≤ ∑ e ∈ U.edgeFinset.attach, referenceUV_steinerEdgeCost Y (pre e) :=
      Finset.sum_le_sum fun e _ => by
        rw [← hpre_val e]
        exact he (pre e)
    _ = ∑ d ∈ U.edgeFinset.attach.map E, referenceUV_steinerEdgeCost Y d :=
      (Finset.sum_map U.edgeFinset.attach E (referenceUV_steinerEdgeCost Y)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro d hd; obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hd; exact hpre_mem e)
      (fun d _ _ => by induction d using Sym2.inductionOn; exact Real.sqrt_nonneg _)

/-- A nonexpanding map can identify vertices. Project the finite extension
and take a spanning tree of its connected image to obtain the same weight
bound as for an injective projection. -/
theorem referencePlanar_steinerWeight_image_le {G H : Type*}
    [PseudoMetricSpace G] [PseudoMetricSpace H] [DecidableEq H]
    (f : G → H) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (X : Finset G) (hX : X.Nonempty) (κ : ℝ) (hκ : 0 ≤ κ) :
    referenceUV_steinerWeight κ (X.image f) ≤ referenceUV_steinerWeight κ X := by
  have hlen : referenceUV_steinerLength (X.image f) ≤ referenceUV_steinerLength X := by
    letI : Nonempty {x // x ∈ X} := ⟨⟨hX.choose, hX.choose_spec⟩⟩
    obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := {x // x ∈ X})).exists_isTree_le
    have hne : (referenceUV_steinerCosts X).Nonempty := ⟨_, X, le_rfl, T, hT, rfl⟩
    unfold referenceUV_steinerLength
    apply le_csInf hne
    rintro _ ⟨Y, hXY, V, hV, rfl⟩
    obtain ⟨U, hU, hle⟩ := steinerTreeCost_image_le f hf Y hV
    have hm : referenceUV_steinerTreeCost (Y.image f) U ∈ referenceUV_steinerCosts (X.image f) :=
      ⟨Y.image f, Finset.image_subset_image hXY, U, hU, rfl⟩
    exact (csInf_le (steinerCosts_bddBelow _) hm).trans hle
  have hdiam : Metric.diam (↑(X.image f) : Set H) ≤ Metric.diam (↑X : Set G) := by
    rw [Finset.coe_image]
    refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hf x y).trans (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy)
  unfold referenceUV_steinerWeight
  gcongr

/-- Projecting the scaled positions onto the square torus can only
decrease the Steiner weight, even when several projected slots coincide. -/
theorem referencePlanar_torusSteinerWeight_le_planar
    {I : Type*} [Fintype I] [Nonempty I] (L : ℝ) [Fact (0 < L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ x ≤
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ x) := by
  classical
  have hf (x y : ℝ × ℝ) : dist (referenceUV_toSquareTorus L x) (referenceUV_toSquareTorus L y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← referencePlanar_toSquareTorus_sub]
    exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  apply ENNReal.ofReal_le_ofReal
  have he : Finset.univ.image (fun i => referenceUV_toSquareTorus L (x i)) =
      (Finset.univ.image x).image (referenceUV_toSquareTorus L) := by
    simp only [Finset.image_image, Function.comp_def]
  rw [he]
  exact referencePlanar_steinerWeight_image_le (referenceUV_toSquareTorus L) hf _
    (Finset.univ_nonempty.image _) κ hκ

/-- Wrapping at side length `L` commutes with evaluating the spatial
weight on the torus at side length `s * L`. -/
theorem referencePlanar_scaledTorusSteinerWeight_wrap
    {I : Type*} [Fintype I] (L s : ℝ) [Fact (0 < L)] [Fact (0 < s * L)]
    (κ : ℝ) (j : I) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight (s*L) κ (fun i => s • referenceUV_wrapReanchor L j x i) =
      referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i) := by
  let y := fun i => s • x i
  refine Eq.trans ?_ (referenceUV_torusSteinerWeight_wrap (s*L) κ j y)
  unfold referenceUV_torusSteinerWeight
  apply congrArg (ENNReal.ofReal ∘ referenceUV_steinerTupleWeight κ)
  funext i
  let n := referenceUV_wrapImages L j x i
  have h := referenceUV_wrapReanchor_apply_eq_add_image L j x i
  change referenceUV_wrapReanchor L j x i = (x i - x j) + referenceUV_imageDisplacement L n at h
  have hs : s • referenceUV_imageDisplacement L n = referenceUV_imageDisplacement (s*L) n := by
    apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_assoc]
  change referenceUV_toSquareTorus (s*L) (s • referenceUV_wrapReanchor L j x i) = _
  rw [h, smul_add, hs, referenceUV_toSquareTorus_add_image, smul_sub]
  exact (referenceUV_squareCellLift_quotient (s*L) _).symm

/-- A test with the scaled torus weight pulls back to the central and
noncentral planar charts with the ordinary planar weight. -/
theorem referencePlanar_scaledTorusSteinerWeight_wrap_le_planar
    {I : Type*} [Fintype I] [Nonempty I] (L s : ℝ) [Fact (0 < L)] [Fact (0 < s * L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (j : I) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight (s*L) κ (fun i => s • referenceUV_wrapReanchor L j x i) ≤
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => s • x i)) := by
  rw [referencePlanar_scaledTorusSteinerWeight_wrap]
  exact referencePlanar_torusSteinerWeight_le_planar (s*L) κ hκ _

/-- A bounded weighted test on the output torus chart has the product
majorant needed on both lifted charts of a placed shell history. -/
theorem referencePlanar_scaledWrappedTest_le_placedTree
    {r : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
    {O : Type*} [Fintype O] [Nonempty O]
    (L s κ : ℝ) [Fact (0 < L)] [Fact (0 < s * L)] (hκ : 0 ≤ κ)
    (root : Fin (r+1)) (rank : Fin (r+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (v : ∀ i, J i → ℝ × ℝ) (z : Fin (r+1) → ℝ × ℝ) (out : O → Σ i, J i)
    (a : ∀ i : {i : Fin (r+1) // i ≠ root}, J (p i))
    (b : ∀ i : {i : Fin (r+1) // i ≠ root}, J i.val)
    (fwd : {i : Fin (r+1) // i ≠ root} → Bool)
    (j : O) (F : (O → ℝ × ℝ) → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)) :
    let x (i : Fin (r+1)) (k : J i) := v i k + z i
    let D i := if fwd i then x i.val (b i) - x (p i) (a i) else x (p i) (a i) - x i.val (b i)
    let W (i : Fin (r+1)) := referenceUV_steinerWeight κ (Finset.univ.image fun k => s • v i k)
    let y := fun i => x (out i).1 (out i).2
    ‖F (referenceUV_wrapReanchor L j y)‖ ≤
      (K * ∏ i, W i) * ∏ i, referenceUV_steinerEdgeWeight κ (s • D i) (0 : ℝ × ℝ) := by
  classical
  intro x D W y
  let R := (∏ i, W i) * ∏ i, referenceUV_steinerEdgeWeight κ (s • D i) (0 : ℝ × ℝ)
  have hr₀ : 0 ≤ R := by
    dsimp only [R, W, referenceUV_steinerWeight, referenceUV_steinerEdgeWeight]
    positivity
  have ht : referenceUV_steinerTupleWeight κ (fun i => s • y i) ≤ R := by
    dsimp only [referenceUV_steinerTupleWeight, y, R]
    exact referencePlanar_placedSteinerWeight_le_tree κ s hκ root rank hr p hp v z out a b fwd
  have h := (hF (referenceUV_wrapReanchor L j y)).trans
    (mul_le_mul' le_rfl (referencePlanar_scaledTorusSteinerWeight_wrap_le_planar L s κ hκ j y))
  have hR : 0 ≤ (K * ∏ i, W i) * ∏ i, referenceUV_steinerEdgeWeight κ (s • D i) (0 : ℝ × ℝ) := by
    rw [mul_assoc]
    exact mul_nonneg hK hr₀
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [mul_assoc, ENNReal.ofReal_mul hK, ofReal_norm]
  exact h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ht))

end TiltedIsing.Impl.RG
