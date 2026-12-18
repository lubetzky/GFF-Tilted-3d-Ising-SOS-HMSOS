-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Existence

import Mathlib.Tactic

/-!
# Route B, (iii), plane side: finite resampling of a plane matching in a finite region

For a finite set `S` of triangles, an assignment `ξ` on `S` and a function `y` on the triangles,
`input3Splice S ξ y` is `y` with `ξ` written into `S`.  If `y` is a plane matching, the spliced
function is again a plane matching exactly when the matching condition holds at the triangles of
the closed neighbourhood `input3Nbhd S` (`input3SpliceMatching_iff`).  The right-hand integrand of
the frozen `IsDimerGibbsMeasure` is then the finite ratio `input3CondMean` (`input3_tsum_eq`), a
locally constant function of `y` (`input3Density_eq_of_eq_on`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators Topology Classical
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The closed neighbourhood of a finite set of triangles: the set and all its lozenge neighbours. -/
def input3Nbhd (T : Finset HexVertex) : Finset HexVertex :=
  T ∪ (T ×ˢ (Finset.univ : Finset (Fin 3))).image (fun p => lozengeNeighbor p.1 p.2)

theorem mem_input3Nbhd {T : Finset HexVertex} {u : HexVertex} :
    u ∈ input3Nbhd T ↔ u ∈ T ∨ ∃ v ∈ T, ∃ i : Fin 3, lozengeNeighbor v i = u := by
  simp only [input3Nbhd, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨v, i⟩, hv, h⟩
    exact ⟨v, hv, i, h⟩
  · rintro ⟨v, hv, i, h⟩
    exact ⟨⟨v, i⟩, hv, h⟩

theorem subset_input3Nbhd (T : Finset HexVertex) : T ⊆ input3Nbhd T :=
  fun _ hu => mem_input3Nbhd.2 (Or.inl hu)

theorem lozengeNeighbor_mem_input3Nbhd {T : Finset HexVertex} {v : HexVertex} (hv : v ∈ T)
    (i : Fin 3) : lozengeNeighbor v i ∈ input3Nbhd T :=
  mem_input3Nbhd.2 (Or.inr ⟨v, hv, i, rfl⟩)

/-- If a neighbour of `v` lies in `T` then `v` lies in the closed neighbourhood of `T`. -/
theorem mem_input3Nbhd_of_neighbor_mem {T : Finset HexVertex} {v : HexVertex} {i : Fin 3}
    (h : lozengeNeighbor v i ∈ T) : v ∈ input3Nbhd T :=
  mem_input3Nbhd.2 (Or.inr ⟨_, h, i, lozengeNeighbor_involutive i v⟩)

/-- `y` with the assignment `ξ` written into `S`. -/
def input3Splice (S : Finset HexVertex) (ξ : S → Fin 3) (y : HexVertex → Fin 3) :
    HexVertex → Fin 3 :=
  fun v => if h : v ∈ S then ξ ⟨v, h⟩ else y v

theorem input3Splice_of_mem {S : Finset HexVertex} (ξ : S → Fin 3) (y : HexVertex → Fin 3)
    {v : HexVertex} (hv : v ∈ S) : input3Splice S ξ y v = ξ ⟨v, hv⟩ := by
  simp [input3Splice, hv]

theorem input3Splice_of_not_mem {S : Finset HexVertex} (ξ : S → Fin 3) (y : HexVertex → Fin 3)
    {v : HexVertex} (hv : v ∉ S) : input3Splice S ξ y v = y v := by
  simp [input3Splice, hv]

/-- The matching condition of the spliced function, tested on the closed neighbourhood of `S`. -/
def Input3SpliceMatching (S : Finset HexVertex) (ξ : S → Fin 3) (y : HexVertex → Fin 3) : Prop :=
  ∀ v ∈ input3Nbhd S, input3Splice S ξ y (lozengeNeighbor v (input3Splice S ξ y v)) =
    input3Splice S ξ y v

theorem quotientHex_bot_eq {v w : HexVertex}
    (h : quotientHex (⊥ : AddSubgroup HexCoord) v = quotientHex ⊥ w) : v = w := by
  simp only [quotientHex, Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_bot,
    sub_eq_zero] at h
  exact Prod.ext h.1 h.2

/-- A function with the matching property is a plane matching. -/
def input3MkMatching (y : HexVertex → Fin 3) (hy : ∀ v, y (lozengeNeighbor v (y v)) = y v) :
    PlaneHoneycombMatching :=
  ⟨y, fun v w h => by rw [quotientHex_bot_eq h], hy⟩

/-- The spliced function of a plane matching is a matching iff the condition holds near `S`. -/
theorem input3SpliceMatching_iff (S : Finset HexVertex) (ξ : S → Fin 3)
    (M : PlaneHoneycombMatching) :
    (∀ v, input3Splice S ξ M.val (lozengeNeighbor v (input3Splice S ξ M.val v)) =
      input3Splice S ξ M.val v) ↔ Input3SpliceMatching S ξ M.val := by
  refine ⟨fun h v _ => h v, fun h v => ?_⟩
  by_cases hv : v ∈ input3Nbhd S
  · exact h v hv
  · have hvS : v ∉ S := fun h' => hv (subset_input3Nbhd S h')
    have hu : lozengeNeighbor v (M.val v) ∉ S := fun h' => hv (mem_input3Nbhd_of_neighbor_mem h')
    rw [input3Splice_of_not_mem ξ _ hvS, input3Splice_of_not_mem ξ _ hu]
    exact M.property.2 v

/-- The local Boltzmann weight of an assignment: the product of the black weights in `S`. -/
noncomputable def input3LocalWeight (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ : S → Fin 3) : ℝ :=
  ∏ v : S, if v.1.2 then planeOrientationWeight w (ξ v) else 1

theorem input3LocalWeight_pos (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ : S → Fin 3) : 0 < input3LocalWeight w S ξ := by
  unfold input3LocalWeight
  refine Finset.prod_pos fun v _ => ?_
  split_ifs
  · exact planeOrientationWeight_pos w _
  · exact one_pos

theorem planeMatchingLocalWeight_eq (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (N : PlaneHoneycombMatching) :
    planeMatchingLocalWeight w S N = input3LocalWeight w S (fun v => N.val v.1) := by
  unfold planeMatchingLocalWeight input3LocalWeight
  exact (Finset.prod_coe_sort S (fun v => if v.2 then planeOrientationWeight w (N.val v) else 1)).symm

/-- The partition function of the finite resampling at `y`. -/
noncomputable def input3Partition (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (y : HexVertex → Fin 3) : ℝ :=
  ∑ ξ : S → Fin 3, if Input3SpliceMatching S ξ y then input3LocalWeight w S ξ else 0

/-- The conditional probability of the assignment `ξ₀` given `y` off `S`. -/
noncomputable def input3Density (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ₀ : S → Fin 3) (y : HexVertex → Fin 3) : ℝ :=
  if Input3SpliceMatching S ξ₀ y then input3LocalWeight w S ξ₀ / input3Partition w S y else 0

/-- The finite conditional mean of an observable of `M|_S`. -/
noncomputable def input3CondMean (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (f : (S → Fin 3) → ℝ) (y : HexVertex → Fin 3) : ℝ :=
  ∑ ξ : S → Fin 3, f ξ * input3Density w S ξ y

/-- The frozen `tsum` over matchings agreeing with `M` off `S` is a finite sum over assignments. -/
theorem input3_tsum_eq (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (M : PlaneHoneycombMatching) (g : (S → Fin 3) → ℝ) :
    ∑' N : PlaneHoneycombMatching,
        (if ∀ v, v ∉ S → N.val v = M.val v then
          planeMatchingLocalWeight w S N * g (fun v => N.val v.1) else 0) =
      ∑ ξ : S → Fin 3,
        if Input3SpliceMatching S ξ M.val then input3LocalWeight w S ξ * g ξ else 0 := by
  let F : PlaneHoneycombMatching → ℝ := fun N =>
    if ∀ v, v ∉ S → N.val v = M.val v then
      planeMatchingLocalWeight w S N * g (fun v => N.val v.1) else 0
  let Adm := {ξ : S → Fin 3 // Input3SpliceMatching S ξ M.val}
  let Φ : Adm → PlaneHoneycombMatching := fun ξ =>
    input3MkMatching (input3Splice S ξ.1 M.val)
      ((input3SpliceMatching_iff S ξ.1 M).2 ξ.2)
  have hΦval : ∀ ξ : Adm, (Φ ξ).val = input3Splice S ξ.1 M.val := fun _ => rfl
  have hΦinj : Function.Injective Φ := by
    intro ξ ξ' h
    apply Subtype.ext
    funext v
    have := congrFun (congrArg Subtype.val h) v.1
    rw [hΦval, hΦval, input3Splice_of_mem _ _ v.2, input3Splice_of_mem _ _ v.2] at this
    exact this
  have hsupp : Function.support F ⊆ Set.range Φ := by
    intro N hN
    have hN' : ∀ v, v ∉ S → N.val v = M.val v := by
      by_contra hcon
      exact hN (by simp only [F, hcon, ↓reduceIte])
    have hsp : N.val = input3Splice S (fun v => N.val v.1) M.val := by
      funext v
      by_cases hv : v ∈ S
      · rw [input3Splice_of_mem _ _ hv]
      · rw [input3Splice_of_not_mem _ _ hv, hN' v hv]
    have hadm : Input3SpliceMatching S (fun v => N.val v.1) M.val := by
      rw [← input3SpliceMatching_iff S _ M, ← hsp]
      exact N.property.2
    refine ⟨⟨fun v => N.val v.1, hadm⟩, ?_⟩
    apply Subtype.ext
    rw [hΦval]
    exact hsp.symm
  rw [← hΦinj.tsum_eq hsupp, tsum_fintype]
  have hterm : ∀ ξ : Adm, F (Φ ξ) = input3LocalWeight w S ξ.1 * g ξ.1 := by
    intro ξ
    have hfun : (fun v : S => (Φ ξ).val v.1) = ξ.1 := by
      funext v
      rw [hΦval, input3Splice_of_mem _ _ v.2]
    have hcond : ∀ v, v ∉ S → (Φ ξ).val v = M.val v := fun v hv => by
      rw [hΦval, input3Splice_of_not_mem _ _ hv]
    simp only [F, eq_true hcond, ↓reduceIte, planeMatchingLocalWeight_eq, hfun]
  simp_rw [hterm]
  rw [← Finset.sum_subtype (Finset.univ.filter fun ξ : S → Fin 3 => Input3SpliceMatching S ξ M.val)
    (by intro ξ; simp) (fun ξ => input3LocalWeight w S ξ * g ξ), Finset.sum_filter]

/-! ### Locality and continuity -/

theorem input3Splice_congr {S : Finset HexVertex} {ξ : S → Fin 3} {T : Finset HexVertex}
    {y y' : HexVertex → Fin 3} (h : ∀ x ∈ T, y x = y' x) {x : HexVertex} (hx : x ∈ T) :
    input3Splice S ξ y x = input3Splice S ξ y' x := by
  by_cases hS : x ∈ S
  · rw [input3Splice_of_mem _ _ hS, input3Splice_of_mem _ _ hS]
  · rw [input3Splice_of_not_mem _ _ hS, input3Splice_of_not_mem _ _ hS, h x hx]

/-- The splice-matching condition at `ξ` depends only on `y` on the second neighbourhood of `S`. -/
theorem input3SpliceMatching_congr {S : Finset HexVertex} {ξ : S → Fin 3}
    {y y' : HexVertex → Fin 3} (h : ∀ x ∈ input3Nbhd (input3Nbhd S), y x = y' x) :
    Input3SpliceMatching S ξ y ↔ Input3SpliceMatching S ξ y' := by
  have key : ∀ {y y' : HexVertex → Fin 3}, (∀ x ∈ input3Nbhd (input3Nbhd S), y x = y' x) →
      Input3SpliceMatching S ξ y → Input3SpliceMatching S ξ y' := by
    intro y y' h hy v hv
    have h1 := input3Splice_congr (S := S) (ξ := ξ) h (subset_input3Nbhd _ hv)
    have h2 := input3Splice_congr (S := S) (ξ := ξ) h
      (lozengeNeighbor_mem_input3Nbhd hv (input3Splice S ξ y v))
    rw [← h1, ← h2]
    exact hy v hv
  exact ⟨key h, key (fun x hx => (h x hx).symm)⟩

theorem input3Partition_congr (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    {y y' : HexVertex → Fin 3} (h : ∀ x ∈ input3Nbhd (input3Nbhd S), y x = y' x) :
    input3Partition w S y = input3Partition w S y' := by
  unfold input3Partition
  simp only [fun ξ => input3SpliceMatching_congr (S := S) (ξ := ξ) h]

theorem input3Density_congr (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ₀ : S → Fin 3) {y y' : HexVertex → Fin 3}
    (h : ∀ x ∈ input3Nbhd (input3Nbhd S), y x = y' x) :
    input3Density w S ξ₀ y = input3Density w S ξ₀ y' := by
  unfold input3Density
  rw [input3Partition_congr w S h]
  simp only [input3SpliceMatching_congr (S := S) (ξ := ξ₀) h]

/-- A function of `M.val` that depends on finitely many coordinates is continuous on plane
matchings. -/
theorem continuous_comp_val_of_eq_on (K : Finset HexVertex) (F : (HexVertex → Fin 3) → ℝ)
    (hF : ∀ y y', (∀ x ∈ K, y x = y' x) → F y = F y') :
    Continuous (fun M : PlaneHoneycombMatching => F M.val) := by
  let ext : (K → Fin 3) → (HexVertex → Fin 3) := fun η x => if h : x ∈ K then η ⟨x, h⟩ else 0
  have h1 : (fun M : PlaneHoneycombMatching => F M.val) =
      (fun η => F (ext η)) ∘ (fun M : PlaneHoneycombMatching => fun x : K => M.val x.1) := by
    funext M
    apply hF
    intro x hx
    simp [ext, hx]
  rw [h1]
  exact continuous_of_discreteTopology.comp
    (continuous_pi fun x => (continuous_apply x.1).comp continuous_subtype_val)

theorem continuous_input3Density (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ₀ : S → Fin 3) :
    Continuous (fun M : PlaneHoneycombMatching => input3Density w S ξ₀ M.val) :=
  continuous_comp_val_of_eq_on _ _ (fun _ _ h => input3Density_congr w S ξ₀ h)

theorem input3Density_nonneg (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ₀ : S → Fin 3) (y : HexVertex → Fin 3) : 0 ≤ input3Density w S ξ₀ y := by
  unfold input3Density
  split_ifs with h
  · refine div_nonneg (input3LocalWeight_pos w S ξ₀).le ?_
    unfold input3Partition
    exact Finset.sum_nonneg fun ξ _ => by
      split_ifs
      · exact (input3LocalWeight_pos w S ξ).le
      · exact le_rfl
  · exact le_rfl

end TiltedIsing.Impl.Dimers

end
