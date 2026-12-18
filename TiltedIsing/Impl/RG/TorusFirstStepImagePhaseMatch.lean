-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
public import TiltedIsing.Impl.RG.TorusFirstStepImageBulkBBF
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Equal word phases on the torus and planar sides

The torus coefficient of a projected canonical tuple
(`torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum`) and the planar
bulk tuple (`torusFirstStep_bulkOrderedTuple_eq_bbfSum_of_patchDet`) are written
in the same patch frame, each with an existential unit phase per input: the
phase of reordering the input's paired-edge word into the patch order (white
slots, then black slots). The comparison of the two expansions (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) needs these phases to be EQUAL, not merely of modulus one.

This file makes the phases explicit.
* `firstTreeExteriorWord_perm_phase_uniform`: the reordering phase of a list
  permutation does not depend on the vectors attached to the letters.
* `firstTreeCanonicalWordPhase L M p`: the reordering phase of the canonical
  planar source word of `p`, defined once for all vector assignments.
* Pair words: a product of two-letter blocks is even, so it is invariant under
  permutations of the blocks (`exteriorPairWord_prod_perm`), and reversing every
  block multiplies it by `(-1)^{#blocks}` (`exteriorPairWord_prod_swap`).
* `torusFirstStep_projectedWord_phase`: the torus word of the projected pattern
  of `p` has reordering phase `(-1)^n · firstTreeCanonicalWordPhase L M p`
  (`n` the number of dimers): both words list the same dimers, the torus word
  black-first and the planar word white-first.
* The explicit-phase versions of the planar and torus patch-frame identities:
  `torusFirstStep_bulkOrderedTuple_eq_bbfSum_canonicalPhase` and
  `torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum_canonicalPhase`.
  The torus phase of input `v` is `(-1)^{n_v}` times the planar phase; the factor
  `(-1)^{n_v}` is the torus patch input sign `torusFirstTreesPatchInputSign`.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

universe u

/-! ### Reordering phases independent of the vectors -/

/-- **Uniform reordering phase.** Reordering a list of exterior generators
multiplies its product by a unit scalar that depends only on the permutation of
the letters, not on the vectors attached to them. -/
theorem firstTreeExteriorWord_perm_phase_uniform {X : Type*} {l₁ l₂ : List X}
    (h : l₁.Perm l₂) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (M : Type u) [AddCommGroup M] [Module ℂ M] (v : X → M),
      (l₁.map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
        z • (l₂.map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod := by
  induction h with
  | nil => exact ⟨1, norm_one, fun M _ _ v => by simp⟩
  | cons x _ ih =>
    obtain ⟨z, hz, he⟩ := ih
    refine ⟨z, hz, fun M _ _ v => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [he M v, mul_smul_comm]
  | swap x y l =>
    refine ⟨-1, by simp, fun M _ _ v => ?_⟩
    simp only [List.map_cons, List.prod_cons, neg_smul, one_smul]
    have he : ExteriorAlgebra.ι ℂ (v y) * ExteriorAlgebra.ι ℂ (v x) =
        -(ExteriorAlgebra.ι ℂ (v x) * ExteriorAlgebra.ι ℂ (v y)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (v y) (v x))
    rw [← mul_assoc, he, neg_mul, mul_assoc]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨z₁, hz₁, he₁⟩ := ih₁
    obtain ⟨z₂, hz₂, he₂⟩ := ih₂
    refine ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, one_mul], fun M _ _ v => ?_⟩
    rw [he₁ M v, he₂ M v, smul_smul]

/-- The reordering phase of the canonical planar source word of a canonical
input into the patch order (white slots, then black slots), chosen once for
all vector assignments. -/
@[expose] noncomputable def firstTreeCanonicalWordPhase (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) : ℂ :=
  Classical.choose (firstTreeExteriorWord_perm_phase_uniform.{0}
    (firstTreeCanonicalSourceWord_perm L M p))

theorem firstTreeCanonicalWordPhase_norm (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) : ‖firstTreeCanonicalWordPhase L M p‖ = 1 :=
  (Classical.choose_spec (firstTreeExteriorWord_perm_phase_uniform.{0}
    (firstTreeCanonicalSourceWord_perm L M p))).1

/-- The defining property of the canonical word phase, for every vector
assignment on the slots. -/
theorem firstTreeCanonicalWordPhase_spec (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) (N : Type) [AddCommGroup N] [Module ℂ N]
    (v : Fin (firstTreeCanonicalInputData L M p).1 × Bool → N) :
    ((firstTreeCanonicalSourceWord L M p).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
      firstTreeCanonicalWordPhase L M p •
        ((List.ofFn (fun i : Fin (firstTreeCanonicalInputData L M p).1 => (i, true)) ++
          List.ofFn (fun i : Fin (firstTreeCanonicalInputData L M p).1 => (i, false))).map
            (fun x => ExteriorAlgebra.ι ℂ (v x))).prod :=
  (Classical.choose_spec (firstTreeExteriorWord_perm_phase_uniform.{0}
    (firstTreeCanonicalSourceWord_perm L M p))).2 N v

/-! ### Words of two-letter blocks -/

/-- A two-letter block commutes with a generator. -/
theorem exteriorPair_comm_ι {M : Type*} [AddCommGroup M] [Module ℂ M] (a b c : M) :
    ExteriorAlgebra.ι ℂ c * (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) =
      (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) * ExteriorAlgebra.ι ℂ c := by
  have hca : ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ a =
      -(ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ c) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c a)
  have hcb : ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ b =
      -(ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ c) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c b)
  rw [← mul_assoc, hca, neg_mul, mul_assoc, hcb, mul_neg, neg_neg, mul_assoc]

/-- Two two-letter blocks commute. -/
theorem exteriorPair_comm {M : Type*} [AddCommGroup M] [Module ℂ M] (a b c d : M) :
    (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) *
        (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) =
      (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) *
        (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) := by
  rw [mul_assoc, exteriorPair_comm_ι, ← mul_assoc, exteriorPair_comm_ι, mul_assoc]

/-- The product of a word of two-letter blocks, one block per element of `l`. -/
theorem exteriorPairWord_prod_cons {Y X M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : X → M) (f g : Y → X) (y : Y) (l : List Y) :
    (((y :: l).flatMap (fun y => [f y, g y])).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
      (ExteriorAlgebra.ι ℂ (v (f y)) * ExteriorAlgebra.ι ℂ (v (g y))) *
        ((l.flatMap (fun y => [f y, g y])).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod := by
  simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- **Block words are invariant under permutations of the blocks.** -/
theorem exteriorPairWord_prod_perm {Y X M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : X → M) (f g : Y → X) {l₁ l₂ : List Y} (h : l₁.Perm l₂) :
    ((l₁.flatMap (fun y => [f y, g y])).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
      ((l₂.flatMap (fun y => [f y, g y])).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod := by
  induction h with
  | nil => rfl
  | cons y _ ih => rw [exteriorPairWord_prod_cons, exteriorPairWord_prod_cons, ih]
  | swap x y l =>
    rw [exteriorPairWord_prod_cons, exteriorPairWord_prod_cons, exteriorPairWord_prod_cons,
      exteriorPairWord_prod_cons]
    conv_lhs => rw [← mul_assoc, exteriorPair_comm, mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Reversing every block.** -/
theorem exteriorPairWord_prod_swap {Y X M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : X → M) (f g : Y → X) (l : List Y) :
    ((l.flatMap (fun y => [g y, f y])).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
      ((-1 : ℂ) ^ l.length) •
        ((l.flatMap (fun y => [f y, g y])).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hs : ExteriorAlgebra.ι ℂ (v (g y)) * ExteriorAlgebra.ι ℂ (v (f y)) =
        -(ExteriorAlgebra.ι ℂ (v (f y)) * ExteriorAlgebra.ι ℂ (v (g y))) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (v (g y)) (v (f y)))
    rw [exteriorPairWord_prod_cons, exteriorPairWord_prod_cons, ih, hs, mul_smul_comm, neg_mul,
      smul_neg, List.length_cons, pow_succ, mul_neg_one, neg_smul]

/-- The list of an injective image of a finite set is a permutation of the
image of its list. -/
theorem finset_image_toList_perm {α β : Type*} [DecidableEq β] (s : Finset α) (k : α → β)
    (hk : Set.InjOn k s) : (s.image k).toList.Perm (s.toList.map k) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) _).mpr
  · intro b
    simp only [Finset.mem_toList, Finset.mem_image, List.mem_map]
  · exact List.Nodup.map_on (fun x hx y hy h => hk (Finset.mem_toList.mp hx)
      (Finset.mem_toList.mp hy) h) (Finset.nodup_toList s)

theorem list_flatMap_congr_mem {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-! ### Endpoints of projected planar dimers -/

/-- The black endpoint of a projected planar dimer is the projection of its
oriented black vertex. -/
theorem torusFirstStep_planarEdgeOrbit_black (T : RGTorusShape) (e : HexVertex × HexVertex) :
    rgBerezinBlackEndpoint (rgPlanarEdgeOrbit T e) =
      quotientHex (rgPeriodLattice T.basis) (blackVertex (firstNodeOrientEdge e).1) := by
  rcases e with ⟨⟨x, b⟩, ⟨z, c⟩⟩
  cases b <;> rfl

/-- The white endpoint of a projected planar dimer is the projection of its
oriented white vertex. -/
theorem torusFirstStep_planarEdgeOrbit_white (T : RGTorusShape) (e : HexVertex × HexVertex)
    (he : honeycomb.Adj e.1 e.2) :
    rgBerezinWhiteEndpoint (rgPlanarEdgeOrbit T e) =
      quotientHex (rgPeriodLattice T.basis) (whiteVertex (firstNodeOrientEdge e).2) := by
  let π := quotientHex (rgPeriodLattice T.basis)
  let o := rgPlanarEdgeOrbit T e
  have hs := torusFirstTrees_projectedEdge_support T e he
  have hmem : rgTorusEdgeWhiteEndpoint o ∈ rgTorusEdgeOrbitSupport o := by
    simp [rgTorusEdgeOrbitSupport]
  rw [hs] at hmem
  have hcol : (rgTorusEdgeWhiteEndpoint o).2 = false := by
    unfold rgTorusEdgeWhiteEndpoint quotientNeighbor
    simp [o.1.2]
  have hend := firstNodeOrientEdge_endpoints he
  change rgTorusEdgeWhiteEndpoint o = π (whiteVertex (firstNodeOrientEdge e).2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hend with h | h <;> rw [h] at hmem <;> simp only at hmem
  · rcases hmem with h' | h'
    · rw [h'] at hcol
      exact absurd hcol (by simp [quotientHex, blackVertex])
    · exact h'
  · rcases hmem with h' | h'
    · exact h'
    · rw [h'] at hcol
      exact absurd hcol (by simp [quotientHex, blackVertex])

/-! ### The torus word of a projected canonical input -/

/-- **The torus word phase is the planar word phase up to `(-1)^n`.** The torus
word of the projected pattern lists every dimer black-first, the canonical planar
source word lists the same dimers white-first, and the patch targets agree; so
the torus reordering phase is `(-1)^n` times the canonical planar phase, for
every vector assignment. -/
theorem torusFirstStep_projectedWord_phase (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    {N : Type} [AddCommGroup N] [Module ℂ N]
    (field : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2 → N) :
    let P := torusFirstTrees_projectPlanarPattern T p.1 hi
    let n := (firstTreeCanonicalInputData L M p).1
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let B (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.black i).val.1, (0 : Fin 2))
    let W (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.white i).val.1, (1 : Fin 2))
    ((torusFirstTreesPatternWord P).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
      ((-1 : ℂ) ^ n * firstTreeCanonicalWordPhase L M p) •
        ((List.ofFn W ++ List.ofFn B).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod := by
  classical
  intro P n ST B W
  let Γ := rgPeriodLattice T.basis
  let π := quotientHex Γ
  let ix := rgBerezinCoordinateIndex T
  let S := (firstTreeCanonicalInputData L M p).2.2
  let E := rgPlanarPatternEdges p.1
  let F (x : HexVertex) : N := field (ix.symm (π x).1, if x.2 then 0 else 1)
  let bV (e : HexVertex × HexVertex) := blackVertex (firstNodeOrientEdge e).1
  let wV (e : HexVertex × HexVertex) := whiteVertex (firstNodeOrientEdge e).2
  let ιF := fun x => ExteriorAlgebra.ι ℂ (F x)
  have hadj (e : HexVertex × HexVertex) (he : e ∈ E) : honeycomb.Adj e.1 e.2 :=
    p.1.1.2.1 e (p.1.2.1.mem_toFinset.mp he)
  -- the torus word as a black-first block word over the planar dimers
  have htorus : ((torusFirstTreesPatternWord P).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
      ((E.toList.flatMap (fun e => [bV e, wV e])).map ιF).prod := by
    let a (e' : RGTorusEdgeOrbit T) := (ix.symm (rgBerezinBlackEndpoint e').1, (0 : Fin 2))
    let b (e' : RGTorusEdgeOrbit T) := (ix.symm (rgBerezinWhiteEndpoint e').1, (1 : Fin 2))
    have hw : torusFirstTreesPatternWord P = P.1.toList.flatMap (fun e' => [a e', b e']) := rfl
    have hP : P.1 = E.image (rgPlanarEdgeOrbit T) := torusFirstStep_projectPlanarPattern_edges T p.1 hi
    have hperm : P.1.toList.Perm (E.toList.map (rgPlanarEdgeOrbit T)) := by
      rw [hP]
      exact finset_image_toList_perm E _ (torusFirstStep_planarEdgeOrbit_injOn T p.1 hi)
    rw [hw, exteriorPairWord_prod_perm field a b hperm, List.flatMap_map, List.map_flatMap,
      List.map_flatMap]
    congr 1
    apply list_flatMap_congr_mem
    intro e he
    have he' : e ∈ E := Finset.mem_toList.mp he
    simp only [List.map_cons, List.map_nil, a, b, ιF, F,
      torusFirstStep_planarEdgeOrbit_black T e, torusFirstStep_planarEdgeOrbit_white T e (hadj e he')]
    rfl
  -- the canonical planar word as a white-first block word over the same dimers
  let v (s : Fin n × Bool) : N := field (if s.2 then W s.1 else B s.1)
  have hslot (s : Fin n × Bool) (x : HexVertex)
      (hs : firstTreeOriginalSlotPosition S s = firstTreePatchVertexEquiv x) : v s = F x := by
    rcases s with ⟨j, _ | _⟩
    · have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      simp only [firstTreeOriginalSlotPosition, Bool.false_eq_true, ite_false,
        firstTreePatchVertexEquiv, Equiv.coe_fn_mk, selectedPatchFourierCoord, Prod.mk.injEq,
        Prod.fst_neg, Prod.snd_neg, neg_neg, neg_inj] at h1 h2
      have hx : x = blackVertex (S.black j) := Prod.ext (by
        rcases h1 with ⟨h1, h1'⟩
        exact Prod.ext h1.symm h1'.symm) h2.symm
      subst hx
      rfl
    · have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      simp only [firstTreeOriginalSlotPosition, ite_true,
        firstTreePatchVertexEquiv, Equiv.coe_fn_mk, selectedPatchFourierCoord, Prod.mk.injEq,
        Prod.fst_neg, Prod.snd_neg, neg_neg, neg_inj] at h1 h2
      have hx : x = whiteVertex (S.white j) := Prod.ext (by
        rcases h1 with ⟨h1, h1'⟩
        exact Prod.ext h1.symm h1'.symm) h2.symm
      subst hx
      rfl
  have hplanarWord : (firstTreeCanonicalSourceWord L M p).map (fun x => ExteriorAlgebra.ι ℂ (v x)) =
      (firstTreePlanarSourceWord p.1).map ιF := by
    apply List.ext_get
    · simp [firstTreeCanonicalSourceWord]
    · intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_map]
      unfold firstTreeCanonicalSourceWord
      simp only [List.getElem_ofFn]
      congr 1
      apply hslot
      exact congrArg Subtype.val ((firstTreeOriginalSlotEquiv S).apply_symm_apply _)
  have hinj : Set.InjOn firstNodeOrientEdge (E : Set (HexVertex × HexVertex)) :=
    Finset.card_image_iff.mp ((firstNodePattern_card p.1).trans (rgPlanarPatternEdges_card p.1).symm)
  have hplanar : ((firstTreePlanarSourceWord p.1).map ιF).prod =
      ((E.toList.flatMap (fun e => [wV e, bV e])).map ιF).prod := by
    let a (e : HexCoord × HexCoord) := whiteVertex e.2
    let b (e : HexCoord × HexCoord) := blackVertex e.1
    have hw : firstTreePlanarSourceWord p.1 =
        (E.image firstNodeOrientEdge).toList.flatMap (fun e => [a e, b e]) := rfl
    rw [hw, exteriorPairWord_prod_perm F a b (finset_image_toList_perm E _ hinj), List.flatMap_map]
  have hlen : E.toList.length = n := by
    rw [Finset.length_toList, rgPlanarPatternEdges_card]
    exact (firstTreeCanonicalInputData_size L M p).symm
  have hspec := firstTreeCanonicalWordPhase_spec L M p N v
  have htarget : ((List.ofFn (fun i : Fin n => (i, true)) ++
      List.ofFn (fun i : Fin n => (i, false))).map (fun x => ExteriorAlgebra.ι ℂ (v x))) =
      (List.ofFn W ++ List.ofFn B).map (fun x => ExteriorAlgebra.ι ℂ (field x)) := by
    simp [List.map_append, List.map_ofFn, Function.comp_def, v]
  rw [hplanarWord, hplanar, exteriorPairWord_prod_swap F bV wV, hlen, htarget] at hspec
  rw [htorus, mul_smul, ← hspec, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul]

/-! ### The planar patch identity with the canonical phase -/

/-- **Planar patch transformation with the explicit phase.** As
`torusFirstStep_bulkCanonicalSourceCumulant_eq_phase_smul_of_patchDet`, with the
phase of input `v` equal to `firstTreeCanonicalWordPhase L M (p v)`. -/
theorem torusFirstStep_bulkCanonicalSourceCumulant_eq_canonicalPhase
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hdet : ∀ v, firstTreeCanonicalInputCoefficient Q D.weights twist (p v) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (p v)).2.2 D.weights).det ≠ 0) :
    firstTreeCanonicalSourceCumulant Q L M D twist ζ radius c site p =
      (∏ v, firstTreeCanonicalWordPhase L M (p v)) •
        firstTreeCanonicalCumulant Q L M D twist ζ radius c site p := by
  let S := fun v => (firstTreeCanonicalInputData L M (p v)).2.2
  let e := firstTreePatchOriginalExternal S D ζ radius c site
  let coefficient := fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v)
  have hword (v : Fin (r + 1)) :
      coefficient v • ((firstTreeCanonicalSourceWord L M (p v)).map
        (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod =
      firstTreeCanonicalWordPhase L M (p v) • (coefficient v • firstTreePatchFullInput e v) := by
    have he := firstTreeCanonicalWordPhase_spec L M (p v) _
      (fun x => firstTreePatchFullVector e (⟨v, x.1⟩, x.2))
    simp only [List.map_append, List.prod_append, List.map_ofFn, Function.comp_def,
      List.prod_ofFn, ← ExteriorAlgebra.ιMulti_apply] at he
    rw [he, smul_comm]
    rfl
  unfold firstTreeCanonicalSourceCumulant
  change gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
    (fun v => coefficient v • ((firstTreeCanonicalSourceWord L M (p v)).map
      (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod) = _
  simp_rw [hword]
  rw [firstTreeCovarianceCumulant_smul_inputs,
    firstTreePatchOriginalCumulant_eq S D ζ radius c site coefficient hdet]
  rfl

/-- **The planar bulk tuple with the explicit phase.** As
`torusFirstStep_bulkOrderedTuple_eq_bbfSum_of_patchDet`, with the phases
`firstTreeCanonicalWordPhase L M (i.2 j)`. -/
theorem torusFirstStep_bulkOrderedTuple_eq_bbfSum_canonicalPhase
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (hdet : ∀ j, firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (i.2 j) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 j)).2.2 D.cutoff.weights).det ≠ 0)
    (hphys : FirstTreePhysicalSupport (Finset.univ.image v)) :
    torusFirstStepBulkOrderedTuple Q D L M sites v i =
      torusFirstStepBulkPatchBBFSum Q D L M sites v i
        (fun j => firstTreeCanonicalWordPhase L M (i.2 j)) := by
  let P := Finset.univ.image v
  let d := firstTreeSupportWindowSize sites P
  let U := firstTreeWindowLabels sites d P
  have hpatch := torusFirstStep_bulkCanonicalSourceCumulant_eq_canonicalPhase Q L M D.cutoff
    (fun _ => 1) D.profile.toFun D.cutoff.d.val 1 (firstTreeWindowSite sites d) i.2 hdet
  unfold torusFirstStepBulkOrderedTuple
  rw [initialEndpoint_signedGlobalCoefficient_eq, firstBulkZeroSourceGlobalCoefficient_eq]
  unfold firstTreeSourceGlobalCoefficient
  rw [ite_eq_left hphys]
  change initialEndpoint_orderingSign v *
    ((monomialBasis d).coord U
      (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val 1 (firstTreeWindowSite sites d) i) *
        initialEndpoint_supportSign sites P) = _
  rw [firstTreeCanonicalSourceSeriesTerm, hpatch, map_smul, map_smul]
  unfold firstTreeCanonicalCumulant
  rw [torusFirstStep_patchCumulantCoordinate_eq_bbfSum,
    torusFirstStep_bbfCoordinateSum_eq_tsum]
  unfold torusFirstStepBulkPatchBBFSum
  simp only [smul_eq_mul, Finset.prod_mul_distrib]
  ring

/-! ### The torus patch identity with the canonical phase -/

/-- **Torus patch reindexing with given word phases.** As
`torusFirstStep_physicalSiteCumulant_eq_phase_smul_of_patchWord`, but with the
reordering phase of each input word supplied explicitly. -/
theorem torusFirstStep_physicalSiteCumulant_eq_smul_of_wordPhase
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    {n t : V → ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ST : ∀ v, RGTorusPatchSupport T (n v) (t v)) (z : V → ℂ)
    (hword : ∀ v, ((torusFirstTreesPatternWord (P v)).map
        (fun x => ExteriorAlgebra.ι ℂ (torusFirstTreesPhysicalSiteVector T D y rB rW out x))).prod =
      z v • ((List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).white i).val.1, (1 : Fin 2))) ++
       List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).black i).val.1, (0 : Fin 2)))).map
          (fun x => ExteriorAlgebra.ι ℂ (torusFirstTreesPhysicalSiteVector T D y rB rW out x))).prod)
    (coef : V → ℂ) :
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, z v) • gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
        (fun v => coef v • firstTreePatchFullInput e v) := by
  classical
  intro e
  let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
  let ix := rgBerezinCoordinateIndex T
  let white i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).white j.2).val.1
  let black i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).black j.2).val.1
  let G := gaussianExternalGeneratorMap (d := d) white black
  let zz v := coef v • firstTreePatchFullInput e v
  have hC : C.submatrix white black = torusFirstTreesPhysicalPatchCovariance ST D.cutoff y := by
    ext i j
    simp only [C, torusFirstTreesPhysicalSiteCovariance, Matrix.of_apply, Matrix.submatrix_apply,
      torusFirstTreesPhysicalPatchCovariance, white, black, ix, Equiv.apply_symm_apply]
  have hnaturality := gaussianCovarianceJointCumulant_naturality C white black zz
  rw [hC] at hnaturality
  have hphase (v : V) :
      torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v) =
        z v • ExteriorAlgebra.map G (zz v) := by
    let field := torusFirstTreesPhysicalSiteVector T D y rB rW out
    have hw' : ((torusFirstTreesPatternWord (P v)).map
        (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
        z v • (ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix.symm ((ST v).white i).val.1, 1)) *
          ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix.symm ((ST v).black i).val.1, 0))) := by
      simpa only [List.map_append, List.prod_append, ExteriorAlgebra.ιMulti_apply,
        List.map_ofFn, Function.comp_def, ix] using hword v
    unfold torusFirstTreesPhysicalSiteInput
    change coef v • (((torusFirstTreesPatternWord (P v)).map
      (fun x => ExteriorAlgebra.ι ℂ (field x))).prod) = z v • ExteriorAlgebra.map G (zz v)
    rw [hw', show zz v = coef v • firstTreePatchFullInput e v from rfl, map_smul,
      smul_comm (coef v) (z v)]
    congr 2
    rw [firstTreePatchFullInput, map_mul, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.map_apply_ιMulti]
    congr 1 <;> congr 1
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix.symm ((ST v).white i).val.1, 1) =
        (gaussianGeneratorMap white black (blackVector l), e (⟨v,i⟩,true))
      simp only [field, torusFirstTreesPhysicalSiteVector, show (1 : Fin 2) ≠ 0 by decide,
        ite_false, gaussianGeneratorMap_black, l, white, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v,i⟩]
      rfl
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix.symm ((ST v).black i).val.1, 0) =
        (gaussianGeneratorMap white black (whiteVector l), e (⟨v,i⟩,false))
      simp only [field, torusFirstTreesPhysicalSiteVector, ite_true,
        gaussianGeneratorMap_white, l, black, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v,i⟩]
      rfl
  simp_rw [hphase]
  rw [firstTreeCovarianceCumulant_smul_inputs, hnaturality]

/-- **Projected canonical inputs with the explicit phase.** As
`torusFirstStep_projectedCanonicalPatch_cumulant_eq_of_det`, with the phase of
input `v` equal to `(-1)^{n_v} · firstTreeCanonicalWordPhase L M (p v)`. -/
theorem torusFirstStep_projectedCanonicalPatch_cumulant_eq_canonicalPhase
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (coef : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)) :
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesPhysicalPatchCovariance ST D.cutoff y
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
      gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, (-1 : ℂ) ^ (firstTreeCanonicalInputData L M (p v)).1 *
          firstTreeCanonicalWordPhase L M (p v)) •
        gaussianCovarianceJointCumulant (torusFirstTreesSelectedCovariance K C)
          (fun v => (coef v / (K v).det) •
            firstTreePatchFullInput (torusFirstTreesTransformExternal K e) v) := by
  intro P ST K C e hdet
  have h := torusFirstStep_physicalSiteCumulant_eq_smul_of_wordPhase D y rB rW out P ST
    (fun v => (-1 : ℂ) ^ (firstTreeCanonicalInputData L M (p v)).1 *
      firstTreeCanonicalWordPhase L M (p v))
    (fun v => torusFirstStep_projectedWord_phase T L M (p v) (hi v)
      (torusFirstTreesPhysicalSiteVector T D y rB rW out)) coef
  exact h.trans (congrArg (_ • ·) (torusFirstTrees_connectedCumulant_selectedColumns K C coef e hdet))

/-- **The torus BBF expression with the explicit phase.** As
`torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum`, with the phase of
input `v` equal to `(-1)^{n_v} · firstTreeCanonicalWordPhase L M (p v)`. -/
theorem torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum_canonicalPhase
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (coef : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (U : Finset (Fin (2*d))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v))) =
      (∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) * (coef v / (K v).det)) *
        torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
          (fun j => (label j).2) idx idx (e ∘ label) U := by
  intro n P ST K C e words label idx hdet
  have h := torusFirstStep_projectedCanonicalPatch_cumulant_eq_canonicalPhase T L M D y rB rW out
    p coef hi hdet
  change gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
    (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, (-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) •
        gaussianCovarianceJointCumulant C
          (fun v => (coef v / (K v).det) • firstTreePatchFullInput e v) at h
  rw [h, map_smul, smul_eq_mul, ← firstTreePatchFullInput_insertion e,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))]
  simp only [Finset.prod_mul_distrib, mul_assoc]
  rfl

end TiltedIsing.Impl.RG
