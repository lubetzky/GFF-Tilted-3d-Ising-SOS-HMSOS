-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
public import TiltedIsing.Impl.RG.FirstTreesRelabelling
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialWeight
public import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import Mathlib.Tactic

/-! # Joining spatial trees before deleting contracted positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem steinerLength_le_of_parent_before {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] {r : ℕ} (S : Fin (r + 1) → Finset X)
    (p : Fin r → Fin (r + 1)) (hp : ∀ i, (p i).val ≤ i.val)
    (a b : Fin r → X) (ha : ∀ i, a i ∈ S (p i)) (hb : ∀ i, b i ∈ S i.succ) :
    referenceUV_steinerLength (Finset.univ.biUnion S) ≤
      (∑ i, referenceUV_steinerLength (S i)) + ∑ i, Real.sqrt (dist (a i) (b i)) := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    let Z := Finset.univ.biUnion (S ∘ Fin.castSucc : Fin (r + 1) → Finset X)
    let p' (i : Fin r) : Fin (r + 1) :=
      (p i.castSucc).castLT (by have h := hp i.castSucc; omega)
    let u : Fin (r + 1) := (p (Fin.last r)).castLT (by have h := hp (Fin.last r); omega)
    have hu : u.castSucc = p (Fin.last r) := by ext; rfl
    have hZ : Finset.univ.biUnion S = Z ∪ S (Fin.last (r + 1)) := by
      ext x
      simp only [Z, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Function.comp_apply]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last (r + 1), hi⟩
    have hza : a (Fin.last r) ∈ Z :=
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, by
        change a (Fin.last r) ∈ S u.castSucc
        rw [hu]
        exact ha (Fin.last r)⟩
    have hzb : b (Fin.last r) ∈ S (Fin.last (r + 1)) := hb (Fin.last r)
    have hprev := ih (S ∘ Fin.castSucc) p' (fun i => hp i.castSucc)
      (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun i => ha i.castSucc) (fun i => hb i.castSucc)
    rw [hZ, Fin.sum_univ_castSucc (fun i : Fin (r + 2) => referenceUV_steinerLength (S i)),
      Fin.sum_univ_castSucc (fun i : Fin (r + 1) => Real.sqrt (dist (a i) (b i)))]
    have hjoin := referenceUV_steinerLength_union_le Z _ hza hzb
    simp only [Function.comp_apply] at hprev
    change referenceUV_steinerLength Z ≤ _ at hprev
    linarith

/-- Join the children along a fixed Wick tree. A retained site subset
can forget any contracted positions with no increase of the exponential
rate or charge per forgotten position. The root child is numbered zero. -/
theorem wickSteinerLength_retained_le_joined {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] {r : ℕ}
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (S : Fin (r + 1) → Finset X) (U : Finset X) (hU : U ⊆ Finset.univ.biUnion S)
    (hroot : (S 0).Nonempty)
    (a b : Fin r → X) (ha : ∀ i, a i ∈ S (firstTreeLabelledParent T i))
    (hb : ∀ i, b i ∈ S i.succ) :
    referenceUV_steinerLength U ≤
      (∑ i, referenceUV_steinerLength (S i)) + ∑ i, Real.sqrt (dist (a i) (b i)) := by
  classical
  obtain ⟨R⟩ := firstTreeWick_exists_relabelling T
  have hcover : Finset.univ.biUnion (S ∘ R.vertices) = Finset.univ.biUnion S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨R.vertices.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
  let p (i : Fin r) : Fin (r + 1) := ⟨R.parent i.val, by have h := R.before i.val i.isLt; omega⟩
  obtain ⟨x, hx⟩ := hroot
  have hnonempty : (Finset.univ.biUnion S).Nonempty :=
    ⟨x, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩⟩
  refine (referenceUV_steinerLength_mono hnonempty hU).trans ?_
  rw [← hcover]
  refine (steinerLength_le_of_parent_before (S ∘ R.vertices) p (fun i => R.before i.val i.isLt)
    (a ∘ R.children) (b ∘ R.children) ?_ ?_).trans_eq ?_
  · intro i
    simpa only [Function.comp_apply, p, R.parent_label] using ha (R.children i)
  · intro i
    simpa only [Function.comp_apply, ← R.child_label] using hb (R.children i)
  · dsimp only [Function.comp_apply]
    exact congrArg₂ (· + ·) (R.vertices.sum_comp (fun i => referenceUV_steinerLength (S i)))
      (R.children.sum_comp (fun i => Real.sqrt (dist (a i) (b i))))

/-- In the Euclidean realization of the scaled lattice, the first-power
tree cost uses exactly the same square-root edge length as the endpoint. -/
theorem wickSteiner_scaledEdge_eq (s : ℝ) (hs : 0 ≤ s) (x y : ℤ × ℤ) :
    Real.sqrt (dist (s • jetShellSite x) (s • jetShellSite y)) =
      conditionalRGScaledEdgeLength s x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  congr 2
  rw [← jetKernelOneStep_momentumNorm]
  simp [jetShellSite]

/-- The finite terminal set of an ordered lattice tuple in Euclidean scale
coordinates. Repeated terminal sites occupy the same geometric point. -/
@[expose] noncomputable def wickSteinerSites {n : ℕ} (s : ℝ) (x : Fin n → ℤ × ℤ) :
    Finset ℂ := by
  classical
  exact Finset.univ.image (fun i => s • jetShellSite (x i))

private theorem mem_wickSteinerSites {n : ℕ} (s : ℝ) (x : Fin n → ℤ × ℤ) (i : Fin n) :
    s • jetShellSite (x i) ∈ wickSteinerSites s x :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The actual compatible Wick history joins the Steiner costs of the
child words and of the selected shell lines. Contraction removes the
integrated occurrences from the terminal set with no additional cost. -/
theorem wickSteinerLength_external_le_of_history {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) (s : ℝ) (hs : 0 ≤ s)
    (x : Fin (q + q + n) → ℤ × ℤ) (hroot : 0 < (d.words 0).length) :
    referenceUV_steinerLength (wickSteinerSites s (fun i => x (Fin.natAdd (q + q) i))) ≤
      (∑ i, referenceUV_steinerLength
        (wickSteinerSites s (fun j => x ((d.words i).get j)))) +
      ∑ k, conditionalRGScaledEdgeLength s (wickLineSites h.2.val x k).1
        (wickLineSites h.2.val x k).2 := by
  classical
  let T := h.1
  let G := firstTreeWickGraph T.val
  let f (i : Fin r) : G.edgeSet :=
    ⟨s(i.succ, firstTreeLabelledParent T i),
      G.mem_edgeSet.mpr (firstTreeLabelledParent_spec T i).1⟩
  let E : Fin r ≃ G.edgeSet := Equiv.ofBijective f ⟨
    fun _ _ he => firstTreeLabelledParent_edge_injective T (congrArg Subtype.val he),
    fun e => by
      have he : e.val ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.property
      rw [← firstTreeLabelledParent_edges T] at he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact ⟨i, Subtype.ext hi⟩⟩
  let k := E.trans (jetKernelOneStepEdgeListEquiv T.val).symm
  let S (i : Fin (r + 1)) := wickSteinerSites s (fun j => x ((d.words i).get j))
  let U := wickSteinerSites s (fun i => x (Fin.natAdd (q + q) i))
  have hmem (j : Fin (q + q + n)) : s • jetShellSite (x j) ∈ S (d.owner j) := by
    simpa only [d.get_wordSlot] using
      mem_wickSteinerSites s (fun i => x ((d.words (d.owner j)).get i)) (d.wordSlot j)
  have hU : U ⊆ Finset.univ.biUnion S := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hmem _⟩
  have hS : (S 0).Nonempty := ⟨_, mem_wickSteinerSites s _ ⟨0, hroot⟩⟩
  let bslot (i : Fin r) := Fin.castAdd n (Fin.castAdd q
    (jetKernelOneStepHistoryBlackEmbedding h.2.val (k i)))
  let wslot (i : Fin r) := Fin.castAdd n (Fin.natAdd q
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k i)))
  have hend (i : Fin r) :
      s(d.owner (bslot i), d.owner (wslot i)) =
        s(i.succ, firstTreeLabelledParent T i) := by
    have hline := jetKernelOneStep_history_embedding_endpoints T.val.toList d.blackVertex
      d.whiteVertex h.2.val (Finset.mem_filter.mp h.2.property).2 (k i)
    change s(d.blackVertex (jetKernelOneStepHistoryBlackEmbedding h.2.val (k i)),
      d.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k i))) = (E i).val
    exact hline.trans (congrArg Subtype.val
      ((jetKernelOneStepEdgeListEquiv T.val).apply_symm_apply (E i)))
  have hslots (i : Fin r) : ∃ u v : Fin (q + q + n),
      d.owner u = firstTreeLabelledParent T i ∧ d.owner v = i.succ ∧
        (u = bslot i ∧ v = wslot i ∨ u = wslot i ∧ v = bslot i) := by
    rcases Sym2.eq_iff.mp (hend i) with hbw | hwb
    · exact ⟨_, _, hbw.2, hbw.1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, hwb.1, hwb.2, Or.inl ⟨rfl, rfl⟩⟩
  choose u v hu hv huv using hslots
  have hm₁ (i : Fin r) : s • jetShellSite (x (u i)) ∈ S (firstTreeLabelledParent T i) :=
    hu i ▸ hmem (u i)
  have hm₂ (i : Fin r) : s • jetShellSite (x (v i)) ∈ S i.succ := hv i ▸ hmem (v i)
  refine (wickSteinerLength_retained_le_joined T S U hU hS
    (fun i => s • jetShellSite (x (u i))) (fun i => s • jetShellSite (x (v i))) hm₁ hm₂).trans_eq ?_
  congr 1
  calc
    _ = ∑ i, conditionalRGScaledEdgeLength s (wickLineSites h.2.val x (k i)).1
        (wickLineSites h.2.val x (k i)).2 := by
      apply Finset.sum_congr rfl
      intro i _
      rcases huv i with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ <;> rw [hu', hv']
      · exact wickSteiner_scaledEdge_eq s hs _ _
      · rw [dist_comm]
        exact wickSteiner_scaledEdge_eq s hs _ _
    _ = _ := k.sum_comp (fun i => conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val x i).1 (wickLineSites h.2.val x i).2)

/-- A sampler may add one site, then drop the site before sampling and
any other forgotten sites. Only the sampler's own displacement is charged. -/
theorem wickSteinerLength_sample_le {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S U : Finset X) (x y : X) (hx : x ∈ S) (hU : U ⊆ insert y S) :
    referenceUV_steinerLength U ≤
      referenceUV_steinerLength S + Real.sqrt (dist x y) := by
  have hunion : S ∪ {y} = insert y S := by ext z; simp
  have h := referenceUV_steinerLength_union_le S {y} hx (Finset.mem_singleton_self y)
  rw [hunion, referenceUV_steinerLength_singleton, add_zero] at h
  exact (referenceUV_steinerLength_mono ⟨y, Finset.mem_insert_self _ _⟩ hU).trans h

end TiltedIsing.Impl.RG.Packet3
