-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerTreeRank
public import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
public import TiltedIsing.Impl.Reference.ContinuumPlacedHistory

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The retained spatial weight is controlled by the incoming
block weights and the spanning edges measured on the scaled torus.
The shifts of both prescribed blocks may be fixed in this bound. -/
theorem wardHistory_quotientSteinerWeight_le_tree
    {n : ℕ} {J : Fin (n+1) → Type*} [∀ i, Fintype (J i)]
    {O : Type*} [Fintype O] [Nonempty O]
    (T R κ : ℝ) [Fact (0 < R*T)] (hκ : 0 ≤ κ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (v : ∀ i, J i → ℝ × ℝ) (z : Fin (n+1) → ℝ × ℝ) (out : O → Σ i, J i)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, J (p i))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, J i.val) :
    let x (i : Fin (n+1)) (l : J i) := referenceUV_toSquareTorus (R*T) (R • (v i l + z i))
    let y (l : O) := v (out l).1 (out l).2 + z (out l).1
    referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ≤
      (∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • v i l)) *
      ∏ i, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (x (p i) (a i)) (x i.val (b i))) := by
  classical
  intro x y
  let X (i : Fin (n+1)) := Finset.univ.image (x i)
  let W (i : Fin (n+1)) := Finset.univ.image (fun l => referenceUV_toSquareTorus (R*T) (R • v i l))
  let Y := Finset.univ.image (fun l : O => x (out l).1 (out l).2)
  have hsub : Y ⊆ Finset.univ.biUnion X := by
    intro w hw
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_biUnion.mpr
      ⟨(out l).1, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hNonempty : (Finset.univ.biUnion X).Nonempty := (Finset.univ_nonempty.image _).mono hsub
  have hX (i : Fin (n+1)) : referenceUV_steinerWeight κ (X i) =
      referenceUV_steinerWeight κ (W i) := by
    let z₀ := referenceUV_toSquareTorus (R*T) (R • z i)
    let shift := Equiv.addRight z₀
    have he : Isometry shift := Isometry.of_dist_eq (by intro u w; exact dist_add_right u w z₀)
    have hset : X i = (W i).map shift.toEmbedding := by
      rw [Finset.map_eq_image, Finset.image_image]
      apply congrArg (Finset.univ.image (α := J i))
      funext l
      change referenceUV_toSquareTorus (R*T) (R • (v i l + z i)) =
        referenceUV_toSquareTorus (R*T) (R • v i l) + z₀
      rw [smul_add]
      rfl
    rw [hset, referenceUV_steinerWeight_map shift he]
  have h := (referenceUV_steinerWeight_mono κ hκ hNonempty hsub).trans
    (referenceUV_steinerWeight_tree_of_rank κ hκ root rank hr p hp X
      (fun i => x (p i) (a i)) (fun i => x i.val (b i))
      (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  simp_rw [hX] at h
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by unfold referenceUV_steinerWeight; positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerWeight; positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity)]
  rfl

open TiltedIsing.Impl.Reference.Packet7R1

/-- For the selected BBF history the cluster weight pays one scaled
quotient edge for each actual black and white line of the history. -/
theorem wardHistory_quotientSteinerWeight_le_selectedLines
    {n q : ℕ} {J : Fin (n+1) → Type*} [∀ i, Fintype (J i)]
    {O : Type*} [Fintype O] [Nonempty O]
    (T R κ : ℝ) [Fact (0 < R*T)] (hκ : 0 ≤ κ)
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (n+1)) (b w : Fin q → Σ i, J i) (bv wv : Fin q → Fin (n+1))
    (hbv : bv = fun i => (b i).1) (hwv : wv = fun i => (w i).1)
    (H : JetKernelOneStepCompatibleHistories S.toList bv wv)
    (y : ∀ i, J i → ℝ × ℝ) (z : Fin (n+1) → ℝ × ℝ) (out : O → Σ i, J i) :
    let pos (l : Σ i, J i) := y l.1 l.2 + z l.1
    let x (l : Σ i, J i) := referenceUV_toSquareTorus (R*T) (R • pos l)
    referenceUV_torusSteinerWeight (R*T) κ (fun l => R • pos (out l)) ≤
      (∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) *
      ∏ i : Fin S.toList.length, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (x (b (jetKernelOneStepHistoryBlackEmbedding H.val i)))
        (x (w (jetKernelOneStepHistoryWhiteEmbedding H.val i)))) := by
  classical
  intro pos x
  let G := firstTreeWickGraph S
  let hG := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent G hG root
  let line := jetKernelOneStepParentLineIndex S hS root
  have slots := planarHistory_parentLineSlots root S hS b w bv wv hbv hwv H
  dsimp only at slots
  choose a f fw hb hw using slots
  have hr (i : Fin (n+1)) (hi : i ≠ root) : G.dist root root < G.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hG.pos_dist_of_ne hi
  have ht := wardHistory_quotientSteinerWeight_le_tree T R κ hκ root
    (fun i => G.dist i root) hr p (renormalizedAnchorParent_decreases G hG root)
    y z out a f
  dsimp only at ht
  refine ht.trans_eq (congrArg (_ * ·) ?_)
  calc
    _ = ∏ i : {i : Fin (n+1) // i ≠ root},
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
          (x (b (jetKernelOneStepHistoryBlackEmbedding H.val (line i))))
          (x (w (jetKernelOneStepHistoryWhiteEmbedding H.val (line i))))) := by
      apply Finset.prod_congr rfl
      intro i _
      change ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (x ⟨p i,a i⟩) (x ⟨i.val,f i⟩)) = _
      dsimp only [line]
      rw [hb i, hw i]
      cases fw i
      · rfl
      · unfold referenceUV_steinerEdgeWeight
        rw [dist_comm (x ⟨p i,a i⟩) (x ⟨i.val,f i⟩)]
        simp only [ite_true]
        rfl
    _ = _ := line.prod_comp (fun j => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (x (b (jetKernelOneStepHistoryBlackEmbedding H.val j)))
      (x (w (jetKernelOneStepHistoryWhiteEmbedding H.val j)))))

end TiltedIsing.Impl.RG.Weak51.WardMerger
