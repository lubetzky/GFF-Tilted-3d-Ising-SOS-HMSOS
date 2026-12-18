-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTorusInputWeight
public import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
import Mathlib.Tactic

/-! # Scaled output tests for the actual parent lines of a BBF history -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- For a placed BBF history on the torus, the incoming Steiner factors
use quotient distances, with the same signed re-anchoring as the
finite-size history comparison. -/
theorem referencePlanar_historyTest_weight_le_placedTree_of_torusInputs
    {r q n q' : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (f g : Fin (r+1) → ℕ)
    (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)) (owner_place : ∀ k, a.owner k = (pick k).1)
    (src : Fin q' → Σ i, Fin (g i))
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (z : Fin (r+1) → ℝ × ℝ)
    (L s κ : ℝ) [Fact (0 < L)] [Fact (0 < s * L)] (hκ : 0 ≤ κ)
    (j : Fin n ⊕ Fin q') (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)) :
    let S := H.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hc := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent G hc root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib (i : I) := jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)
    let iw (i : I) := jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i)
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
    let offset (i : I) := field (b (ib i)) - field (w (iw i))
    let D (i : I) := if a.blackVertex (ib i) = i.val then z i.val + (offset i - z (p i))
      else z (p i) + (offset i - z i.val)
    let y := Sum.elim
      (fun i : Fin n => field (Fin.natAdd (q+q) i) + z (a.owner (Fin.natAdd (q+q) i)))
      (fun i : Fin q' => v (src i).1 (.inr (src i).2) + z (src i).1)
    let W (i : Fin (r+1)) := referenceUV_steinerWeight κ (Finset.univ.image fun u => referenceUV_toSquareTorus (s*L) (s • v i u))
    ‖referenceUV_liftSign (referenceUV_wrapImages L j y) * F (referenceUV_wrapReanchor L j y)‖ ≤
      (K * ∏ i, W i) * ∏ i, referenceUV_steinerEdgeWeight κ (s • D i) (0 : ℝ × ℝ) := by
  classical
  intro S G hc I p k ib iw b w field offset D y W
  let J (i : Fin (r+1)) := Fin (f i) ⊕ Fin (g i)
  let slot (k : Fin (q+q+n)) : Σ i, J i := ⟨(pick k).1, .inl (pick k).2⟩
  let B (i : I) := slot (b (ib i))
  let C (i : I) := slot (w (iw i))
  let fwd (i : I) : Bool := decide (a.blackVertex (ib i) = i.val)
  let A₀ (i : I) := if fwd i then C i else B i
  let B₀ (i : I) := if fwd i then B i else C i
  have he (i : I) :
      (a.blackVertex (ib i) = i.val ∧ a.whiteVertex (iw i) = p i) ∨
      (a.blackVertex (ib i) = p i ∧ a.whiteVertex (iw i) = i.val) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root
      a.blackVertex a.whiteVertex H.2 i)
  have hb (i : I) : (B i).1 = a.blackVertex (ib i) := (owner_place _).symm
  have hc' (i : I) : (C i).1 = a.whiteVertex (iw i) := (owner_place _).symm
  have hne (i : I) : p i ≠ i.val := (renormalizedAnchorParent_adj G hc root i).ne.symm
  have hA₀ (i : I) : (A₀ i).1 = p i := by
    rcases he i with ⟨hbl, hwh⟩ | ⟨hbl, hwh⟩
    · simp only [A₀, fwd, hbl, decide_true, ite_true, hc', hwh]
    · simp [A₀, fwd, hbl, hne i, hb]
  have hB₀ (i : I) : (B₀ i).1 = i.val := by
    rcases he i with ⟨hbl, hwh⟩ | ⟨hbl, hwh⟩
    · simp only [B₀, fwd, hbl, decide_true, ite_true, hb]
    · simp [B₀, fwd, hbl, hne i, hc', hwh]
  let A (i : I) : J (p i) := hA₀ i ▸ (A₀ i).2
  let B' (i : I) : J i.val := hB₀ i ▸ (B₀ i).2
  have hA (i : I) : (⟨p i, A i⟩ : Σ u, J u) = A₀ i :=
    Sigma.ext (hA₀ i).symm (eqRec_heq _ _)
  have hB' (i : I) : (⟨i.val, B' i⟩ : Σ u, J u) = B₀ i :=
    Sigma.ext (hB₀ i).symm (eqRec_heq _ _)
  let out : (Fin n ⊕ Fin q') → Σ i, J i := Sum.elim (fun i => slot (Fin.natAdd (q+q) i))
    (fun i => ⟨(src i).1, .inr (src i).2⟩)
  let P (u : Σ i, J i) := v u.1 u.2 + z u.1
  have hy : (fun i => P (out i)) = y := by
    funext i
    cases i with
    | inl i =>
      change field (Fin.natAdd (q+q) i) + z (pick (Fin.natAdd (q+q) i)).1 = _
      rw [← owner_place]
      rfl
    | inr i => rfl
  have hD (i : I) :
      (if fwd i then P ⟨i.val, B' i⟩ - P ⟨p i, A i⟩
        else P ⟨p i, A i⟩ - P ⟨i.val, B' i⟩) = D i := by
    rw [hA, hB']
    have hswap : (if fwd i then P (B₀ i) - P (A₀ i) else P (A₀ i) - P (B₀ i)) =
        P (B i) - P (C i) := by
      dsimp only [A₀, B₀]
      split_ifs <;> rfl
    rw [hswap]
    have hd := referencePlanar_historyLine_displacement a H root field z i
    change (field (b (ib i)) + z (a.blackVertex (ib i))) -
      (field (w (iw i)) + z (a.whiteVertex (iw i))) = D i at hd
    change (field (b (ib i)) + z (pick (b (ib i))).1) -
      (field (w (iw i)) + z (pick (w (iw i))).1) = D i
    rw [← owner_place, ← owner_place]
    exact hd
  have hr (i : Fin (r+1)) (hi : i ≠ root) : G.dist root root < G.dist i root := by
    rw [SimpleGraph.dist_self]
    exact Nat.pos_of_ne_zero (fun h => hi ((hc.dist_eq_zero_iff).mp h))
  haveI : Nonempty (Fin n ⊕ Fin q') := ⟨j⟩
  have ht := referencePlanar_scaledWrappedTest_le_tree_of_torusInputs L s κ hκ root
    (fun i => G.dist i root) hr p (renormalizedAnchorParent_decreases G hc root)
    v z out A B' fwd j F K hK hF
  dsimp only at ht
  change ‖F (referenceUV_wrapReanchor L j (fun i => P (out i)))‖ ≤
    (K * ∏ i, W i) * ∏ i : I, referenceUV_steinerEdgeWeight κ (s •
      (if fwd i then P ⟨i.val, B' i⟩ - P ⟨p i, A i⟩
        else P ⟨p i, A i⟩ - P ⟨i.val, B' i⟩)) (0 : ℝ × ℝ) at ht
  simp_rw [hy, hD] at ht
  have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages L j y)‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages L j y))
  rw [norm_mul, hsign, one_mul]
  exact ht

end TiltedIsing.Impl.RG
