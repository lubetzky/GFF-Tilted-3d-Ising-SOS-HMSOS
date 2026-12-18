-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSelection
import Mathlib.Tactic

/-! # The signed forest at the printed endpoint of a fixed placement -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The signed forest on the original fast slots of a selected printed
word. The black and white subwords inherit their orders from the original
fast complement. The empty complement contributes through the separate
all-slow unary term. -/
noncomputable def preparedParentChargeFastWeight {s d : ℕ}
    (A : PlaneWickDatum (s + 1) d) (j : ℕ) (z : ℂ)
    (α : PlaneSlot A.degree → Fin 4) (F : PlaneSlot A.degree → PlaneField) : ℂ := by
  classical
  let fast := planeInternalSlots A
  let black := fun i => (α i).val % 2 == 0
  let left := fast.filter black
  let right := fast.filter (fun i => !black i)
  exact if fast.isEmpty then 0 else
    if h : right.length = left.length then
      let σ := Classical.choose (preparedParentFastOrder_existsUnique A black).exists
      let b := left.get
      let w := fun i => right.get (Fin.cast h.symm i)
      let C := chartNativeFourierLine j z
      let G := fun i => preparedParentChargeComponent (α i) (F i)
      let B := Sigma.fst ∘ b
      let W := Sigma.fst ∘ w
      let M := Matrix.of fun i k => planeFieldCovariance C (G (b i)) (G (w k))
      (planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization left.length) *
        ∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
          ∑ c ∈ compatibleContractionHistories S.toList B W,
            (contractionHistorySign c : ℂ) * contractionCovarianceProduct M c *
              ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix S B W M t c).det
    else 0

private theorem preparedParentChargeFastWeight_eq_pfaffian {s d : ℕ}
    (A : PlaneWickDatum (s + 1) d) (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (α : PlaneSlot A.degree → Fin 4) (F : PlaneSlot A.degree → PlaneField) :
    preparedParentChargeFastWeight A j z α F =
      if (planeInternalSlots A).isEmpty then 0 else
        planeExternalSign A * planeGroupedConnectedPfaffian (chartNativeFourierLine j z)
          Sigma.fst (planeInternalSlots A) (fun i => preparedParentChargeComponent (α i) (F i)) := by
  classical
  unfold preparedParentChargeFastWeight
  dsimp only
  split_ifs with he hbal
  · rfl
  · let fast := planeInternalSlots A
    let black := fun i => (α i).val % 2 == 0
    let left := fast.filter black
    let right := fast.filter (fun i => !black i)
    let σ := Classical.choose (preparedParentFastOrder_existsUnique A black).exists
    let b := left.get
    let w := fun i => right.get (Fin.cast hbal.symm i)
    let C := chartNativeFourierLine j z
    let G := fun i => preparedParentChargeComponent (α i) (F i)
    let B := Sigma.fst ∘ b
    let W := Sigma.fst ∘ w
    let M := Matrix.of fun i k => planeFieldCovariance C (G (b i)) (G (w k))
    have hσ : List.ofFn (fast.get ∘ σ) = left ++ right :=
      Classical.choose_spec (preparedParentFastOrder_existsUnique A black).exists
    have hw : List.ofFn w = right :=
      (List.ofFn_congr hbal right.get).symm.trans (List.ofFn_get _)
    have hs : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn w := by
      rwa [hw, show List.ofFn b = left from List.ofFn_get _]
    have hb (i : Fin left.length) : (α (b i)).val % 2 = 0 :=
      beq_iff_eq.mp (List.mem_filter.mp (List.get_mem left i)).2
    have hBB (i k : Fin left.length) : planeFieldCovariance C (G (b i)) (G (b k)) = 0 :=
      preparedParentChargeComponent_pairing_eq_zero_of_same_parity j z hz _ _
        ((hb i).trans (hb k).symm) _ _
    have hskew (i k : PlaneSlot A.degree) :
        planeFieldCovariance C (G i) (G k) = -planeFieldCovariance C (G k) (G i) :=
      preparedParentFoldedFieldCovariance_skew j z hz _ _
    change _ = planeExternalSign A * planeGroupedConnectedPfaffian C Sigma.fst fast G
    rw [preparedParent_groupedPfaffian_eq_replica_of_reorder C Sigma.fst fast G b w σ hs hskew hBB]
    change _ = planeExternalSign A * (((σ.sign : ℤ) : ℂ) * pairNormalization left.length *
      gaussianReplicaConnectedMoment B W M)
    rw [gaussianReplicaConnectedMoment_signed_tree_expansion]
    ring
  · rw [preparedParentChargePfaffian_eq_zero_of_fastImbalance A j z hz α F (Ne.symm hbal), mul_zero]

/-- Evaluate the finite signed refinement of a prepared printed parent. -/
noncomputable def preparedParentSignedForestSymbol {s d : ℕ}
    (j : ℕ) (z : ℝ) (P : Fin (s + 1) → TreeWords)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let M (t : ∀ i, Fin (P i).length) := fun i => (P i).get (t i)
  let degree (t : ∀ i, Fin (P i).length) := fun i => (M t i).1
  let field (t : ∀ i, Fin (P i).length) (b : PlaneSlot (degree t)) := (M t b.1).2.field b.2
  (if s = 0 then (P 0).symbol d c k else 0) +
    ((s + 1).factorial : ℂ)⁻¹ * ∑ t : ∀ i, Fin (P i).length,
      (∏ i, (M t i).2.weight) *
        ∑ α : PlaneSlot (degree t) → Fin 4,
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree t),
            preparedParentChargeFastWeight ⟨degree t, e, fun _ => (0, 0)⟩ j z α (field t) *
              ∏ i, fieldSymbol (c i) (k i)
                (preparedParentChargeComponent (α (e i)) (field t (e i)))

/-- At a fixed placement the complete printed parent equals the finite sum
of signed forests over its original prepared occurrences. The insertion
factorial is unchanged. The outgoing permutation factor has already been
paid by the reindexing to ordered Fourier monomials. -/
theorem foldedPreparedParentSymbol_eq_signed_forest {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P : Fin (s + 1) → TreeWords)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    foldedPreparedParentSymbol j z P c k = preparedParentSignedForestSymbol j z P c k := by
  classical
  unfold preparedParentSignedForestSymbol
  dsimp only
  rw [foldedPreparedParentSymbol_eq_chargeOccurrences]
  congr 2
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [secondParentMultilinear_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz, parentOrderedSymbol]
  dsimp only
  split_ifs <;> simp

/-- Evaluate the actual prepared child words at every placement of a
printed tree, retaining each connected forest with its signed residual. -/
noncomputable def ShellTree.signedForestSymbol (a : ℝ) :
    (j : ℕ) → ShellHistory j → (τ : ShellTree j) → τ.Positions j →
    (d : ℕ) → (Fin (2 * (d + 1)) → Fin 4) → (Fin (2 * (d + 1)) → Momentum) → ℂ
  | 0, s, ⟨_r, children⟩, p, _, c, k =>
    preparedParentSignedForestSymbol 0 (s 0).2
      (Fin.cases ((children 0).words a 0)
        (fun i => (children i.succ).words a (0 + (p.2 i).1))) c k
  | j + 1, s, .inl τ, p, _, c, k =>
    preparedParentSignedForestSymbol (s := 0) (j + 1) (s (Fin.last _)).2
      (fun _ => (τ.words a j (s ∘ Fin.castSucc) 0 p).flatMap
        (prepareWord (s (Fin.last _)).2)) c k
  | j + 1, s, .inr ⟨r, children⟩, p, _, c, k =>
    let here := s (Fin.last _)
    let P := fun t : Unit ⊕ ShellTree j =>
      match t with
      | .inl _ => Unit
      | .inr τ => τ.Positions j
    let form (i : Fin (r + 2)) : Position → P (children i) → TreeWords :=
      match (motive := (t : Unit ⊕ ShellTree j) → Position → P t → TreeWords) children i with
      | .inl _ => fun x _ => localWord here.1 x
      | .inr τ => fun x u => (τ.words a j (s ∘ Fin.castSucc) x u).flatMap (prepareWord here.2)
    preparedParentSignedForestSymbol (j + 1) here.2
      (Fin.cases (form 0 0 p.1) (fun i => form i.succ (0 + (p.2 i).1) (p.2 i).2)) c k

private theorem ShellTree.signedForestSymbol_eq_folded (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hz : ‖((s (Fin.last j)).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (p : τ.Positions j) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    τ.signedForestSymbol a j s p d c k = τ.foldedParentSymbol a j s p d c k := by
  cases j with
  | zero =>
    obtain ⟨r, children⟩ := τ
    exact (foldedPreparedParentSymbol_eq_signed_forest 0 (s 0).2 hz _ c k).symm
  | succ j =>
    rcases τ with τ | ⟨r, children⟩
    · simpa only [ShellTree.signedForestSymbol, ShellTree.foldedParentSymbol] using
        (foldedPreparedParentSymbol_eq_signed_forest (s := 0) (j + 1) _ hz
          (fun _ => (τ.words a j (s ∘ Fin.castSucc) 0 p).flatMap
            (prepareWord (s (Fin.last (j + 1))).2)) c k).symm
    · exact (foldedPreparedParentSymbol_eq_signed_forest (j + 1) _ hz _ c k).symm

/-- D4 gives the placement sum of the signed forest endpoint. Each
placement is summed with its full signed finite forest still intact. -/
theorem ShellTree.hasSum_signedForestSymbol (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last j)).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) :
    HasSum (fun p : τ.Positions j => torusPairing q (τ.signedForestSymbol a j s p d q.color))
      (torusPairing q fun k => ∑' p : τ.Positions j, τ.foldedParentSymbol a j s p d q.color k) := by
  refine (τ.hasSum_foldedParentSymbol a j s hZ hD hz d q).congr_fun fun p => ?_
  congr 1
  funext k
  exact (τ.signedForestSymbol_eq_folded a j s hz p d q.color k).trans
    (τ.foldedParentSymbol_eq_words a j s hz p d q.color k)

end TiltedIsing.Impl.Reference.GMT17Printed
