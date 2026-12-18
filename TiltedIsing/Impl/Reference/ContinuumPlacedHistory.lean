-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSpanningLines
public import TiltedIsing.Impl.Reference.ContinuumResidualTree
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # A labelled connected history on the complex absorbed shell -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The actual slots at each parent edge, with orientation relative to the
pinned root. This identifies the positions before taking any covariance norm. -/
theorem planarHistory_parentLineSlots {r q : ℕ} {J : Fin (r + 1) → Type*}
    (root : Fin (r + 1)) (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → Σ i, J i) (bv wv : Fin q → Fin (r + 1))
    (hbv : bv = fun k => (b k).1) (hwv : wv = fun k => (w k).1)
    (H : JetKernelOneStepCompatibleHistories S.toList bv wv) :
    let I := {i : Fin (r + 1) // i ≠ root}
    let T := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1) (fun e => e.1.2) S
    let p := renormalizedAnchorParent T (wickSpanningTrees_isTree hS).connected root
    let idx := jetKernelOneStepParentLineIndex S hS root
    let ib (i : I) := jetKernelOneStepHistoryBlackEmbedding H.val (idx i)
    let iw (i : I) := jetKernelOneStepHistoryWhiteEmbedding H.val (idx i)
    ∀ i : I, ∃ (a : J (p i)) (f : J i.val) (fwd : Bool),
      b (ib i) = (if fwd then ⟨i.val, f⟩ else ⟨p i, a⟩) ∧
      w (iw i) = (if fwd then ⟨p i, a⟩ else ⟨i.val, f⟩) := by
  intro I T p idx ib iw i
  have h := jetKernelOneStep_parent_line_endpoints S hS root _ _ H i
  change s(bv (ib i), wv (iw i)) = s(i.val, p i) at h
  have hpos : s((b (ib i)).1, (w (iw i)).1) = s(i.val, p i) := by
    simpa only [hbv, hwv] using h
  rcases Sym2.eq_iff.mp hpos with ⟨hb, hw⟩ | ⟨hb, hw⟩
  · refine ⟨hw ▸ (w (iw i)).2, hb ▸ (b (ib i)).2, true, ?_, ?_⟩
    · simp only [ite_true]
      generalize b (ib i) = u at hb ⊢
      rcases u with ⟨j, u⟩
      dsimp only at hb
      subst j
      rfl
    · simp only [ite_true]
      generalize w (iw i) = u at hw ⊢
      rcases u with ⟨j, u⟩
      dsimp only at hw
      subst j
      rfl
  · refine ⟨hb ▸ (b (ib i)).2, hw ▸ (w (iw i)).2, false, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      generalize b (ib i) = u at hb ⊢
      rcases u with ⟨j, u⟩
      dsimp only at hb
      subst j
      rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      generalize w (iw i) = u at hw ⊢
      rcases u with ⟨j, u⟩
      dsimp only at hw
      subst j
      rfl

/-- The weighted spanning product of an actual ordered BBF history on
 the pinned placement chart. The residual determinant does not enter this
 mass, so its displacement can be charged independently. -/
theorem absorbedPlanarShell_placedHistory_spanningMass_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {r q n : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
        {O : Type*} [Fintype O] [Nonempty O]
        (root : Fin (r+1)) (S : Finset (ForestPair (Fin (r+1)))) (_hS : S ∈ wickSpanningTrees)
        (b w : Fin q → Σ i, J i) (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (_hb : A.blackVertex = fun k => (b k).1) (_hw : A.whiteVertex = fun k => (w k).1)
        (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
        (v : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i),
        let x (y : Fin (r+1) → ℝ × ℝ) (k : Σ i, J i) := v k.1 k.2 + y k.1
        let C (y : Fin (r+1) → ℝ × ℝ) := Matrix.of fun i k =>
          -absorbedPlanarShellEntry P c j z (χ i, x y (b i)) (ψ k, x y (w k))
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x y (out o))) *
            ‖contractionCovarianceProduct (C y) H.val‖ₑ ∂referencePlanar_pinnedPi root) ≤
          (∏ i, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • v i k))) *
            ENNReal.ofReal (B / ((2 : ℝ) ^ j)⁻¹) ^ r := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hline⟩ := absorbedPlanarShell_spanningLines_weighted_le P hc
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz κ t hκ hk ht hts r q n J _ O _ _ root S hS b w χ ψ A hb hw H v out x C
  let I := {i : Fin (r+1) // i ≠ root}
  let T := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
  let hT := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent T hT root
  let idx := jetKernelOneStepParentLineIndex S hS root
  let ib (i : I) := jetKernelOneStepHistoryBlackEmbedding H.val (idx i)
  let iw (i : I) := jetKernelOneStepHistoryWhiteEmbedding H.val (idx i)
  have hr (i : Fin (r+1)) (hi : i ≠ root) : T.dist root root < T.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hT.pos_dist_of_ne hi
  have hslots := planarHistory_parentLineSlots root S hS b w A.blackVertex A.whiteVertex hb hw H
  choose a f fwd hblack hwhite using hslots
  have hslot (i : I) (y : Fin (r+1) → ℝ × ℝ) :
      C y (ib i) (iw i) =
        if fwd i then
          -absorbedPlanarShellEntry P c j z (χ (ib i), v i.val (f i) + y i.val)
            (ψ (iw i), v (p i) (a i) + y (p i))
        else
          -absorbedPlanarShellEntry P c j z (χ (ib i), v (p i) (a i) + y (p i))
            (ψ (iw i), v i.val (f i) + y i.val) := by
    change -absorbedPlanarShellEntry P c j z (χ (ib i), x y (b (ib i)))
      (ψ (iw i), x y (w (iw i))) = _
    rw [show b (ib i) = _ from hblack i, show w (iw i) = _ from hwhite i]
    split_ifs <;> rfl
  have htree := hline j z hz κ t hκ hk ht hts root (fun i => T.dist i root) hr p
    (renormalizedAnchorParent_decreases T hT root) v out a f fwd (χ ∘ ib) (ψ ∘ iw)
  refine le_trans ?_ htree
  apply lintegral_mono
  intro y
  apply mul_le_mul' le_rfl
  rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  simp_rw [ofReal_norm]
  rw [← Equiv.prod_comp idx (fun k : Fin S.toList.length =>
    ‖C y (jetKernelOneStepHistoryBlackEmbedding H.val k)
       (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖ₑ)]
  exact Finset.prod_le_prod fun i _ => le_of_eq (congrArg enorm (hslot i y))

/-- A single signed BBF history on the reference shell costs one
weighted spatial mass per tree edge and one Gram factor per residual
pair. The retained occurrence probe and the two permutation signs
belong to the same history (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_placedHistory_weighted_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {r q d n : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
        {O : Type*} [Fintype O] [Nonempty O]
        (root : Fin (r+1)) (S : Finset (ForestPair (Fin (r+1)))) (_hS : S ∈ wickSpanningTrees)
        (b w : Fin q → Σ i, J i) (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (_hb : A.blackVertex = fun k => (b k).1) (_hw : A.whiteVertex = fun k => (w k).1)
        (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
        (v : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i)
        (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d))),
        let x (y : Fin (r+1) → ℝ × ℝ) (k : Σ i, J i) := v k.1 k.2 + y k.1
        let C (y : Fin (r+1) → ℝ × ℝ) := Matrix.of fun i k =>
          -absorbedPlanarShellEntry P c j z (χ i, x y (b i)) (ψ k, x y (w k))
        let K := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
        let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x y (out o))) *
            ‖referenceUV_markedDensity A id id e (C y) u S H.val‖ₑ ∂referencePlanar_pinnedPi root) ≤
          (∏ i, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • v i k))) *
            (ENNReal.ofReal (B / ((2 : ℝ) ^ j)⁻¹) ^ r *
              ENNReal.ofReal (K * Γ ^ (q - S.toList.length))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := absorbedPlanarShell_placedHistory_spanningMass_le P hc
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz κ t hκ hk ht hts r q d n J _ O _ _ root S hS b w χ ψ A hb hw H v out e u x C K Γ
  let Q (y : Fin (r+1) → ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerTupleWeight κ
    (fun o => t • x y (out o)))
  let R (y : Fin (r+1) → ℝ × ℝ) := ‖contractionCovarianceProduct (C y) H.val‖ₑ
  have hplacement := hmass j z hz κ t hκ hk ht hts root S hS b w χ ψ A hb hw H v out
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  have hpair (y : Fin (r+1) → ℝ × ℝ) :
      ‖referenceUV_markedDensity A id id e (C y) u S H.val‖ₑ ≤
        R y * ENNReal.ofReal (K * Γ ^ (q - S.toList.length)) := by
    have hres := norm_absorbedPlanarShell_residualIntegral_le P hc hz j
      (fun i => (χ i, x y (b i))) (fun i => (ψ i, x y (w i))) S A.blackVertex A.whiteVertex H.val
    unfold R
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
      norm_mul, hsign, firstTree_unitSign_norm, one_mul]
    change ‖contractionCovarianceProduct (C y) H.val‖ * _ * K ≤ _
    rw [mul_assoc, mul_comm _ K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
      (norm_nonneg _)
  let D := ENNReal.ofReal (K * Γ ^ (q - S.toList.length))
  calc
    _ ≤ ∫⁻ y, (Q y * R y) * D ∂referencePlanar_pinnedPi root :=
      lintegral_mono fun y => by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (hpair y)
    _ = (∫⁻ y, Q y * R y ∂referencePlanar_pinnedPi root) * D :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' hplacement le_rfl).trans_eq (mul_assoc _ _ _)

end TiltedIsing.Impl.Reference.Packet7R1
