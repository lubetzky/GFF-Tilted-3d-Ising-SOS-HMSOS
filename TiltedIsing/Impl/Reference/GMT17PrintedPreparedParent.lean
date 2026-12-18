-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSignedAverage
public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveValue
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveTree
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveValue
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSignedAverage
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import Mathlib.Tactic

/-! # Signed parent contraction of prescribed prepared children -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

private theorem preparedParentSymbol_eq_wick (K : PlaneKernel) (C : Leg → Leg → ℂ)
    {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (u : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let D := planeTopContourWick (u, e)
    let w := planeTopContourOutput (u, e)
    let P := ∏ i, K (degree i) (fun b => u ⟨i, b⟩) *
      ∏ b : Fin (2 * (degree i + 1)), fermiPhase (u ⟨i, b⟩).2 (u ⟨i, b⟩).1
    P * parentOrderedSymbol C (fun b => planeFieldAt (u b)) e c k =
      ((2 * (d + 1)).factorial : ℂ) *
      (∏ i, fermiPhase (w i).2 (w i).1 * fieldSymbol (c i) (k i) (planeFieldAt (w i))) *
        planeWickTerm C K w D := by
  classical
  intro D w P
  have hrestore : planeDatumLeg D w = u := planeTopContourWick_restore (u, e)
  have hpf := planeGroupedConnectedPfaffian_at C D w
  rw [hrestore] at hpf
  have hfast :
      (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)) =
        planeInternalSlots D := rfl
  have hsign :
      planeExternalSign (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d) =
        planeExternalSign D := rfl
  unfold parentOrderedSymbol
  dsimp only
  rw [hfast, hsign, hpf, planeWickTerm_eq_topPhasedLine]
  split_ifs
  · simp
  · rw [planeConnectedPfaffian_topPhasedLine, hrestore]
    have hphase :
        (∏ i, ∏ b : Fin (2 * (degree i + 1)),
          fermiPhase (u ⟨i,b⟩).2 (u ⟨i,b⟩).1) =
          (∏ i, fermiPhase (w i).2 (w i).1) *
            ∏ b : {b : PlaneSlot degree // b ∉ Set.range e}, fermiPhase (u b.val).2 (u b.val).1 := by
      rw [← Fintype.prod_sigma (fun b : PlaneSlot degree => fermiPhase (u b).2 (u b).1)]
      let phase (b : PlaneSlot degree) := fermiPhase (u b).2 (u b).1
      let E := Equiv.ofInjective e e.injective
      have houter : (∏ i, fermiPhase (w i).2 (w i).1) =
          ∏ b : Set.range e, phase b.val :=
        Fintype.prod_equiv E _ _ fun _ => rfl
      rw [houter]
      convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) phase).symm using 2
      congr 1
      exact congrArg (fun F : Fintype (Set.range e) => @Finset.univ _ F) (Subsingleton.elim _ _)
    have hn : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [P, Finset.prod_mul_distrib] at ⊢
    rw [hphase]
    change _ =
      _ * ((∏ i, fermiPhase (w i).2 (w i).1) *
        ∏ i, fieldSymbol (c i) (k i) (planeFieldAt (w i))) *
        (_ * planeExternalSign D *
          (_ * planeConnectedPfaffian C D w) *
          ∏ i, K (degree i) (fun b => u ⟨i, b⟩))
    have hW :
        (∏ i, fieldSymbol (c i) (k i) (planeFieldAt (u (e i)))) =
          ∏ i, fieldSymbol (c i) (k i) (planeFieldAt (w i)) := rfl
    rw [hW]
    calc
      _ = ( ( (2 * (d + 1)).factorial : ℂ) *
          ((2 * (d + 1)).factorial : ℂ)⁻¹) * _ := by
        rw [mul_inv_cancel₀ hn, one_mul]
      _ = _ := by ring

private theorem preparedPlaneWickTerm_translate {s d : ℕ} (K : PlaneKernel) (cov : Leg → Leg → ℂ)
    (hc : ∀ t x y, topPhasedLine cov (translateTopLeg t x) (translateTopLeg t y) =
      topPhasedLine cov x y)
    (hT : PlaneTranslationInvariant K) (t : Position)
    (D : PlaneWickDatum s d) (w : Fin (2 * (d + 1)) → Leg) :
    planeWickTerm cov K (translateTopLeg t ∘ w) (translateTopDatum t D) =
      planeWickTerm cov K w D := by
  rw [planeWickTerm_eq_topPhasedLine, planeWickTerm_eq_topPhasedLine]
  let C := topPhasedLine cov
  let E := translateTopDatum t D
  have hC : planeConnectedPfaffian C E (translateTopLeg t ∘ w) = planeConnectedPfaffian C D w := by
    unfold planeConnectedPfaffian
    refine Finset.sum_congr rfl fun P _ => ?_
    apply congrArg (((-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)) * ·)
    apply congrArg (fun L => planePfaffian L (planeInternalSlots D).length (planeInternalSlots D))
    funext b c
    exact congrArg (fun v => if P.part b.1 = P.part c.1 then v else 0)
      ((congrArg₂ C (planeDatumLeg_translate t D w b) (planeDatumLeg_translate t D w c)).trans
        (hc t _ _))
  have hK (i : Fin s) :
      K (E.degree i) (fun b => planeDatumLeg E (translateTopLeg t ∘ w) ⟨i, b⟩) =
        K (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) := by
    exact (congrArg (K (D.degree i)) (funext fun b => planeDatumLeg_translate t D w ⟨i, b⟩)).trans
      (hT _ (fun b => planeDatumLeg D w ⟨i, b⟩) t)
  change (if (planeInternalSlots D).isEmpty then 0 else
    _ * planeExternalSign D * planeConnectedPfaffian C E (translateTopLeg t ∘ w) *
      ∏ i, K (E.degree i) (fun b => planeDatumLeg E (translateTopLeg t ∘ w) ⟨i, b⟩)) = _
  simp_rw [hC, hK]
  rfl

/-- The physical covariance, with its two endpoint phases, is invariant
under a common translation. For a dressed native shell the two phases
of each nonzero entry have the same Majorana colour. -/
def PreparedParentTranslation (C : Leg → Leg → ℂ) : Prop :=
  ∀ t (x y : Leg),
    (fermiPhase x.2 (x.1 + t) * fermiPhase y.2 (y.1 + t)) *
      C (x.1 + t, x.2) (y.1 + t, y.2) =
      (fermiPhase x.2 x.1 * fermiPhase y.2 y.1) * C x y

/-- The ordered fast parent with the phase at every placed occurrence. -/
noncomputable def preparedPhasedParentSymbol {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (v : PlaneSlot degree → Leg)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  (∏ i, ∏ j : Fin (2 * (degree i + 1)),
    fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1) *
      parentOrderedSymbol C (fun b => planeFieldAt (v b)) e c k

private theorem preparedPhasedParentSymbol_root {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : PreparedParentTranslation C)
    (v : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)) :
    let k := torusConservingMomenta c p
    preparedPhasedParentSymbol C v e c k =
      preparedPhasedParentSymbol C (parentRootedLegs v e) e c k := by
  intro k
  let K : PlaneKernel := fun _ _ => 1
  let t := -(v (e 0)).1
  let D := planeTopContourWick (v, e)
  let w := planeTopContourOutput (v, e)
  let V := parentRootedLegs v e
  have hw : planeTopContourOutput (V, e) = translateTopLeg t ∘ w := by
    funext i
    change ((v (e i)).1 - (v (e 0)).1, (v (e i)).2) =
      ((v (e i)).1 + -(v (e 0)).1, (v (e i)).2)
    rw [sub_eq_add_neg]
  have hd : planeTopContourWick (V, e) = translateTopDatum t D := by
    simp only [D, V, t, translateTopDatum]
    rfl
  have h₁ := preparedParentSymbol_eq_wick K C v e c k
  have h₂ := preparedParentSymbol_eq_wick K C V e c k
  simp only [K, one_mul] at h₁ h₂
  unfold preparedPhasedParentSymbol
  rw [h₁, h₂, hw, hd, parentPhaseTest_translate c p w t,
    preparedPlaneWickTerm_translate K C (fun a b c => hC a b c) (fun _ _ _ => rfl) t D w]

private theorem preparedPhasedParentTest_eq_of_rooted {s d j : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : PreparedParentTranslation C)
    (v V : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (q : Probe j (2 * (d + 1))) (h : parentRootedLegs v e = parentRootedLegs V e) :
    torusPairing q (preparedPhasedParentSymbol C v e q.color) =
      torusPairing q (preparedPhasedParentSymbol C V e q.color) := by
  unfold torusPairing
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  dsimp only
  rw [preparedPhasedParentSymbol_root C hC v e q.color p, h,
    ← preparedPhasedParentSymbol_root C hC V e q.color p]

private theorem preparedTorusPairing_const_mul {d j : ℕ} (q : Probe j (2 * (d + 1))) (A : ℂ)
    (F : (Fin (2 * (d + 1)) → Momentum) → ℂ) :
    torusPairing q (fun k => A * F k) = A * torusPairing q F := by
  simp only [torusPairing, mul_assoc, MeasureTheory.integral_const_mul]
  ring

/-- Test a fixed tuple of point children after integrating all their
relative translations and summing the ordered retained embeddings.
Each occurrence carries its Fermi phase at the placed site. -/
noncomputable def preparedRelativeTupleTest {s d j : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (q : Probe j (2 * (d + 1)))
    (u : ∀ i, Fin (2 * (degree i + 1)) → Leg) : ℂ :=
  ∑' t : Fin s → Position, ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
    torusPairing q (preparedPhasedParentSymbol C
      (secondParentPlacedLegs (fun b => u b.1 b.2) t) e q.color)

/-- A permutation of the child slots changes the integrated parent by
the product of the child signatures. Translating the new first slots
back to the anchors reindexes the joint translation and leaves its
value unchanged. The finite retained embedding and the Pfaffian are
permuted together as in GMT17 (6.58), p. 58. -/
theorem preparedRelativeTupleTest_repinned_permute {s d j : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hT : PreparedParentTranslation C)
    (hC : ∀ x y, C x y = -C y x) (q : Probe j (2 * (d + 1)))
    (u : ∀ i, Fin (2 * (degree i + 1)) → Leg)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
    preparedRelativeTupleTest C q
      (fun i => (rootedParentInput (d := degree i) (u i ∘ σ i)).val) =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) * preparedRelativeTupleTest C q u := by
  classical
  let U (b : PlaneSlot degree) := u b.1 b.2
  let Uσ (b : PlaneSlot degree) := u b.1 (σ b.1 b.2)
  let V (b : PlaneSlot degree) := (rootedParentInput (d := degree b.1) (u b.1 ∘ σ b.1)).val b.2
  let δ (i : Fin (s + 1)) := (u i (σ i 0)).1
  let p := Equiv.sigmaCongrRight σ
  let I := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let B : ℂ := ∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)
  let F (w : PlaneSlot degree → Leg) (t : Fin s → Position) :=
    ∑ e : I, torusPairing q (preparedPhasedParentSymbol C (secondParentPlacedLegs w t) e q.color)
  have hshift (t : Fin s → Position) : F Uσ t = F V ((secondParentChildShift δ) t) := by
    apply Finset.sum_congr rfl
    intro e _
    apply preparedPhasedParentTest_eq_of_rooted C hT
    exact secondParentRootedLegs_eq_of_childShift Uσ t e δ
  have hsign (t : Fin s → Position) : F Uσ t = B * F U t := by
    let v := secondParentPlacedLegs U t
    let vσ := secondParentPlacedLegs Uσ t
    have hu : vσ = v ∘ p := by funext b; cases b; rfl
    let φ (w : PlaneSlot degree → Leg) :=
      ∏ i, ∏ j : Fin (2 * (degree i + 1)), fermiPhase (w ⟨i, j⟩).2 (w ⟨i, j⟩).1
    have hφ : φ vσ = φ v := by
      rw [hu]
      apply Finset.prod_congr rfl
      intro i _
      exact Equiv.prod_comp (σ i) (fun j => fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1)
    let E : I ≃ I :=
      ⟨fun e => e.trans p.toEmbedding, fun e => e.trans p.symm.toEmbedding,
        fun e => Function.Embedding.ext fun _ => p.symm_apply_apply _,
        fun e => Function.Embedding.ext fun _ => p.apply_symm_apply _⟩
    have hterm (e : I) :
        torusPairing q (preparedPhasedParentSymbol C vσ e q.color) =
          B * torusPairing q (preparedPhasedParentSymbol C v (E e) q.color) := by
      refine Eq.trans ?_ (preparedTorusPairing_const_mul q B (preparedPhasedParentSymbol C v (E e) q.color))
      apply congrArg (torusPairing q)
      funext k
      change φ vσ * parentOrderedSymbol C
        (fun b => planeFieldAt (vσ b)) e q.color k =
        B * (φ v * parentOrderedSymbol C
          (fun b => planeFieldAt (v b)) (E e) q.color k)
      rw [hφ, hu]
      have h := parentOrderedSymbol_permute_inputs
        C hC v σ e q.color k
      change parentOrderedSymbol C (fun b => planeFieldAt ((v ∘ p) b))
        e q.color k = B * parentOrderedSymbol C
          (fun b => planeFieldAt (v b)) (E e) q.color k at h
      rw [h, mul_left_comm]
    simp only [F, Finset.mul_sum]
    exact Fintype.sum_equiv E _ _ hterm
  change (∑' t, F V t) = B * ∑' t, F U t
  calc
    _ = ∑' t, F V (secondParentChildShift δ t) := ((secondParentChildShift δ).tsum_eq (F V)).symm
    _ = ∑' t, F Uσ t := tsum_congr fun t => (hshift t).symm
    _ = _ := (tsum_congr hsign).trans tsum_mul_left

/-- One signed relative datum of an arbitrary prepared parent. Child
coefficients are read before translating their words. The factorial is the
parent insertion factorial in GMT17 (6.58), pp. 58–59. -/
noncomputable def preparedParentTest {n d j : ℕ}
    (K : Fin (n + 1) → PlaneKernel) (C : Leg → Leg → ℂ) (q : Probe j (2 * (d + 1)))
    (A : SecondParentRelativeDatum n d) : ℂ :=
  (((n + 1).factorial : ℂ)⁻¹ * ∏ i, K i (A.1 i).1 (A.1 i).2.val) *
    torusPairing q (preparedPhasedParentSymbol C (secondParentRelativeLegs A) A.2.2 q.color)

private theorem preparedParentFixedDegrees_tsum_eq_signedAverage {n d j : ℕ}
    (K L : Fin (n + 1) → PlaneKernel) (cov : Leg → Leg → ℂ) (hT : PreparedParentTranslation cov)
    (hC : ∀ x y, cov x y = -cov y x)
    (q : Probe j (2 * (d + 1))) (degree : Fin (n + 1) → ℕ)
    (hsK : Summable (preparedParentTest K cov q))
    (hsL : Summable (preparedParentTest L cov q))
    (hL : ∀ i (v : RootedTopWord (degree i)),
      L i (degree i) v.val = secondSignedChildAverage (K i) (degree i) v.val) :
    (∑' A, preparedParentTest K cov q (secondParentDegreeSplit n d ⟨degree, A⟩)) =
      ∑' A, preparedParentTest L cov q (secondParentDegreeSplit n d ⟨degree, A⟩) := by
  classical
  let W := ∀ i, RootedTopWord (degree i)
  let T := (Fin n → Position) × (Fin (2 * (d + 1)) ↪ PlaneSlot degree)
  let F (K' : Fin (n + 1) → PlaneKernel) (u : W) :=
    (∏ i, K' i (degree i) (u i).val) * preparedRelativeTupleTest cov q (fun i => (u i).val)
  let J (K' : Fin (n + 1) → PlaneKernel) (A : W × T) :=
    preparedParentTest K' cov q (secondParentDegreeSplit n d ⟨degree, A⟩)
  have hj (K' : Fin (n + 1) → PlaneKernel) (h : Summable (preparedParentTest K' cov q)) :
      Summable (J K') := ((secondParentDegreeSplit n d).summable_iff.mpr h).sigma_factor degree
  have hslice (K' : Fin (n + 1) → PlaneKernel) (h : Summable (J K')) (u : W) :
      HasSum (fun A : T => J K' (u, A)) (((n + 1).factorial : ℂ)⁻¹ * F K' u) := by
    have hU := h.prod_factor u
    convert hU.hasSum using 1
    rw [hU.tsum_prod' (fun t => hU.prod_factor t)]
    let A : ℂ := ((n + 1).factorial : ℂ)⁻¹
    let C : ℂ := ∏ i, K' i (degree i) (u i).val
    let g (t : Fin n → Position) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
      torusPairing q (preparedPhasedParentSymbol cov
        (secondParentPlacedLegs (fun b => (u b.1).val b.2) t) e q.color)
    change A * (C * (∑' t, ∑ e, g t e)) = ∑' t, ∑' e, (A * C) * g t e
    simp only [tsum_fintype, ← Finset.mul_sum, ← tsum_mul_left, mul_assoc]
  have htsum (K' : Fin (n + 1) → PlaneKernel) (h : Summable (J K')) :
      (∑' A, J K' A) = ((n + 1).factorial : ℂ)⁻¹ * ∑' u, F K' u := by
    rw [h.tsum_prod' (fun u => (hslice K' h u).summable)]
    simp_rw [fun u => (hslice K' h u).tsum_eq, tsum_mul_left]
  have hf : Summable (F K) := by
    let B : ℂ := ((n + 1).factorial : ℂ)
    have hB : B ≠ 0 := by
      dsimp only [B]
      exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have h := (hj K hsK).prod
    refine (h.mul_left B).congr fun u => ?_
    change B * (∑' t : T, J K (u, t)) = F K u
    rw [(hslice K (hj K hsK) u).tsum_eq, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
  let Perms := ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))
  let p (σ : Perms) (i : Fin (n + 1)) := if degree i = 0 then 1 else σ i
  let R (σ : Perms) : Equiv.Perm W := Equiv.piCongrRight (fun i => secondRootedChildPerm (p σ i))
  let B : ℂ := ∏ i, ((2 * (degree i + 1)).factorial : ℂ)⁻¹
  have hcard : B * (Fintype.card Perms : ℂ) = 1 := by
    rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Fintype.card_perm, Fintype.card_fin, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _)]
  have hrow (i : Fin (n + 1)) (u : W) :
      L i (degree i) (u i).val = ((2 * (degree i + 1)).factorial : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * (degree i + 1))),
          ((Equiv.Perm.sign (if degree i = 0 then 1 else σ) : ℤ) : ℂ) *
            K i (degree i) (secondRootedChildPerm (if degree i = 0 then 1 else σ) (u i)).val := by
    rw [hL, secondSignedChildAverage]
    by_cases hi : degree i = 0
    · simp only [ite_eq_left hi, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      have h₀ : secondRootedChildPerm (1 : Equiv.Perm (Fin (2 * (degree i + 1)))) (u i) = u i :=
        rootedParentInput_idem _
      have hfac : ((2 * (degree i + 1)).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (2 * (degree i + 1))
      simp only [h₀, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac,
        one_mul]
    · rw [ite_eq_right hi]
      simp only [ite_eq_right hi]
      rfl
  have hterm (u : W) : F L u = B * ∑ σ : Perms, F K (R σ u) := by
    unfold F
    simp only [hrow, Finset.prod_mul_distrib, Fintype.prod_sum, mul_assoc, Finset.sum_mul]
    apply congrArg (B * ·)
    apply Finset.sum_congr rfl
    intro σ _
    have h := preparedRelativeTupleTest_repinned_permute cov hT hC q (fun i => (u i).val) (p σ)
    change preparedRelativeTupleTest cov q (fun i => (R σ u i).val) = _ at h
    rw [h]
    show (∏ i, ((Equiv.Perm.sign (p σ i) : ℤ) : ℂ)) *
      ((∏ i, K i (degree i) (R σ u i).val) * preparedRelativeTupleTest cov q (fun i => (u i).val)) = _
    ac_rfl
  have hsum :
      (∑' u, F L u) = B * ∑ σ : Perms, ∑' u, F K (R σ u) := by
    rw [tsum_congr hterm, tsum_mul_left]
    apply congrArg (B * ·)
    exact Summable.tsum_finsetSum (fun σ _ => (R σ).summable_iff.mpr hf)
  rw [show (∑' A, J K A) = _ from htsum K (hj K hsK),
      show (∑' A, J L A) = _ from htsum L (hj L hsL), hsum]
  simp_rw [fun σ => (R σ).tsum_eq (F K), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc B, hcard, one_mul]

/-- Positive-degree child coefficients may be antisymmetrized inside the
joint translated parent. Absolute summability is used in the original
and replacement parent sums, at the fixed insertion count. -/
theorem preparedParentTest_tsum_eq_of_signedAverage {n d j : ℕ}
    (K L : Fin (n + 1) → PlaneKernel) (cov : Leg → Leg → ℂ) (hT : PreparedParentTranslation cov)
    (hC : ∀ x y, cov x y = -cov y x)
    (q : Probe j (2 * (d + 1)))
    (hsK : Summable (preparedParentTest K cov q))
    (hsL : Summable (preparedParentTest L cov q))
    (hL : ∀ i m (v : RootedTopWord m),
      L i m v.val = secondSignedChildAverage (K i) m v.val) :
    (∑' A, preparedParentTest K cov q A) = ∑' A, preparedParentTest L cov q A := by
  let E := secondParentDegreeSplit n d
  rw [← E.tsum_eq (preparedParentTest K cov q), ← E.tsum_eq (preparedParentTest L cov q)]
  have hK := E.summable_iff.mpr hsK
  have hL' := E.summable_iff.mpr hsL
  change (∑' A, (preparedParentTest K cov q ∘ E) A) =
    ∑' A, (preparedParentTest L cov q ∘ E) A
  rw [hK.tsum_sigma, hL'.tsum_sigma]
  exact tsum_congr fun degree =>
    preparedParentFixedDegrees_tsum_eq_signedAverage K L cov hT hC q degree hsK hsL (fun i => hL i _)

private theorem preparedTorusPairing_sum_of_continuous {ι : Type*} [Fintype ι] {d j : ℕ}
    (q : Probe (j + 1) (2 * (d + 1))) (F : ι → (Fin (2 * (d + 1)) → Momentum) → ℂ)
    (hF : ∀ i, Continuous (F i)) :
    torusPairing q (fun k => ∑ i, F i k) = ∑ i, torusPairing q (F i) := by
  classical
  let f (i : ι) (p : FreeMomenta (2 * d + 1)) :=
    F i (torusConservingMomenta q.color p) * ∏ j, (q.packet j).density (torusConservingMomenta q.color p j)
  have hf (i : ι) : MeasureTheory.Integrable (f i) := integrable_torusTest_of_continuous q (hF i)
  let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (2 * d + 1)))⁻¹
  change B * (∫ p : FreeMomenta (2 * d + 1), _) = ∑ i, B * ∫ p, f i p
  rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum _ (fun i _ => hf i)]
  apply congrArg (B * ·)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  exact Finset.sum_mul _ _ _

/-- At a fixed parent placement the conserving probe turns the signed
fast contraction in (6.58) into the sum of the tested finite tuple
responses. The exponential factorial remains outside the ordered
external embeddings. -/
theorem contractPreparedChildren_torusPairing_eq_ordered {s d j : ℕ}
    (z : ℝ) (P : Fin (s + 1) → TreeWords) (q : Probe (j + 1) (2 * (d + 1))) :
    let M (t : ∀ i, Fin (P i).length) := fun i => (P i).get (t i)
    let degree (t : ∀ i, Fin (P i).length) := fun i => (M t i).1
    let field (t : ∀ i, Fin (P i).length) (b : PlaneSlot (degree t)) := (M t b.1).2.field b.2
    torusPairing q ((contractFastChildren j z P).symbol d q.color) =
      ((s + 1).factorial : ℂ)⁻¹ * ∑ t : ∀ i, Fin (P i).length,
        (∏ i, (M t i).2.weight) *
        ∑ e, torusPairing q (parentOrderedSymbol (dressedLine j z) (field t) e q.color) := by
  classical
  intro M degree field
  let I := ∀ i, Fin (P i).length
  let B : ℂ := ((s + 1).factorial : ℂ)⁻¹
  let weight (t : I) := ∏ i, (M t i).2.weight
  let F (t : I) (e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree t)) :=
    parentOrderedSymbol (dressedLine j z) (field t) e q.color
  let G (t : I) (k : Fin (2 * (d + 1)) → Momentum) := B * weight t * ∑ e, F t e k
  have hF (t : I) (e) : Continuous (F t e) := continuous_parentOrderedSymbol _ _ _ _
  have hG (t : I) : Continuous (G t) :=
    continuous_const.mul (continuous_finsetSum _ fun e _ => hF t e)
  have hsymbol : (contractFastChildren j z P).symbol d q.color = fun k => ∑ t : I, G t k :=
    funext fun k => contractFastChildren_symbol_ordered j z P d q.color k
  rw [hsymbol]
  change torusPairing q (fun k => ∑ t : I, G t k) =
    B * ∑ t : I, weight t * ∑ e, torusPairing q (F t e)
  calc
    _ = ∑ t : I, torusPairing q (G t) := preparedTorusPairing_sum_of_continuous q G hG
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      calc
        _ = (B * weight t) * torusPairing q (fun k => ∑ e, F t e k) :=
          preparedTorusPairing_const_mul q (B * weight t) (fun k => ∑ e, F t e k)
        _ = (B * weight t) * ∑ e, torusPairing q (F t e) :=
          congrArg ((B * weight t) * ·) (preparedTorusPairing_sum_of_continuous q (F t) (hF t))
        _ = _ := mul_assoc _ _ _

/-- The native dressed covariance obeys the geometric hypothesis of the
relative parent at every shell. -/
theorem dressedLine_preparedParentTranslation (j : ℕ) (z : ℝ) :
    PreparedParentTranslation (dressedLine j z) := by
  rintro t ⟨x, γ⟩ ⟨y, β⟩
  by_cases h : γ = β
  · subst β
    simp only [dressedLine, planeCovariance, ite_true, add_sub_add_right_eq_sub, fermiPhase_add]
    let g : ℂ := ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
      ∫ p, positionCharacter (-p) (x - y) * covarianceLift j z γ p
    change (fermiPhase γ x * fermiPhase γ t * (fermiPhase γ y * fermiPhase γ t)) * g =
      (fermiPhase γ x * fermiPhase γ y) * g
    calc
      _ = fermiPhase γ t ^ 2 * ((fermiPhase γ x * fermiPhase γ y) * g) := by ring
      _ = _ := by rw [fermiPhase_sq, one_mul]
  · simp [dressedLine, planeCovariance, h]

/-- The second-shell specialization obtains both signed parent series
from the same finite Wick mass, before averaging either family. -/
theorem secondMixedRelativeTest_tsum_eq_of_preparedParent {n d : ℕ}
    (K L : Fin (n + 1) → PlaneKernel) (Q : PlaneKernel)
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (q : Probe 2 (2 * (d + 1)))
    (hTK : ∀ i, PlaneTranslationInvariant (K i)) (hTL : ∀ i, PlaneTranslationInvariant (L i))
    (hK : ∀ i m v, ‖K i m v‖ₑ ≤ ‖Q m v‖ₑ) (hL : ∀ i m v, ‖L i m v‖ₑ ≤ ‖Q m v‖ₑ)
    (hMass : (∑' i, planeSecondWickMass Q z n d i) < ⊤)
    (hAvg : ∀ i m (v : RootedTopWord m),
      L i m v.val = secondSignedChildAverage (K i) m v.val) :
    (∑' A, secondMixedRelativeTest K z q A) = ∑' A, secondMixedRelativeTest L z q A :=
  preparedParentTest_tsum_eq_of_signedAverage K L (dressedLine 1 z)
    (dressedLine_preparedParentTranslation 1 z) (planeCovariance_skew_of_norm_lt_one 1 hz)
    q (secondMixedRelativeTest_summable_of_wickMass K Q z q hTK hK hMass)
    (secondMixedRelativeTest_summable_of_wickMass L Q z q hTL hL hMass) hAvg

/-- A single prepared input with at most four fields makes no fast
quartic contribution. With four retained slots the fast complement is
empty, so the carry belongs to the separate all-slow term. -/
theorem contractPreparedChild_fastQuartic_eq_zero (j : ℕ) (z : ℝ)
    (P : Fin 1 → TreeWords)
    (hP : ∀ (i : Fin 1) (m : Fin (P i).length), ((P i).get m).1 ≤ 1)
    (q : Probe (j + 1) 4) :
    torusPairing q ((contractFastChildren j z P).symbol 1 q.color) = 0 := by
  rw [contractPreparedChildren_torusPairing_eq_ordered (j := j) (d := 1)]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro t _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro e _
  let degree : Fin 1 → ℕ := fun i => ((P i).get (t i)).1
  let D : PlaneWickDatum 1 1 := ⟨degree, e, fun _ => (0, 0)⟩
  have hlen := selection_fast_length e
  change (planeInternalSlots D).length + 4 = 2 * (∑ i : Fin 1, (degree i + 1)) at hlen
  rw [Fin.sum_univ_one] at hlen
  have hzero : (planeInternalSlots D).length = 0 := by
    have hdegree : degree 0 ≤ 1 := hP 0 (t 0)
    omega
  have hempty : (planeInternalSlots D).isEmpty = true := by
    rw [List.length_eq_zero_iff.mp hzero]
    rfl
  have hsymbol (k : Fin 4 → Momentum) :
      parentOrderedSymbol (dressedLine j z) (fun b : PlaneSlot degree =>
        ((P b.1).get (t b.1)).2.field b.2) e q.color k = 0 := by
    unfold parentOrderedSymbol
    change (if (planeInternalSlots D).isEmpty then 0 else _) = 0
    rw [hempty, ite_eq_left rfl]
  unfold torusPairing
  apply mul_eq_zero_of_right
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [] with p
  exact mul_eq_zero_of_left (hsymbol (torusConservingMomenta q.color p)) _

/-- The conserving test of an arbitrary family of summed prepared
children equals the joint relative placement sum at the same parent.
The hypotheses are the placement and symbol masses used by D4/D6.
For an individual guarded printed tree these masses come from its
weighted placement estimates. -/
theorem placedChildren_test_hasSum_of_placementMass {s d j : ℕ}
    {P : Fin (s + 1) → Type} [Countable (ChildPositions P)]
    (F : ∀ i, Position → P i → TreeWords) (z : ℝ) (x : Position)
    (q : Probe (j + 1) (2 * (d + 1)))
    (hChild : ∀ i y, Summable (fun p => (F i y p).weightMass))
    (hParent : Summable (fun p => (placedChildren j z x p F).weightMass))
    (hSymbol : Summable (fun p => (placedChildren j z x p F).symbolMass d)) :
    HasSum (fun p => torusPairing q ((placedChildren j z x p F).symbol d q.color))
      ((placedChildrenSeries j z x (fun i y => placedWordSeries (F i y))).test q) := by
  rw [placedChildrenSeries_eq_placedWordSeries_of_summable_mass F j z x hChild hParent]
  let T := fun p => placedChildren j z x p F
  have he (k : Fin (2 * (d + 1)) → Momentum) :
      (∑' u, (placedWordSeries T) u * wordShapeSymbol d q.color k u) =
        ∑' p, (T p).symbol d q.color k := by
    have h := hSymbol.of_nonneg_of_le
      (g := fun p => (T p).sumWords
        (fun M => ‖M.2.weight * wordShapeSymbol d q.color k (wordShape M)‖))
      (fun p => by rw [TreeWords.sumWords_eq_sum_get]; positivity)
      (fun p => (T p).sumWords_norm_wordShapeSymbol_le d q.color k)
    rw [(hasSum_placedWordSeries_read_of_summable_norm T _ h).tsum_eq]
    exact tsum_congr fun p => (T p).read_wordShapeSymbol d q.color k
  change HasSum _ (torusPairing q (fun k => ∑' u, (placedWordSeries T) u *
    wordShapeSymbol d q.color k u))
  simp_rw [he]
  exact treeWords_hasSum_torusPairing_of_symbolMass T q hSymbol

end TiltedIsing.Impl.Reference.GMT17Printed
