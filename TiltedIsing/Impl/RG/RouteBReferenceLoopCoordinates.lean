-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickJacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Independent loop coordinates for the retained Wick matching -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Routing is additive jointly in the incoming vertex charges and the free loop momenta. -/
theorem DiracConnectedIncidence.routeMomenta_add
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ}
    (G : DiracConnectedIncidence V q) (a b : V → X)
    (k l : {e : Fin q // e ∉ Set.range G.parentLine} → X) :
    G.routeMomenta (a+b) (k+l) = G.routeMomenta a k + G.routeMomenta b l := by
  apply G.treeLoopEquiv.surjective.injective_comp_right
  funext i
  cases i with
  | inl v =>
    simp only [Function.comp_apply, G.treeLoopEquiv_inl, Pi.add_apply, G.routeMomenta_parentLine,
      smul_add, Finset.sum_add_distrib]
    abel
  | inr e =>
    simp only [Function.comp_apply, G.treeLoopEquiv_inr, Pi.add_apply, G.routeMomenta_loop]

private theorem reverse_divergence
    {V X : Type*} [AddCommGroup X] {q : ℕ}
    (G H : DiracConnectedIncidence V q) (e : Equiv.Perm (Fin q))
    (hs : ∀ i, H.source (e i) = G.target i) (ht : ∀ i, H.target (e i) = G.source i)
    (t : Fin q → X) (v : V) :
    H.momentumDivergence (fun i => -t (e.symm i)) v = G.momentumDivergence t v := by
  unfold DiracConnectedIncidence.momentumDivergence
  refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
  have hS := hs (e.symm i)
  have hT := ht (e.symm i)
  rw [e.apply_symm_apply] at hS hT
  rw [hS, hT]
  split_ifs <;> simp

/-- Reversing the lines of a conserved matching gives the new route after prescribing the
reversed momenta on its own independent loop lines. The roots may differ. -/
theorem DiracConnectedIncidence.routeMomenta_reverse
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ}
    (G H : DiracConnectedIncidence V q) (e : Equiv.Perm (Fin q))
    (hs : ∀ i, H.source (e i) = G.target i) (ht : ∀ i, H.target (e i) = G.source i)
    (a : V → X) (ha : ∑ v, a v = 0)
    (k : {i : Fin q // i ∉ Set.range G.parentLine} → X) :
    H.routeMomenta a (fun i => -G.routeMomenta a k (e.symm i.val)) =
      fun i => -G.routeMomenta a k (e.symm i) := by
  symm
  apply H.eq_routeMomenta_of_conserves
  intro v _
  rw [reverse_divergence G H e hs ht]
  by_cases h : v = G.root
  · subst v
    exact G.routeMomenta_conserves_root a k ha
  · exact G.routeMomenta_conserves a k v h

section

variable {V : Type*} [Fintype V] {q : ℕ} (G H : DiracConnectedIncidence V q)

local notation "Loop(" I ")" => {i : Fin q // i ∉ Set.range (DiracConnectedIncidence.parentLine I)}

private noncomputable def reverseLoop {X : Type*} [AddCommGroup X]
    (e : Equiv.Perm (Fin q)) (a : V → X) (k : Loop(G) → X) : Loop(H) → X :=
  fun i => -G.routeMomenta a k (e.symm i.val)

private theorem reverseLoop_map {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (e : Equiv.Perm (Fin q)) (T : X →+ Y) (a : V → X) (k : Loop(G) → X) :
    reverseLoop G H e (T ∘ a) (T ∘ k) = T ∘ reverseLoop G H e a k := by
  rw [show reverseLoop G H e (T ∘ a) (T ∘ k) =
    (fun i => -G.routeMomenta (T ∘ a) (T ∘ k) (e.symm i.val)) from rfl, G.routeMomenta_map]
  simp [reverseLoop, Function.comp_def]

private noncomputable def reverseLoopEquiv {X : Type*} [AddCommGroup X]
    (e : Equiv.Perm (Fin q))
    (hs : ∀ i, H.source (e i) = G.target i) (ht : ∀ i, H.target (e i) = G.source i)
    (a : V → X) (ha : ∑ v, a v = 0) : (Loop(G) → X) ≃ (Loop(H) → X) where
  toFun := reverseLoop G H e a
  invFun := reverseLoop H G e.symm a
  left_inv k := by
    funext i
    change -H.routeMomenta a (reverseLoop G H e a k) (e i.val) = _
    unfold reverseLoop
    rw [G.routeMomenta_reverse H e hs ht a ha]
    simp
  right_inv k := by
    have hs' (i) : G.source (e.symm i) = H.target i := by
      rw [← ht, e.apply_symm_apply]
    have ht' (i) : G.target (e.symm i) = H.source i := by
      rw [← hs, e.apply_symm_apply]
    funext i
    change -G.routeMomenta a (reverseLoop H G e.symm a k) (e.symm i.val) = _
    unfold reverseLoop
    rw [H.routeMomenta_reverse G e.symm hs' ht' a ha]
    simp

private noncomputable def reverseLoopLinearEquiv {R X : Type*} [Ring R]
    [AddCommGroup X] [Module R X]
    (e : Equiv.Perm (Fin q))
    (hs : ∀ i, H.source (e i) = G.target i) (ht : ∀ i, H.target (e i) = G.source i) :
    (Loop(G) → X) ≃ₗ[R] (Loop(H) → X) where
  __ := reverseLoopEquiv G H e hs ht 0 (by simp)
  map_add' k l := by
    change reverseLoop G H e 0 (k + l) = _
    change reverseLoop G H e 0 (k + l) = reverseLoop G H e 0 k + reverseLoop G H e 0 l
    funext i
    have h := congrFun (G.routeMomenta_add (0 : V → X) 0 k l) (e.symm i.val)
    simpa [reverseLoop, neg_add, add_comm] using congrArg Neg.neg h
  map_smul' c k := by
    change reverseLoop G H e 0 (c • k) = c • reverseLoop G H e 0 k
    let C := (smulAddHom R X) c
    have h0 : C ∘ (0 : V → X) = 0 := funext fun _ => C.map_zero
    rw [show (c • k) = C ∘ k from rfl, ← h0]
    convert reverseLoop_map G H e C (0 : V → X) k using 1
    rw [h0]
    rfl

variable [DecidableEq V]

private theorem reverseLoopLinear_measurePreserving
    (e : Equiv.Perm (Fin q))
    (hs : ∀ i, H.source (e i) = G.target i) (ht : ∀ i, H.target (e i) = G.source i) :
    MeasurePreserving (reverseLoopLinearEquiv (R := ℝ) (X := ReferenceSamplingPlane) G H e hs ht) := by
  let L := Loop(G)
  let L' := Loop(H)
  let E := L → ReferenceSamplingPlane
  let E' := L' → ReferenceSamplingPlane
  let f : E ≃ₗ[ℝ] E' := reverseLoopLinearEquiv G H e hs ht
  let fZ : (L → Fin 2 → ℤ) ≃ₗ[ℤ] (L' → Fin 2 → ℤ) := reverseLoopLinearEquiv G H e hs ht
  let reindex : L ≃ L' := Fintype.equivOfCardEq (G.card_loopLines.trans H.card_loopLines.symm)
  let C : E' ≃ᵐ E := MeasurableEquiv.piCongrLeft (fun _ : L => ReferenceSamplingPlane) reindex.symm
  let Clinear : E' ≃ₗ[ℝ] E :=
    LinearEquiv.piCongrLeft ℝ (fun _ : L => ReferenceSamplingPlane) reindex.symm
  let CZ : (L' → Fin 2 → ℤ) ≃ₗ[ℤ] (L → Fin 2 → ℤ) :=
    LinearEquiv.piCongrLeft ℤ (fun _ : L => Fin 2 → ℤ) reindex.symm
  let T := f.trans Clinear
  let TZ := fZ.trans CZ
  let planeBasis := EuclideanSpace.basisFun (Fin 2) ℝ
  let B := Pi.basis (fun _ : L => planeBasis.toBasis)
  let BZ := Pi.basis (fun _ : L => Pi.basisFun ℤ (Fin 2))
  let castPlane : (Fin 2 → ℤ) →+ ReferenceSamplingPlane :=
    { toFun := fun x => WithLp.toLp 2 (fun i => (x i : ℝ))
      map_zero' := by ext i; simp
      map_add' x y := by ext i; simp }
  have hBasis (j : Σ _ : L, Fin 2) : B j = castPlane ∘ BZ j := by
    funext i
    rw [show B j = Pi.single j.1 (planeBasis j.2) from Pi.basis_apply _ _,
      show BZ j = Pi.single j.1 ((Pi.basisFun ℤ (Fin 2)) j.2) from Pi.basis_apply _ _]
    by_cases h : i = j.1
    · subst i
      simp only [Function.comp_apply, Pi.single_eq_same, planeBasis, EuclideanSpace.basisFun_apply,
        Pi.basisFun_apply]
      ext l
      simp [castPlane, EuclideanSpace.single, Pi.single_apply, apply_ite]
    · simp [Function.comp_apply, Pi.single_eq_of_ne h]
  have hMap (x : L → Fin 2 → ℤ) (i : L) :
      T (castPlane ∘ x) i = castPlane (TZ x i) := by
    have h := congrFun (reverseLoop_map G H e castPlane (0 : V → Fin 2 → ℤ) x) (reindex i)
    have h0 : castPlane ∘ (0 : V → Fin 2 → ℤ) = 0 := by ext; simp
    rw [h0] at h
    simpa [T, TZ, Clinear, CZ, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft',
      f, fZ, reverseLoopLinearEquiv, reverseLoopEquiv, Function.comp_def] using h
  have hMat : LinearMap.toMatrix B B T.toLinearMap =
      (LinearMap.toMatrix BZ BZ TZ.toLinearMap).map (fun x => (x : ℝ)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, Matrix.map_apply,
      B, BZ, Pi.basis_repr, Pi.basisFun_repr]
    change T (B j) i.1 i.2 = (TZ (BZ j) i.1 i.2 : ℝ)
    rw [hBasis, hMap]
    rfl
  have hdet : |LinearMap.det T.toLinearMap| = 1 := by
    rw [← LinearMap.det_toMatrix B, hMat, ← Int.cast_det, LinearMap.det_toMatrix]
    obtain ⟨u, hu⟩ := TZ.isUnit_det'
    rw [← hu]
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hT : MeasurePreserving T := by
    refine ⟨T.toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
    have hn : LinearMap.det T.toLinearMap ≠ 0 := fun h => by simp [h] at hdet
    change Measure.map T.toLinearMap volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, hdet,
      inv_one, ENNReal.ofReal_one, one_smul]
  have hC : MeasurePreserving C := volume_measurePreserving_piCongrLeft _ reindex.symm
  have hConj : (⇑C.symm ∘ ⇑T) = ⇑f := by
    funext k
    change C.symm (C (f k)) = f k
    exact C.symm_apply_apply _
  have hPres := (hC.symm C).comp hT
  rwa [hConj] at hPres

/-- Relabel and reverse all lines of a conserved matching without changing the loop integral.
Each side uses its own selected tree. The affine coordinate change preserves Lebesgue measure
because the linear part and its inverse preserve the integer lattice of loop momenta. -/
theorem DiracConnectedIncidence.integral_routeMomenta_reverse
    (e : Equiv.Perm (Fin q))
    (hs : ∀ i, H.source (e i) = G.target i) (ht : ∀ i, H.target (e i) = G.source i)
    (a : V → ReferenceSamplingPlane) (ha : ∑ v, a v = 0)
    (F : (Fin q → ReferenceSamplingPlane) → ℂ) :
    (∫ k : Loop(H) → ReferenceSamplingPlane, F (H.routeMomenta a k)) =
      ∫ k : Loop(G) → ReferenceSamplingPlane, F (fun i => -G.routeMomenta a k (e.symm i)) := by
  let linear := reverseLoopLinearEquiv (R := ℝ) (X := ReferenceSamplingPlane) G H e hs ht
  let translate := MeasurableEquiv.addLeft (reverseLoop G H e a 0)
  let changeCoordinates := linear.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans translate
  have hlinear := reverseLoopLinear_measurePreserving G H e hs ht
  have htranslate : MeasurePreserving translate := measurePreserving_add_left volume _
  have hchange : MeasurePreserving changeCoordinates := htranslate.comp hlinear
  rw [← hchange.integral_comp' (fun k => F (H.routeMomenta a k))]
  apply integral_congr_ae
  filter_upwards with k
  have hcoord : changeCoordinates k = reverseLoop G H e a k := by
    funext i
    have h := congrFun (G.routeMomenta_add a 0 0 k) (e.symm i.val)
    simpa [changeCoordinates, translate, linear, reverseLoop, reverseLoopLinearEquiv,
      reverseLoopEquiv, neg_add, add_comm] using congrArg Neg.neg h.symm
  change F (H.routeMomenta a (changeCoordinates k)) = _
  rw [hcoord]
  exact congrArg F (G.routeMomenta_reverse H e hs ht a ha k)

end

end TiltedIsing.Impl.RG

