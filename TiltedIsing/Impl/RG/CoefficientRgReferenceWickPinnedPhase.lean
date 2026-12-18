-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactIntegral
public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexAnchors
import Mathlib.Tactic

/-! # The complete pinned Wick word has the routed center phase -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceRetainedMomentum_sum {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n)) (v : Fin r)
    (α : Fin n → Fin 4) (b : Fin (q + q) → Fin 4) (u : Fin n → ℝ × ℝ) :
    jetQuasiMomentum ((Fin.append b α) ∘ (A.words v).get)
        ((Fin.append (fun _ => 0) u) ∘ (A.words v).get) =
      ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0 := by
  let f (i : Fin (q + q + n)) := jetLabelSign (Fin.append b α i) •
    (Fin.append (fun _ => 0) u) i
  change (∑ i, f ((A.words v).get i)) = _
  rw [A.sum_word_eq_ownerFiber f v]
  simp only [f, Fin.sum_univ_add, Fin.append_left, Fin.append_right, smul_zero, ite_self,
    Finset.sum_const_zero, zero_add]

/-- The signed plane wave and the vertex translations leave exactly
the routed center charges when the complete Wick word is expressed in
its pinned vertex coordinates. Both retained and internal derivative
labels stay in the original child words
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceWickPinnedProduct_eq_centerPhase
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop) (K : Fin r → JetKernel p)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (m : Fin (q + q + n) → JetMultiIndex) (y : A.PinnedVertexPositions pivot root (ℤ × ℤ)) :
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let a (i : Fin (q + q + n)) : JetLeg := (b i, m i)
    let x := ((A.vertexPositionEquiv pivot root (ℤ × ℤ)).symm y).val
    let x₀ (i : Fin (q + q + n)) := (y.2 (A.owner i)).val (A.wordSlot i)
    let V (x : Fin (q + q + n) → ℤ × ℤ) := jetKernelOneStepInputProduct A
      (jetKernelOneStepMaskedInput A mask K) (fun i => (a i, x i)) *
        jetSymbolPhase α u (x ∘ Fin.natAdd (q + q))
    V x = Complex.exp (∑ v, referenceLatticeFourierPairing (A.wickCenterCharges σ p w α u v)
          ![(y.1.val v).1, (y.1.val v).2]) * V x₀ := by
  intro b a x x₀ V
  let k : Fin (q + q + n) → ℝ × ℝ := Fin.append (fun _ => 0) u
  have hphase (z : Fin (q + q + n) → ℤ × ℤ) :
      jetSymbolPhase (fun i => (a i).1) k z = jetSymbolPhase α u (z ∘ Fin.natAdd (q + q)) := by
    simp [a, b, k, jetSymbolPhase, Fin.sum_univ_add, momentumPairing, Function.comp_apply]
  let mom (v : Fin r) := jetWordMomentum p (a ∘ (A.words v).get) +
    jetQuasiMomentum (b ∘ (A.words v).get) (k ∘ (A.words v).get)
  have hmom (v : Fin r) : mom v = referenceWickAngularMomentum (A.wickCenterCharges σ p w α u v) := by
    simp only [mom, GaussianOccurrenceFamily.wickCenterCharges, referenceWickAngularMomentum_center]
    congr 1
    exact referenceRetainedMomentum_sum A v α _ u
  let y₀ : A.PinnedVertexPositions pivot root (ℤ × ℤ) := (⟨0, rfl⟩, y.2)
  have hx₀ : ((A.vertexPositionEquiv pivot root (ℤ × ℤ)).symm y₀).val = x₀ := by
    funext i
    change x₀ i + 0 = _
    exact add_zero _
  have hχ (v : Fin r) :
      renormalizedLatticeCharacter (mom v) (y.1.val v) =
        Complex.exp (referenceLatticeFourierPairing (A.wickCenterCharges σ p w α u v)
          ![(y.1.val v).1, (y.1.val v).2]) := by
    rw [hmom]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using
      referenceWickAngularMomentum_character (A.wickCenterCharges σ p w α u v)
        ![(y.1.val v).1, (y.1.val v).2]
  have h₁ := jetKernelOneStepMaskedInputProduct_vertexPhase A pivot root y mask K a k
  have h₀ := jetKernelOneStepMaskedInputProduct_vertexPhase A pivot root y₀ mask K a k
  dsimp only at h₁ h₀
  rw [hphase] at h₁ h₀
  rw [hx₀] at h₀
  simp only [y₀, Pi.zero_apply, renormalizedLatticeCharacter, rgIntegerDisplacement,
    Int.cast_zero, sourceMomentumDot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one] at h₀
  dsimp only [V]
  rw [Complex.exp_sum, h₁, h₀, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  change _ * renormalizedLatticeCharacter (mom v) (y.1.val v) = _
  rw [hχ, mul_comm]

end TiltedIsing.Impl.RG
