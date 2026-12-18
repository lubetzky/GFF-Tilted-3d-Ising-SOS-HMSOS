-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeFields
public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Splitting positions in a signed reference contraction -/

public section

namespace TiltedIsing.Impl.RG

/-- Each complete word is pinned at one of its own occurrences, and the
centers are pinned at the owner of the globally fixed occurrence. -/
abbrev GaussianOccurrenceFamily.PinnedVertexPositions
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r) (X : Type*) [Zero X] :=
  {z : Fin r → X // z root = 0} ×
    ((i : Fin r) → {y : Fin (A.words i).length → X // y (pivot i) = 0})

/-- Splitting absolute occurrence positions into vertex centers and
internally pinned tuples is an exact bijection. The pivot of the root
word is the fixed external occurrence. -/
@[expose] noncomputable def GaussianOccurrenceFamily.vertexPositionEquiv
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    (X : Type*) [AddCommGroup X] :
    {x : Fin N → X // x ((A.words root).get (pivot root)) = 0} ≃
      A.PinnedVertexPositions pivot root X where
  toFun x :=
    (⟨fun i => x.val ((A.words i).get (pivot i)), x.property⟩,
      fun i => ⟨fun j => x.val ((A.words i).get j) - x.val ((A.words i).get (pivot i)),
        sub_self _⟩)
  invFun y := ⟨fun j => (y.2 (A.owner j)).val (A.wordSlot j) + y.1.val (A.owner j), by
    let k := (A.words root).get (pivot root)
    have hk : (⟨A.owner k, A.wordSlot k⟩ : Σ i, Fin (A.words i).length) = ⟨root, pivot root⟩ :=
      A.word_slots_bijective.1 (A.get_wordSlot k)
    change (y.2 (A.owner k)).val (A.wordSlot k) + y.1.val (A.owner k) = 0
    rw [show _ = (y.2 root).val (pivot root) + y.1.val root from
      congrArg (fun slot : Σ i, Fin (A.words i).length =>
        (y.2 slot.1).val slot.2 + y.1.val slot.1) hk, (y.2 root).property, y.1.property, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    dsimp only
    rw [A.get_wordSlot, sub_add_cancel]
  right_inv y := by
    have he (i : Fin r) (k : Fin (A.words i).length) :
        (⟨A.owner ((A.words i).get k), A.wordSlot ((A.words i).get k)⟩ :
          Σ j, Fin (A.words j).length) = ⟨i, k⟩ :=
      A.word_slots_bijective.1 (A.get_wordSlot ((A.words i).get k))
    let f (slot : Σ i, Fin (A.words i).length) := (y.2 slot.1).val slot.2 + y.1.val slot.1
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change f ⟨A.owner _, A.wordSlot _⟩ = _
      rw [he]
      simp only [f, (y.2 i).property, zero_add]
    · funext i
      apply Subtype.ext
      funext j
      change f ⟨A.owner _, A.wordSlot _⟩ - f ⟨A.owner _, A.wordSlot _⟩ = _
      rw [he, he]
      simp only [f, (y.2 i).property, zero_add, add_sub_cancel_right]

/-- Reassembly gives each original word in its given order as its
pinned tuple translated by the corresponding center. -/
theorem GaussianOccurrenceFamily.vertexPositionEquiv_symm_child
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    {X : Type*} [AddCommGroup X] (y : A.PinnedVertexPositions pivot root X)
    (i : Fin r) (k : Fin (A.words i).length) :
    ((A.vertexPositionEquiv pivot root X).symm y).val ((A.words i).get k) =
      (y.2 i).val k + y.1.val i := by
  have h : (⟨A.owner ((A.words i).get k), A.wordSlot ((A.words i).get k)⟩ :
      Σ j, Fin (A.words j).length) = ⟨i, k⟩ :=
    A.word_slots_bijective.1 (A.get_wordSlot ((A.words i).get k))
  exact congrArg (fun slot : Σ j, Fin (A.words j).length =>
    (y.2 slot.1).val slot.2 + y.1.val slot.1) h

/-- Reindex the sum on the entire pinned word into its vertex centers
and complete pinned child words. Absolute summability justifies the
iterated sum, including the relative-position slope tests. -/
theorem GaussianOccurrenceFamily.tsum_eq_vertexPositions
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    {X : Type*} [AddCommGroup X]
    {F : {x : Fin N → X // x ((A.words root).get (pivot root)) = 0} → ℂ}
    (hF : Summable F) :
    (∑' x, F x) = ∑' z : {z : Fin r → X // z root = 0},
      ∑' y : (i : Fin r) → {y : Fin (A.words i).length → X // y (pivot i) = 0},
        F ((A.vertexPositionEquiv pivot root X).symm (z, y)) := by
  let E := A.vertexPositionEquiv pivot root X
  rw [← E.symm.tsum_eq F]
  exact (hF.comp_injective E.symm.injective).tsum_prod

/-- In the signed Gaussian integrand the center momenta are the sums
of the full incoming physical momenta at each vertex. The input color
mask is retained. At reciprocal total momentum the center character
is identically one, leaving the product of complete pinned words. -/
theorem jetKernelOneStepMaskedInputProduct_vertexPhase
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    (y : A.PinnedVertexPositions pivot root (ℤ × ℤ))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (a : Fin (q + q + n) → JetLeg)
    (k : Fin (q + q + n) → ℝ × ℝ) :
    let x := ((A.vertexPositionEquiv pivot root (ℤ × ℤ)).symm y).val
    let b (i : Fin r) := (a ∘ (A.words i).get)
    let u (i : Fin r) := (k ∘ (A.words i).get)
    let phase (i : Fin r) := jetSymbolPhase (fun j => (b i j).1) (u i)
    let mom (i : Fin r) := jetWordMomentum p (b i) + jetQuasiMomentum (fun j => (b i j).1) (u i)
    jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A mask K) (fun j => (a j, x j)) *
        jetSymbolPhase (fun j => (a j).1) k x =
      ∏ i, (jetKernelOneStepMaskedInput A mask K i (b i) (y.2 i).val * phase i (y.2 i).val) *
        renormalizedLatticeCharacter (mom i) (y.1.val i) := by
  intro x b u phase mom
  have hphase : jetSymbolPhase (fun j => (a j).1) k x =
      ∏ i, phase i (fun j => x ((A.words i).get j)) := by
    let F (j : Fin (q + q + n)) : ℂ :=
      (jetLabelSign (a j).1 * momentumPairing (k j) (rgIntegerDisplacement (x j)) : ℂ)
    change Complex.exp (Complex.I * ∑ j, F j) =
      ∏ i, Complex.exp (Complex.I * ∑ j, F ((A.words i).get j))
    rw [← A.wordSlotsEquiv.sum_comp F, Fintype.sum_sigma, Finset.mul_sum, Complex.exp_sum]
    rfl
  rw [hphase, jetKernelOneStepInputProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hx : (fun j => x ((A.words i).get j)) = fun j => (y.2 i).val j + y.1.val i :=
    funext (A.vertexPositionEquiv_symm_child pivot root y i)
  change jetKernelOneStepMaskedInput A mask K i (b i) (fun j => x ((A.words i).get j)) *
    phase i (fun j => x ((A.words i).get j)) = _
  have hp : phase i (fun j => (y.2 i).val j + y.1.val i) =
      phase i (y.2 i).val * renormalizedLatticeCharacter
        (jetQuasiMomentum (fun j => (b i j).1) (u i)) (y.1.val i) :=
    jetSymbolPhase_translate (fun j => (b i j).1) (u i) (y.2 i).val (y.1.val i)
  rw [hx, jetKernelOneStepMaskedInput_translate, hp]
  dsimp only [mom]
  rw [jetLatticeCharacter_momentum_add]
  ring

end TiltedIsing.Impl.RG
