-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickAnchoring
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
import TiltedIsing.Impl.RG.JetKernelLocalReadout

/-! # The signed Wick expansion with the actual quartic color mask -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

private theorem localQuartic_const_positions
    (p : Fin 2 → ℝ × ℝ) (c : ℂ) (n : ℕ) (b : Fin n → JetLeg)
    (y : Fin n → ℤ × ℤ) (hy : ∀ i j, y i = y j) :
    (jetLocalQuartic p c).value n b y = (jetLocalQuartic p c).value n b (fun _ => 0) := by
  by_cases hn : n = 4
  · subst n
    simp only [jetLocalQuartic, JetKernel.onsite_value, ite_eq_left hy, implies_true, ite_true]
  · simp [jetLocalQuartic, JetKernel.onsite, hn]

/-- The masked product of local quartic endpoints vanishes unless all
occurrences of each endpoint have the same site. At those sites the
product equals its value at the origin, with the original word order
and the label mask retained (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem jetKernelOneStepMaskedQuartic_inputProduct_eq_ite
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (c : Fin r → ℂ) (a : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → ℤ × ℤ) :
    let V (y : Fin (q + q + n) → ℤ × ℤ) :=
      jetKernelOneStepInputProduct A
        (jetKernelOneStepMaskedInput A mask (fun i => jetLocalQuartic p (c i)))
        (fun i => (a i, y i))
    V x = if ∀ i j, A.owner i = A.owner j → x i = x j then V (fun _ => 0) else 0 := by
  classical
  intro V
  split_ifs with h
  · apply Finset.prod_congr rfl
    intro v _
    let b (j : Fin (A.words v).length) := a ((A.words v).get j)
    let y (j : Fin (A.words v).length) := x ((A.words v).get j)
    have hy (i j : Fin (A.words v).length) : y i = y j :=
      h _ _ ((A.support v _ (List.get_mem _ _)).trans (A.support v _ (List.get_mem _ _)).symm)
    change jetKernelOneStepMaskedInput A mask (fun i => jetLocalQuartic p (c i)) v b y =
      jetKernelOneStepMaskedInput A mask (fun i => jetLocalQuartic p (c i)) v b (fun _ => 0)
    simp only [jetKernelOneStepMaskedInput,
      localQuartic_const_positions p (c v) _ b y hy]
  · push Not at h
    obtain ⟨i, j, hij, hne⟩ := h
    let v := A.owner i
    have hi : (A.words v).get (A.wordSlot i) = i := A.get_wordSlot i
    have hj : ∃ k : Fin (A.words v).length, (A.words v).get k = j := by
      dsimp only [v]
      rw [hij]
      exact ⟨A.wordSlot j, A.get_wordSlot j⟩
    obtain ⟨k, hk⟩ := hj
    have hz : (jetLocalQuartic p (c v)).value (A.words v).length
        (fun u => a ((A.words v).get u)) (fun u => x ((A.words v).get u)) = 0 :=
      jetLocalQuartic_isOnsite p (c v) _ _ _
        (fun hd => hne (by simpa only [hi, hk] using hd (A.wordSlot i) k))
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    change (if mask v (fun u => a ((A.words v).get u)) then
      (jetLocalQuartic p (c v)).value _ (fun u => a ((A.words v).get u))
        (fun u => x ((A.words v).get u)) else 0) = 0
    rw [hz, ite_self]

/-- Exact reindexing of the position moment for a fixed internal label
assignment in the normalized masked two-leg contraction. The root is
the owner of external slot zero. The expansion retains the color
mask, the factorial conversion, the connectedness indicator and both
Wick signs (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem jetKernelOneStepMaskedQuartic_normalizedMoment_eq_rooted
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (hword : ∀ v, 0 < (A.words v).length) (heven : ∀ v, Even (A.words v).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (c : Fin r → ℂ) (g : JetKernelOneStepPairingData p)
    (b : Fin (q + q) → JetLeg) (a : Fin 2 → JetLeg) (test : (ℤ × ℤ) → ℂ) :
    let V (x : Fin (q + q + 2) → ℤ × ℤ) :=
      jetKernelOneStepInputProduct A
        (jetKernelOneStepMaskedInput A mask (fun i => jetLocalQuartic p (c i)))
        (fun i => (Fin.append b a i, x i))
    let C (x : Fin (q + q + 2) → ℤ × ℤ) :=
      jetKernelOneStepCovariance g.value (fun i => (b i, x (Fin.castAdd 2 i)))
    (∑' x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ),
      let z := Fin.append x.1 ![0, x.2]
      jetKernelOneStepDatumNormalization A * (V z * renormalizedVertexCumulant A (C z)) * test x.2) =
    (jetKernelOneStepDatumNormalization A * V (fun _ => 0) * A.wickSign) *
      ∑' y : {y : Fin r → ℤ × ℤ // y (A.owner (Fin.natAdd (q + q) 0)) = 0},
        (∑ σ : Equiv.Perm (Fin q),
          if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
          then gaussianMomentCoefficient (C (y.val ∘ A.owner)) σ else 0) *
            test (y.val (A.owner (Fin.natAdd (q + q) 1))) := by
  classical
  intro V C
  let F (x : Fin (q + q + 2) → ℤ × ℤ) :=
    jetKernelOneStepDatumNormalization A * (V x * renormalizedVertexCumulant A (C x)) *
      test (x (Fin.natAdd (q + q) 1))
  have hV (x : Fin (q + q + 2) → ℤ × ℤ) :
      V x = if ∀ i j, A.owner i = A.owner j → x i = x j then V (fun _ => 0) else 0 :=
    jetKernelOneStepMaskedQuartic_inputProduct_eq_ite A mask c (Fin.append b a) x
  have hsite (x : Fin (q + q + 2) → ℤ × ℤ)
      (hx : ∃ i j, A.owner i = A.owner j ∧ x i ≠ x j) : F x = 0 := by
    obtain ⟨i, j, hij, hne⟩ := hx
    dsimp only [F]
    rw [hV, ite_eq_right (fun h => hne (h i j hij)), zero_mul, mul_zero, zero_mul]
  have hext (x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ)) :
      F (Fin.append x.1 ![0, x.2]) =
        jetKernelOneStepDatumNormalization A *
          (V (Fin.append x.1 ![0, x.2]) *
            renormalizedVertexCumulant A (C (Fin.append x.1 ![0, x.2]))) * test x.2 := by
    simp only [F, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp only [← hext]
  rw [A.referenceWick_tsum_anchored_sites hword F hsite, ← tsum_mul_left]
  apply tsum_congr
  intro y
  have hy : ∀ i j, A.owner i = A.owner j → (y.val ∘ A.owner) i = (y.val ∘ A.owner) j :=
    fun _ _ h => congrArg y.val h
  dsimp only [F, Function.comp_apply]
  rw [hV, ite_eq_left hy, jetKernelOneStep_cumulant_eq_wick_graph_sum A heven]
  ring

end TiltedIsing.Impl.RG
