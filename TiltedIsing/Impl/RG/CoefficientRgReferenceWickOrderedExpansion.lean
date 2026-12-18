-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickPinnedSum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceOrderedSymbol
import Mathlib.Tactic

/-! # Signed matching expansion of the full ordered symbol -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The external anchor of a selected contraction is exactly the
zero-th retained slot of its complete word. -/
@[expose] def referenceCompletePinnedEquiv (q n : ℕ) :
    ((Fin (q + q) → ℤ × ℤ) × RGAnchoredPositionTuple n) ≃
      {x : Fin (q + q + (n + 1)) → ℤ × ℤ // x (Fin.natAdd (q + q) 0) = 0} where
  toFun x := ⟨Fin.append x.1 x.2.val, by simp [x.2.property]⟩
  invFun x := (fun j => x.val (Fin.castAdd (n + 1) j),
    ⟨fun j => x.val (Fin.natAdd (q + q) j), x.property⟩)
  left_inv x := by simp
  right_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp

/-- On a fixed positive-degree datum, the plane-wave test of the
normalized signed coefficient can be expanded over the original
Wick permutations, internal labels and pinned complete positions.
All three exchanges with spatial sums use absolute summability at
this datum. The external Fourier wave sits inside the spatial sum
and the retained derivative multiplier accompanies its label
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgOrderedSymbol_eq_wickExpansion_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} {g : JetKernelOneStepPairingData p}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (pivot : (i : Fin r) → Fin (A.words i).length)
    (hword : ∀ i, 2 ≤ (A.words i).length)
    (heven : ∀ i, Even (A.words i).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ) :
    let V := jetKernelOneStepMaskedInput A mask K
    let F := jetKernelOneStepNormalizedContraction A g.value V
    (∀ a, Summable (fun x : RGAnchoredPositionTuple n => ‖F a x.val‖)) ∧
    coefficientRgOrderedSymbol F α u = (jetKernelOneStepDatumNormalization A * A.wickSign) *
      ∑ m : Fin (n + 1) → JetMultiIndex,
        (∑ σ : Equiv.Perm (Fin q), ∑ b : Fin (q + q) → JetLeg,
          ∑' x : {x : Fin (q + q + (n + 1)) → ℤ × ℤ // x (Fin.natAdd (q + q) 0) = 0},
            jetWickMatchingTerm A g.value V σ (fun i =>
              (Fin.append b (fun j => (α j, m j)) i, x.val i)) *
                jetSymbolPhase α u (x.val ∘ Fin.natAdd (q + q))) * jetWordMultiplier α m u := by
  intro V F
  let X := RGAnchoredPositionTuple n
  let Y := Fin (q + q) → ℤ × ℤ
  let J := Fin (q + q) → JetLeg
  let U := Fin (q + q) → JetLeg × (ℤ × ℤ)
  let P := referenceCompletePinnedEquiv q n
  let pin := Fin.natAdd (q + q) (0 : Fin (n + 1))
  let root := A.owner pin
  let _ : Nonempty (Fin r) := ⟨root⟩
  let atPin := A.vertexPivotsAt pivot pin
  have hpin : (A.words root).get (atPin root) = pin := by
    change (A.words (A.owner pin)).get (Function.update pivot (A.owner pin) (A.wordSlot pin)
      (A.owner pin)) = pin
    rw [Function.update_self, A.get_wordSlot]
  let E := (Equiv.subtypeEquivRight (fun x : Fin (q + q + (n + 1)) → ℤ × ℤ =>
    show x pin = 0 ↔ x ((A.words root).get (atPin root)) = 0 by rw [hpin])).trans
      (A.vertexPositionEquiv atPin root (ℤ × ℤ))
  let M (a : Fin (n + 1) → JetLeg) (σ : Equiv.Perm (Fin q)) (b : J)
      (x : {x : Fin (q + q + (n + 1)) → ℤ × ℤ // x pin = 0}) :=
    jetWickMatchingTerm A g.value V σ (fun i => (Fin.append b a i, x.val i))
  have hM (a : Fin (n + 1) → JetLeg) (σ : Equiv.Perm (Fin q)) (b : J) :
      Summable (fun x => ‖M a σ b x‖) := by
    apply E.symm.summable_iff.mp
    exact coefficientRgReferenceWickMatching_pinnedSummable_of_shellControl
      A atPin root hword mask K S hκ hρ hK (Fin.append b a) σ
  let L (a : Fin (n + 1) → JetLeg) (σ : Equiv.Perm (Fin q)) (v : X × U) :=
    jetWickMatchingTerm A g.value V σ (jetKernelOneStepOccurrences v.2 a v.1.val)
  let Q : J × (Y × X) ≃ X × U :=
    (Equiv.prodAssoc J Y X).symm.trans ((Equiv.prodComm (J × Y) X).trans
      ((Equiv.refl X).prodCongr
        (Equiv.arrowProdEquivProdArrow _ (fun _ => JetLeg) (fun _ => ℤ × ℤ)).symm))
  have hQ (a : Fin (n + 1) → JetLeg) (σ : Equiv.Perm (Fin q)) (v : J × (Y × X)) :
      L a σ (Q v) = M a σ v.1 (P v.2) := by
    dsimp only [L, M]
    congr 1
    funext i
    change Fin.append (fun j => (v.1 j, v.2.1 j)) (fun j => (a j, v.2.2.val j)) i =
      (Fin.append v.1 a i, Fin.append v.2.1 v.2.2.val i)
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp
  have hL (a : Fin (n + 1) → JetLeg) (σ : Equiv.Perm (Fin q)) :
      Summable (fun v : X × U => ‖L a σ v‖) := by
    apply Q.summable_iff.mp
    simp_rw [Function.comp_def, hQ]
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun b => (hM a σ b).comp_injective P.injective, Summable.of_finite⟩
  let c := jetKernelOneStepDatumNormalization A * A.wickSign
  have hF (a : Fin (n + 1) → JetLeg) (x : X) :
      F a x.val = c * ∑' y : U, ∑ σ, L a σ (x, y) := by
    unfold F jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
    simp only [jetKernelOneStep_cumulant_eq_wick_graph_sum A heven, L, jetWickMatchingTerm,
      jetKernelOneStepOccurrences, Fin.append_left, c, ← tsum_mul_left,
      mul_assoc, Finset.mul_sum, mul_left_comm]
    rfl
  have hS (a : Fin (n + 1) → JetLeg) (v : X × U) :
      ‖∑ σ, L a σ v‖ ≤ ∑ σ, ‖L a σ v‖ := norm_sum_le _ _
  have hT (a : Fin (n + 1) → JetLeg) :
      Summable (fun v : X × U => ‖∑ σ, L a σ v‖) :=
    (summable_sum (fun σ _ => hL a σ)).of_nonneg_of_le (fun _ => norm_nonneg _) (hS a)
  constructor
  · intro a
    refine ((hT a).prod.mul_left ‖c‖).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro x
    rw [hF, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((hT a).prod_factor x))
      (norm_nonneg _)
  · have hexp (a : Fin (n + 1) → JetLeg) :
        (∑' x : X, F a x.val * jetSymbolPhase α u x.val) =
          c * ∑ σ, ∑ b, ∑' x,
            M a σ b x * jetSymbolPhase α u (x.val ∘ Fin.natAdd (q + q)) := by
      let φ (x : X) := jetSymbolPhase α u x.val
      have hφ (x : X) : ‖φ x‖ = 1 := by simp [φ, jetSymbolPhase, Complex.norm_exp]
      let T (σ : Equiv.Perm (Fin q)) (v : X × U) := L a σ v * φ v.1
      have hT' (σ : Equiv.Perm (Fin q)) : Summable (T σ) := by
        apply Summable.of_norm
        simpa only [T, norm_mul, hφ, mul_one] using hL a σ
      have hq (σ : Equiv.Perm (Fin q)) (v : J × (Y × X)) :
          T σ (Q v) = M a σ v.1 (P v.2) *
            jetSymbolPhase α u ((P v.2).val ∘ Fin.natAdd (q + q)) := by
        change L a σ (Q v) * φ (Q v).1 = _
        rw [hQ]
        congr 1
        change jetSymbolPhase α u v.2.2.val =
          jetSymbolPhase α u ((Fin.append v.2.1 v.2.2.val) ∘ Fin.natAdd (q + q))
        congr 1
        funext i
        exact (Fin.append_right _ _ _).symm
      calc
        _ = c * ∑' x : X, ∑' y : U, ∑ σ, T σ (x, y) := by
          simp only [hF, mul_assoc, ← tsum_mul_right, Finset.sum_mul, T, φ, tsum_mul_left]
        _ = c * ∑' v : X × U, ∑ σ, T σ v := by
          rw [(summable_sum (fun σ _ => hT' σ)).tsum_prod]
        _ = c * ∑ σ, ∑' v : X × U, T σ v := by
          rw [Summable.tsum_finsetSum (fun σ _ => hT' σ)]
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro σ _
          have hsum := (hT' σ).comp_injective Q.injective
          rw [← Q.tsum_eq (T σ)]
          change (∑' p, (T σ ∘ Q) p) = _
          rw [hsum.tsum_prod, tsum_fintype]
          apply Finset.sum_congr rfl
          intro b _
          simp_rw [Function.comp_apply, hq]
          exact P.tsum_eq (fun x : {x : Fin (q + q + (n + 1)) → ℤ × ℤ // x pin = 0} =>
            M a σ b x * jetSymbolPhase α u (x.val ∘ Fin.natAdd (q + q)))
    change (∑ m, (∑' x : X, F (fun i => (α i, m i)) x.val * jetSymbolPhase α u x.val) *
      jetWordMultiplier α m u) = c * ∑ m, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [hexp, mul_assoc]

end TiltedIsing.Impl.RG
