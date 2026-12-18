-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexAnchors
public import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
import Mathlib.Tactic

/-! # The actual signed Wick slope in complete-word coordinates -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- Choose the retained anchor as the pivot of its own complete word. -/
@[expose] noncomputable def GaussianOccurrenceFamily.vertexPivotsAt
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (pin : Fin N) (i : Fin r) :
    Fin (A.words i).length :=
  Function.update pivot (A.owner pin) (A.wordSlot pin) i

/-- The ordinary pinned two-leg output coordinates are exactly the
coordinates of the full occurrence tuple with external slot zero pinned. -/
@[expose] def referenceWickExternalPositionEquiv {q : ℕ} (X : Type*) [Zero X] :
    ((Fin (q + q) → X) × X) ≃
      {x : Fin (q + q + 2) → X // x (Fin.natAdd (q + q) 0) = 0} where
  toFun x := ⟨Fin.append x.1 ![0, x.2], by simp⟩
  invFun x := (fun j => x.val (Fin.castAdd 2 j), x.val (Fin.natAdd (q + q) 1))
  left_inv x := by simp
  right_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp
    · change Fin.append (fun i => x.val (Fin.castAdd 2 i))
        ![0, x.val (Fin.natAdd (q + q) 1)] (Fin.natAdd (q + q) k) = _
      rw [Fin.append_right]
      fin_cases k
      · exact x.property.symm
      · rfl

/-- The integrand of the actual normalized two-leg coefficient on a
fixed complete label word, with a test on retained slot one. -/
@[expose] noncomputable def coefficientRgReferenceWickMomentAt
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (g : JetKernelOneStepPairingData p)
    (a : Fin (q + q + 2) → JetLeg) (test : (ℤ × ℤ) → ℂ)
    (x : Fin (q + q + 2) → ℤ × ℤ) : ℂ :=
  jetKernelOneStepDatumNormalization A *
    (jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A mask K) (fun j => (a j, x j)) *
      renormalizedVertexCumulant A (jetKernelOneStepCovariance g.value
        (fun j => (a (Fin.castAdd 2 j), x (Fin.castAdd 2 j))))) *
    test (x (Fin.natAdd (q + q) 1))

/-- The test has the actual retained displacement after splitting the
tuple, including the position inside its own word. The normalized
contraction retains its masks, Fermi characters and Wick signs.
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceWickMomentAt_vertexPositions
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    (heven : ∀ i, Even (A.words i).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (g : JetKernelOneStepPairingData p)
    (a : Fin (q + q + 2) → JetLeg) (test : (ℤ × ℤ) → ℂ)
    (y : A.PinnedVertexPositions pivot root (ℤ × ℤ)) :
    let ext := Fin.natAdd (q + q) (1 : Fin 2)
    let x := ((A.vertexPositionEquiv pivot root (ℤ × ℤ)).symm y).val
    let C := jetKernelOneStepCovariance g.value (fun j => (a (Fin.castAdd 2 j), x (Fin.castAdd 2 j)))
    let b (i : Fin r) := a ∘ (A.words i).get
    coefficientRgReferenceWickMomentAt A mask K g a test x =
      jetKernelOneStepDatumNormalization A *
        ((∏ i, jetKernelOneStepMaskedInput A mask K i (b i) (y.2 i).val *
          renormalizedLatticeCharacter (jetWordMomentum p (b i)) (y.1.val i)) *
          (A.wickSign * ∑ σ : Equiv.Perm (Fin q),
            if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
            then gaussianMomentCoefficient C σ else 0)) *
        test ((y.2 (A.owner ext)).val (A.wordSlot ext) + y.1.val (A.owner ext)) := by
  intro ext x C b
  let _ : Nonempty (Fin r) := ⟨root⟩
  have hprod : jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A mask K)
        (fun j => (a j, x j)) =
      ∏ i, jetKernelOneStepMaskedInput A mask K i (b i) (y.2 i).val *
        renormalizedLatticeCharacter (jetWordMomentum p (b i)) (y.1.val i) := by
    apply Finset.prod_congr rfl
    intro i _
    change jetKernelOneStepMaskedInput A mask K i (b i)
      (fun j => x ((A.words i).get j)) = _
    have hx : (fun j => x ((A.words i).get j)) = fun j => (y.2 i).val j + y.1.val i :=
      funext (A.vertexPositionEquiv_symm_child pivot root y i)
    rw [hx, jetKernelOneStepMaskedInput_translate]
  change jetKernelOneStepDatumNormalization A *
    (jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A mask K) (fun j => (a j, x j)) *
      renormalizedVertexCumulant A C) * test (x ext) = _
  rw [hprod, jetKernelOneStep_cumulant_eq_wick_graph_sum A heven]
  rfl

/-- Reindex an absolutely summable normalized two-leg integrand by
first summing the centers at fixed internal displacements. The root's
pivot is exactly the original pinned retained slot. -/
theorem GaussianOccurrenceFamily.tsum_eq_vertexPositions_at_external_of_summable
    {r q : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (pivot : (i : Fin r) → Fin (A.words i).length)
    {F : (Fin (q + q + 2) → ℤ × ℤ) → ℂ}
    (hF : Summable (fun z : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ) => F (Fin.append z.1 ![0, z.2]))) :
    let pin := Fin.natAdd (q + q) (0 : Fin 2)
    let root := A.owner pin
    let atPin := A.vertexPivotsAt pivot pin
    let E := A.vertexPositionEquiv atPin root (ℤ × ℤ)
    (∑' z : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ), F (Fin.append z.1 ![0, z.2])) =
      ∑' inner : (i : Fin r) → {z : Fin (A.words i).length → ℤ × ℤ // z (atPin i) = 0},
        ∑' center : {z : Fin r → ℤ × ℤ // z root = 0}, F (E.symm (center, inner)).val := by
  intro pin root atPin E
  have hpin : (A.words root).get (atPin root) = pin := by
    change (A.words (A.owner pin)).get (Function.update pivot (A.owner pin) (A.wordSlot pin)
      (A.owner pin)) = pin
    rw [Function.update_self, A.get_wordSlot]
  let X := {z : Fin (q + q + 2) → ℤ × ℤ // z ((A.words root).get (atPin root)) = 0}
  let P : ((Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ)) ≃ X :=
    (referenceWickExternalPositionEquiv (q := q) (ℤ × ℤ)).trans
      (Equiv.subtypeEquivRight (fun z => show z pin = 0 ↔
        z ((A.words root).get (atPin root)) = 0 by rw [hpin]))
  let T : X → ℂ := fun z => F z.val
  have hT : Summable T := P.summable_iff.mp (show Summable (T ∘ P) from hF)
  let Q := (Equiv.prodComm _ _).trans E.symm
  have hQ : Summable (T ∘ Q) := hT.comp_injective Q.injective
  exact (P.tsum_eq T).trans ((Q.tsum_eq T).symm.trans hQ.tsum_prod)

end TiltedIsing.Impl.RG
