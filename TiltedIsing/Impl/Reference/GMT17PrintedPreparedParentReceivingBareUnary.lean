-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFibreAddresses
import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
import Mathlib.Tactic

/-! # The signed unary contour coefficient at the receiving seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem unary_cumulant_eq_det {m n : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (m + m + n))
    (hn : Even n) (M : Matrix (Fin m) (Fin m) ℂ) :
    renormalizedVertexCumulant A M = A.wickSign * M.det := by
  have heven (i : Fin 1) : Even (A.words i).length := by
    rw [Fin.eq_zero i, jetKernelOneStep_single_word_length A]
    obtain ⟨k, hk⟩ := hn
    exact ⟨m + k, by omega⟩
  have hconn (σ : Equiv.Perm (Fin m)) :
      (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := by
    ext i j
    cases Subsingleton.elim i j
    simp
  rw [jetKernelOneStep_cumulant_eq_wick_graph_sum A heven, Matrix.det_apply']
  simp only [hconn, ite_true, gaussianMomentCoefficient]

private theorem unary_input_mul_wickSign {p : Fin 2 → Momentum} {m n : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (m + m + n)) (K : JetKernel p)
    (mask : (i : Fin 1) → (Fin (A.words i).length → JetLeg) → Prop)
    (v : Fin (m + m + n) → JetLeg × Position) :
    jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A mask (fun _ => K)) v *
        A.wickSign =
      if mask 0 (fun j => (v ((A.words 0).get j)).1) then
        pairNormalization m * K.value (m + m + n) (fun i => (v i).1) (fun i => (v i).2)
      else 0 := by
  have hword : ((Finset.univ.sort (· ≤ ·)).map A.words).flatten = A.words 0 := by simp
  have hperm : (A.words 0).Perm (List.finRange (m + m + n)) := hword ▸ A.partition
  let σ := gaussianOccurrencePermutation (A.words 0) hperm
  have hLen : (A.words 0).length = m + m + n := jetKernelOneStep_single_word_length A
  have hslot (i : Fin (A.words 0).length) : (A.words 0).get i = σ (Fin.cast hLen i) := by
    change _ = (A.words 0).get (Fin.cast hLen.symm (Fin.cast hLen i))
    simp
  have hpermEq (L : List (Fin (m + m + n))) (hL : L.Perm (List.finRange (m + m + n)))
      (h : L = A.words 0) : gaussianOccurrencePermutation L hL = σ := by
    subst L
    rfl
  have hwick : A.wickSign = (Equiv.Perm.sign σ : ℂ) * pairNormalization m := by
    rw [GaussianOccurrenceFamily.wickSign, hpermEq _ _ hword]
  have hcast {k N : ℕ} (hk : k = N) (b : Fin N → JetLeg) (x : Fin N → Position) :
      K.value k (b ∘ Fin.cast hk) (x ∘ Fin.cast hk) = K.value N b x := by
    subst k
    rfl
  let α (i : Fin (m + m + n)) := (v i).1
  let x (i : Fin (m + m + n)) := (v i).2
  have hvalue : K.value (A.words 0).length (fun j => (v ((A.words 0).get j)).1)
      (fun j => (v ((A.words 0).get j)).2) =
      (Equiv.Perm.sign σ : ℂ) * K.value (m + m + n) α x := by
    simp only [hslot]
    change K.value (A.words 0).length ((α ∘ σ) ∘ Fin.cast hLen)
      ((x ∘ σ) ∘ Fin.cast hLen) = _
    rw [hcast, K.antisymmetric]
  rw [hwick, jetKernelOneStepInputProduct, Fin.prod_univ_one]
  unfold jetKernelOneStepMaskedInput
  split_ifs
  · rw [hvalue]
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;>
      simp [h, α, x, mul_comm]
  · simp

private theorem unary_alternating_value {p : Fin 2 → Momentum} {m n : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (m + m + n)) (hn : Even n)
    (g : JetKernelOneStepPairingData p) (K : JetKernel p)
    (mask : (i : Fin 1) → (Fin (A.words i).length → JetLeg) → Prop)
    (α : Fin n → JetLeg) (x : Fin n → Position) :
    jetKernelOneStepAlternatingContraction A g.value (jetKernelOneStepMaskedInput A mask (fun _ => K)) α x =
      (printedPreparedFibreFactor (m + m + n) * pairNormalization m) *
        ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
          ∑' f : Fin (m + m) → JetLeg × Position,
            let v := jetKernelOneStepOccurrences f (α ∘ π) (x ∘ π)
            if mask 0 (fun j => (v ((A.words 0).get j)).1) then
              K.value (m + m + n) (fun j => (v j).1) (fun j => (v j).2) *
                (jetKernelOneStepCovariance g.value f).det
            else 0 := by
  have hnorm : jetKernelOneStepDatumNormalization A =
      (n.factorial : ℂ) / ((m + m + n).factorial : ℂ) := by
    rw [jetKernelOneStepDatumNormalization, Fin.prod_univ_one, jetKernelOneStep_single_word_length A]
  have hrow (b : Fin n → JetLeg) (y : Fin n → Position) (f : Fin (m + m) → JetLeg × Position) :
      let v := jetKernelOneStepOccurrences f b y
      jetKernelOneStepInputProduct A
        (jetKernelOneStepMaskedInput A mask (fun _ => K)) v *
          renormalizedVertexCumulant A (jetKernelOneStepCovariance g.value f) =
        pairNormalization m * (if mask 0 (fun j => (v ((A.words 0).get j)).1) then
          K.value (m + m + n) (fun j => (v j).1) (fun j => (v j).2) *
            (jetKernelOneStepCovariance g.value f).det else 0) := by
    intro v
    rw [unary_cumulant_eq_det A hn, ← mul_assoc, unary_input_mul_wickSign A K mask v]
    split_ifs <;> simp [mul_assoc]
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  simp_rw [hrow, tsum_mul_left, hnorm, printedPreparedFibreFactor]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  field_simp [hfac]

/-- The normalized coefficient of an actual unary top address at its
retained valence. All input occurrences stay in the mask. The complete
fast determinant keeps its Wick sign through the receiving rescaling. -/
theorem printedPreparedTopUnary_normalized_value (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (i : JetKernelOneStepCanonicalSelfIndex)
    (α : Fin i.datum.external → JetLeg) (x : Fin i.datum.external → Position) :
    let d := i.datum
    let m := d.pairs
    let n := d.external
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let K := printedPreparedBareTerm a e
    (((printedPreparedTopOutput D a).term (.inr (.inl (i, e)))).normalize
      (1 + (z : ℂ))).value n α x =
      ((1 + (z : ℂ))⁻¹ ^ (n / 2) * printedPreparedFibreFactor (m + m + n) *
        pairNormalization m) *
        ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
          ∑' f : Fin (m + m) → JetLeg × Position,
            let v := jetKernelOneStepOccurrences f (α ∘ π) (x ∘ π)
            if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
              K.value (m + m + n) (fun j => (v j).1) (fun j => (v j).2) *
                (jetKernelOneStepCovariance g f).det
            else 0 := by
  intro d m n g K
  let G : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  have hN : Even (m + m + n) :=
    (jetKernelOneStep_single_word_length d.family) ▸ (d.length 0).symm ▸ d.even 0
  have hn : Even n := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨k - m, by omega⟩
  change (1 + (z : ℂ))⁻¹ ^ (n / 2) *
    (JetKernel.oneStepColorContraction G 1 d (fun _ => K)).value n α x = _
  let c : ℂ := (1 + (z : ℂ))⁻¹ ^ (n / 2)
  refine (congrArg (c * ·)
    ((JetKernel.oneStepColorContraction_value G 1 d (fun _ => K) α x).trans
      (unary_alternating_value (m := m) (n := n) d.family hn G K d.mask α x))).trans ?_
  simp only [mul_assoc, c, show G.value = g from rfl]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
