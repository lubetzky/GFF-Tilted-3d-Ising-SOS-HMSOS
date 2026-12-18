-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteRow
public import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteRow
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickHistory
import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF

/-! # Finite source contraction in canonical BBF addresses -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_channel_none_eq_bbf {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (ix : ChannelIx a) (C : Matrix (Fin q) (Fin q) ℂ) (child : Fin (s + 1) → ℂ) :
    decoratedChannel a ix.1.val ix.2.val (fun _ _ => C) (fun _ _ => child) .none =
      (∏ i, child i) * renormalizedVertexBBFChannel a C ix.1.val ix.2.val := by
  have hmat {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
      Matrix.of (fun i j => M i j) = M := rfl
  unfold decoratedChannel bbfProduct bbfSlots renormalizedVertexBBFChannel
  simp only [Sum.elim_inl, Sum.elim_inr, hmat]
  rw [← jetKernelOneStep_history_covariance_prod, integral_const_mul]
  ac_rfl

private theorem item5_bbf_eq_sum_channels {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      ∑ ix : ChannelIx a, renormalizedVertexBBFChannel a C ix.1.val ix.2.val := by
  classical
  rw [renormalizedVertexCumulant_eq_bbf a heven C, Fintype.sum_sigma]
  refine (Finset.sum_coe_sort _ _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro S _
  exact (Finset.sum_coe_sort _ _).symm

/-- Even complete input words give the signed sum over the exact
compatible tree histories. The child product can include all the masks
and the coefficients of the allocated subwords. -/
theorem item5_sum_channel_none {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (child : Fin (s + 1) → ℂ) :
    (∑ ix : ChannelIx a,
      decoratedChannel a ix.1.val ix.2.val (fun _ _ => C) (fun _ _ => child) .none) =
      (∏ i, child i) * renormalizedVertexCumulant a C := by
  simp only [item5_channel_none_eq_bbf, ← Finset.mul_sum, item5_bbf_eq_sum_channels a heven C]

/-- Genuine finite contraction on a complete selected word. Its
placement window is the same as that of the infinite operator. The
outer source allocation, complete word normalization and the sibling
factorial agree with the canonical field or vacuum row. -/
noncomputable def item5FiniteSourceContraction {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  (e.length.factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin (s + 1),
    (∏ i, (((subword e f i).length.factorial : ℕ) : ℂ)) *
      jetKernelOneStepAlternating (fun β y =>
        ((s + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a *
          jetKernelOneStepFiniteContraction a g Z (fun i => K (subword e f i) i) β y) α x

/-- At fixed arity and complete datum the finite production contraction
reassembles the canonical addressed rows. No infinite sum is exchanged. -/
theorem item5_finiteSourceContraction_eq_sum_rows {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    item5FiniteSourceContraction a Z e g K α x =
      ∑ ix : ChannelIx a, item5FiniteSourceRow a Z e (fun f z β y =>
        let pos := jetKernelOneStepOccurrences z β y
        decoratedChannel a ix.1.val ix.2.val (fun _ _ => jetKernelOneStepCovariance g z)
          (fun _ _ i => K (subword e f i) i (fun k => (pos ((a.words i).get k)).1)
            (fun k => (pos ((a.words i).get k)).2)) .none) α x := by
  classical
  unfold item5FiniteSourceContraction item5FiniteSourceRow
  simp only [jetKernelOneStepFiniteContraction_apply, jetKernelOneStepInputProduct]
  simp_rw [← item5_sum_channel_none a heven]
  simp only [jetKernelOneStepAlternating, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Z) (t := (Finset.univ : Finset (ChannelIx a)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := (Finset.univ : Finset (ChannelIx a)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin e.length → Fin (s + 1))))
    (t := (Finset.univ : Finset (ChannelIx a)))]

end TiltedIsing.Impl.RG.Packet3
