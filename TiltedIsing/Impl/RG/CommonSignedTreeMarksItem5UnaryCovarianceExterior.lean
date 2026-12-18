-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnFibre

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction

/-! # Complete exterior cofactor columns and their geometric multiplicities -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A normalized exterior unary column retaining both selected cofactor indices. -/
abbrev Item5UnaryCofactorExteriorIndex (m : ℕ) (A : Item5RemainderSlot → Item5AddressFamily) :=
  Σ v : Item5PositiveUnaryExteriorIndex m A, Fin v.1.1.datum.pairs × Fin v.1.1.datum.pairs

/-- The canonical geometric label and its new-side precursor, with the
residual labels still at their actual ordered unary channel. -/
abbrev Item5UnaryCofactorRelativeIndex (m : ℕ) (A : Item5RemainderSlot → Item5AddressFamily) :=
  Σ v : Σ k : Item5PositiveUnaryLabel m, (A (k.predecessor.atAnchor 0)).Ix,
    Σ h : ChannelIx v.1.color.datum.family,
      Fin (v.1.color.datum.pairs - h.1.val.toList.length) ×
        Fin (v.1.color.datum.pairs - h.1.val.toList.length)

namespace Item5UnaryCofactorRelativeIndex

variable {m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}

/-- A unary channel has no tree lines, so all its pairs are residual. -/
theorem residual_eq (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) :
    k.color.datum.pairs - h.1.val.toList.length = k.color.datum.pairs := by
  rw [(renormalizedVertexBBF_residual_degree h.1.property h.2.val).1, Nat.sub_zero]

/-- The single-child forest has no lines. Both residual-entry choices
therefore become indices on the complete normalized covariance table. -/
noncomputable def exterior (v : Item5UnaryCofactorRelativeIndex m A) :
    Item5UnaryCofactorExteriorIndex m A :=
  let e := finCongr (residual_eq v.1.1 v.2.1)
  ⟨v.1.1.column v.1.2, (e v.2.2.1, e v.2.2.2)⟩

/-- The normalized exterior column determines the canonical cofactor
label, including the whole ordered pair of marked residual indices. -/
theorem exterior_injective :
    Function.Injective (exterior : Item5UnaryCofactorRelativeIndex m A →
      Item5UnaryCofactorExteriorIndex m A) := by
  rintro ⟨v, h, c⟩ ⟨v', h', c'⟩ he
  have hv : v = v' := Item5PositiveUnaryLabel.column_injective (congrArg Sigma.fst he)
  subst v'
  have hh : h = h' := (unaryChannel_subsingleton v.1.color.datum.family).allEq _ _
  subst h'
  let e := finCongr (residual_eq v.1 h)
  have hc : (e c.1, e c.2) = (e c'.1, e c'.2) := eq_of_heq (Sigma.mk.inj he).2
  have hc' : c = c' := (Equiv.prodCongr e e).injective hc
  subst c'
  rfl

end Item5UnaryCofactorRelativeIndex

/-- The exterior permutation average has unit total weight over each
normalized cofactor column, preserving its anchor-uniform envelope. -/
theorem item5_unaryCofactorExterior_env {m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}
    {row : Pt → Item5UnaryCofactorColumn m A → ENNReal} {cap : ENNReal}
    (h : Env row cap) :
    Env (fun u (v : Item5UnaryCofactorExteriorIndex m A) =>
      (v.1.1.1.datum.external.factorial : ENNReal)⁻¹ * row u ⟨v.1.1, v.2⟩) cap := by
  classical
  obtain ⟨B, hB, hsum⟩ := h
  let E : Item5UnaryCofactorExteriorIndex m A ≃
      Σ v : Item5UnaryCofactorColumn m A, Equiv.Perm (Fin v.1.1.datum.external) :=
    ⟨fun v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩, fun v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩,
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  let C (v : Σ o : Item5UnaryCofactorColumn m A, Equiv.Perm (Fin o.1.1.datum.external)) :=
    (v.1.1.1.datum.external.factorial : ENNReal)⁻¹ * B v.1
  refine ⟨C ∘ E, fun u v => mul_le_mul_right (hB u ⟨v.1.1, v.2⟩) _, ?_⟩
  refine (E.tsum_eq C).le.trans ?_
  rw [ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum fun v => ?_).trans hsum
  let n := v.1.1.datum.external
  change (∑' _ : Equiv.Perm (Fin n), (n.factorial : ENNReal)⁻¹ * B v) ≤ B v
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul]

end TiltedIsing.Impl.RG.Packet3
