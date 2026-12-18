-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredJoinedTuplePrice
public import TiltedIsing.Impl.RG.DensityWardAnchoredOrderFromFibres
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Terminal tuples group by their ordinary labels and the fibre of the
last, jointly marked word. Only that last word varies inside a fibre. -/
@[expose] def wardJoinedTerminalFibresEquiv {r : ℕ} (I : Fin (r+1) → Type)
    {J : Type} {K : J → Type} (e : (Σ a, K a) ≃ I (Fin.last r)) :
    (Σ p : (∀ i : Fin r, I i.castSucc) × J, K p.2) ≃ (∀ i, I i) := by
  let split : (Σ p : (∀ i : Fin r, I i.castSucc) × J, K p.2) ≃
      I (Fin.last r) × (∀ i : Fin r, I i.castSucc) :=
    { toFun := fun a => ⟨e ⟨a.1.2,a.2⟩, a.1.1⟩
      invFun := fun (a,p) =>
        let z := e.symm a
        Sigma.mk (β := fun p : (∀ i : Fin r, I i.castSucc) × J => K p.2) (p,z.1) z.2
      left_inv := fun ⟨⟨p,j⟩,k⟩ =>
        congrArg (fun z : Σ a, K a =>
          Sigma.mk (β := fun p : (∀ i : Fin r, I i.castSucc) × J => K p.2) (p,z.1) z.2)
          (e.symm_apply_apply ⟨j,k⟩)
      right_inv := fun ⟨a,p⟩ => by simp }
  exact split.trans (Fin.snocEquiv I)

/-- Multiplying the ordinary word prices by the last-slot fibre price
bounds the sum over all terminal tuple fibres of this order. -/
theorem wardJoinedTerminalFibrePrices_tsum_le
    {r : ℕ} {I : Fin r → Type} {J : Type}
    (E : ∀ k, I k → ℝ≥0∞) (B : J → ℝ≥0∞) (cost e M : ℝ≥0∞)
    (hE : ∀ k, (∑' a, E k a) ≤ e) (hB : (∑' a, B a) ≤ M) :
    (∑' p : (∀ i, I i) × J, cost * (∏ i, E i (p.1 i)) * B p.2) ≤ cost * (e^r * M) := by
  rw [ENNReal.tsum_prod']
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, tsum_terminalInputProduct]
  exact mul_le_mul' le_rfl (mul_le_mul' (by simpa only [Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using Finset.prod_le_prod (s := Finset.univ) (fun i _ => hE i)) hB)

/-- The joint source coordinates keep their order at the last vertex. -/
@[expose] def wardJoinedTerminalSlots (r : ℕ) : Fin 2 ≃ Σ k : Fin (r+1),
    Fin (Fin.lastCases 2 (fun _ => 0) k) where
  toFun k := ⟨Fin.last r, Fin.cast (by simp) k⟩
  invFun := fun ⟨k,l⟩ => Fin.lastCases (motive := fun p => Fin (Fin.lastCases 2 (fun _ => 0) p) → Fin 2)
    (Fin.cast (by simp)) (fun i l => Fin.elim0 (Fin.cast (by simp) l)) k l
  left_inv k := by simp
  right_inv := fun ⟨j,k⟩ => by
    induction j using Fin.lastCases with
    | last => simp
    | cast i => exact Fin.elim0 (Fin.cast (by simp) k)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
