-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteMaskSum
import Mathlib.Tactic

/-! # The ordered retained packets of the top plaquette fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem sum_perm_two (f : Equiv.Perm (Fin 2) → ℂ) :
    (∑ π, f π) = f 1 + f (Equiv.swap 0 1) := by
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hn, Fintype.card_perm, Fintype.card_fin, Nat.factorial_two]
  rw [huniv, Finset.sum_pair hn]

/-- Swapping the two retained slots reverses the bare kernel sign while
leaving the fast mask and pairing unchanged. -/
theorem signed_onePair_retained_sum (B : JetKernel chartCellFermi)
    (g : (JetLeg × Position) → (JetLeg × Position) → ℂ)
    {R : ℝ} (φ : JetLowFamily R 2) :
    let G (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :=
      if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then
        B.value 4 (fun i => (v i).1) (fun i => (v i).2) * g (v 0) (v 1) *
          (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
      else 0
    (∑ π, (Equiv.Perm.sign π : ℂ) * ∑' v, G π v) = 2 * ∑' v, G 1 v := by
  intro G
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let e := Equiv.arrowCongr σ (Equiv.refl (JetLeg × Position))
  have hσ : (Equiv.Perm.sign σ : ℂ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have hτ : (Equiv.Perm.sign τ : ℂ) = -1 := by
    simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have hrev (v : Fin 4 → JetLeg × Position) : G τ (e v) = -G 1 v := by
    have hu (i : Fin 4) : e v i = v (σ i) := by simp [e, σ, Equiv.arrowCongr_apply]
    have h₀ : σ 0 = 0 := by decide
    have h₁ : σ 1 = 1 := by decide
    have h₂ : σ 2 = 3 := by decide
    have h₃ : σ 3 = 2 := by decide
    have hτ₀ : τ 0 = 1 := by decide
    have hτ₁ : τ 1 = 0 := by decide
    have hB := B.antisymmetric 4 (fun i => (v i).1) (fun i => (v i).2) σ
    change B.value 4 (fun i => (v (σ i)).1) (fun i => (v (σ i)).2) =
      (Equiv.Perm.sign σ : ℂ) * B.value 4 (fun i => (v i).1) (fun i => (v i).2) at hB
    simp only [G, hu, hB, hσ, h₀, h₁, h₂, h₃, hτ₀, hτ₁, Equiv.Perm.one_apply]
    split_ifs <;> ring
  have htsum : (∑' v, G τ v) = -(∑' v, G 1 v) := by
    rw [← e.tsum_eq (G τ)]
    simp only [hrev, tsum_neg]
  rw [sum_perm_two]
  change (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℂ) * (∑' v, G 1 v) +
    (Equiv.Perm.sign τ : ℂ) * (∑' v, G τ v) = _
  rw [hτ, htsum]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  ring

/-- The transposed packet assignment contributes the same signed row
as the identity assignment. Reversing the retained slots preserves the
ordered fast pair and cancels the external permutation sign. -/
theorem printedPreparedPlaquette_sum_onePair_orderedPacket
    (D : InfraredShellData) (a z : ℝ)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let B := printedPreparedBareTerm a .plaquette
    (∑ i : PrintedPreparedPlaquetteOnePair,
      (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
        (1 + (z : ℂ))).lowForm 0 φ) =
      ((1 + (z : ℂ))⁻¹ / 2) * ∑' v : Fin 4 → JetLeg × Position,
        if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then
          B.value 4 (fun i => (v i).1) (fun i => (v i).2) * g (v 0) (v 1) *
            (φ.jetValue 0 (v 2).1 (v 2).2 * φ.jetValue 1 (v 3).1 (v 3).2)
        else 0 := by
  intro g B
  have h := printedPreparedPlaquette_sum_onePair_lowForm D a z φ hφ
  rw [h]
  rw [signed_onePair_retained_sum B g φ]
  simp only [Equiv.Perm.one_apply]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
