-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGridChannels
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDegreeReserve
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFVacuum
import Mathlib.Tactic

/-! # The normalized, anchored torus vacuum datum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The pinned sum is the signed contraction divided by the number
of translations. Its normalization absorbs the tree count at every
logarithmic order. -/
theorem witnessLastMode_anchoredVacuumDatum_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r q n : ℕ} (hn : n = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ s Λ ρ cGram : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hρ : 0 < ρ) (hGram : 0 ≤ cGram) (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (U : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hU : ∀ i α x t, U i α (fun j => x j + t) = U i α x)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (M : Fin (r + 1) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hmass : ∀ i, (∑' y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖U i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ M i) :
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    let P (z : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      jetKernelOneStepInputProduct a U z *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j)))
    ‖factor * ∑ z : {z : Fin (q + q + n) → JetLeg × Q[Γ] // (z ((a.words root).get (pivot root))).2 = 0}, P z.val‖ ≤
      s ^ 2 * (∏ i, M i) * witnessLastModeVacuumBranching Λ r := by
  subst n
  intro factor P
  let pin := (a.words root).get (pivot root)
  let Z := {z : Fin (q + q + 0) → JetLeg × Q[Γ] // (z pin).2 = 0}
  have htrans (z : Fin (q + q + 0) → JetLeg × Q[Γ]) (t : Q[Γ]) :
      P (fun j => ((z j).1, (z j).2 + t)) = P z := by
    have hcov : jetKernelOneStepCovariance g
        (fun j => ((z (Fin.castAdd 0 j)).1, (z (Fin.castAdd 0 j)).2 + t)) =
        jetKernelOneStepCovariance g (fun j => z (Fin.castAdd 0 j)) :=
      Matrix.ext fun i j => ht t _ _
    simp only [P, jetKernelOneStepInputProduct, hU, hcov]
  have hsum : (∑ z, P z) = (Fintype.card Q[Γ] : ℂ) * ∑ z : Z, P z.val := by
    let e : (Fin (q + q + 0) → JetLeg × Q[Γ]) ≃ Q[Γ] × Z :=
      { toFun := fun z => ((z pin).2, ⟨fun i => ((z i).1, (z i).2 - (z pin).2), by simp⟩)
        invFun := fun u i => ((u.2.val i).1, (u.2.val i).2 + u.1)
        left_inv := by intro z; funext i; simp
        right_inv := by
          rintro ⟨t, z⟩
          apply Prod.ext
          · change (z.val pin).2 + t = t
            rw [z.property, zero_add]
          · apply Subtype.ext
            funext i
            change ((z.val i).1, (z.val i).2 + t - ((z.val pin).2 + t)) = z.val i
            simp [z.property] }
    rw [← e.symm.sum_comp P]
    have he (u : Q[Γ] × Z) : P (e.symm u) = P u.2.val :=
      htrans u.2.val u.1
    simp only [he, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcoeff : jetKernelOneStepContraction a g U Fin.elim0 Fin.elim0 = ∑ z, P z := by
    unfold jetKernelOneStepContraction
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro z _
    have hz : jetKernelOneStepOccurrences z (Fin.elim0 : Fin 0 → JetLeg)
        (Fin.elim0 : Fin 0 → Q[Γ]) = z := by
      funext i
      exact Fin.append_left _ _ i
    have hcast (j : Fin (q + q)) : Fin.castAdd 0 j = j := by
      apply Fin.ext
      rfl
    simp only [P, hz, hcast]
  have h := finiteVolumeJetBBF_vacuum_datum_le Γ a heven g ht A B hg hA hB κ s Λ hκ hs
    hΛ hgl U (fun i α x t => congrArg norm (hU i α x t)) root pivot M hmass
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v}))
  have hvol : (0 : ℝ) < Fintype.card Q[Γ] := by
    exact_mod_cast Fintype.card_pos
  have hP : ‖∑ z : Z, P z.val‖ ≤ s ^ 2 * (count * ((∏ i, M i) * Λ ^ r)) := by
    rw [hcoeff, hsum, norm_mul, Complex.norm_natCast, mul_left_comm] at h
    have h' := (mul_le_mul_iff_of_pos_left hvol).mp h
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hs)).mp h'
  have hf : ‖factor‖ * (count * Λ ^ r) ≤ witnessLastModeVacuumBranching Λ r := by
    refine (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by dsimp [count]; positivity)
        (one_le_pow₀ (n := 2 * q) (by norm_num : (1 : ℝ) ≤ 5 / 4))) (norm_nonneg _)).trans ?_
    exact witnessLastMode_vacuumDefect_degreeReserve_allOrders a ρ cGram Λ hρ hGram hΛ hreserve
  change ‖factor * (∑ z : Z, P z.val)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖factor‖ * (s ^ 2 * (count * ((∏ i, M i) * Λ ^ r))) :=
      mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = (s ^ 2 * ∏ i, M i) * (‖factor‖ * (count * Λ ^ r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf
      (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => hM i))

end TiltedIsing.Impl.Transfer
