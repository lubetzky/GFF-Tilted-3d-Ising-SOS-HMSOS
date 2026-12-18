-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourCount

/-! # Carrying an incoming discrepancy through a measured vacuum colour -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem vacuumColour_prod_sub {n : ℕ} (U V : Fin n → ℂ) :
    (∏ i, U i) - ∏ i, V i =
      ∑ i, ∏ j, if j < i then U j else if j = i then U j - V j else V j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hFirst : (∏ j : Fin (n + 1),
        if j < 0 then U j else if j = 0 then U j - V j else V j) =
        (U 0 - V 0) * ∏ j : Fin n, V j.succ := by
      rw [Fin.prod_univ_succ]
      simp
    have hNext (i : Fin n) : (∏ j : Fin (n + 1),
        if j < i.succ then U j else if j = i.succ then U j - V j else V j) =
        U 0 * ∏ j : Fin n,
          if j < i then U j.succ else if j = i then U j.succ - V j.succ else V j.succ := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hFirst]
    simp_rw [hNext]
    have hTail := ih (U ∘ Fin.succ) (V ∘ Fin.succ)
    simp only [Function.comp_apply] at hTail
    rw [← Finset.mul_sum, ← hTail]
    rw [Fin.prod_univ_succ U, Fin.prod_univ_succ V]
    ring

set_option backward.isDefEq.respectTransparency false in
private theorem vacuumColour_pointwiseCarry
    {d r : ℕ} (Γ : AddSubgroup (ℤ × ℤ))
    (k : Fin (r + 1) → Fin d)
    (b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool)
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (ρ c : ℝ)
    (U V : (i : Fin (r + 1)) → (Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) → ℂ)
    (y : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) :
    let f (i j : Fin (r + 1)) (z : Fin (2 * ((k j).val + 1)) → JetLeg × Q[Γ]) :=
      if j < i then U j z else if j = i then U j z - V j z else V j z
    let row K := hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c K y
    row U - row V = ∑ i, row (f i) := by
  classical
  intro f row
  dsimp only [row, hmsosSampledShell_vacuumColourEngineering]
  split
  next =>
    rw [← mul_sub, ← sub_mul, vacuumColour_prod_sub, Finset.sum_mul, Finset.mul_sum]
  next =>
    simp only [sub_self, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Replace one incoming child at a time at a fixed complete degree and
colour. The marked set remains nonempty in every summand, so ordinary
children use only relative position sums (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumColourEngineering_carry_le
    {d r : ℕ} (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (k : Fin (r + 1) → Fin d)
    (b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool)
    (mark : Fin (r + 1) → Bool) (hMark : ∃ i, mark i)
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hut : ∀ l m, u l m = u (l.1, l.2 - m.2) (m.1, 0))
    {κ s Λ ρ c : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hρ : 0 < ρ) (hc : 0 ≤ c) (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hGram : ∀ l m, u l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hp : ∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ)
    (hm : ∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ)
    (U V : (i : Fin (r + 1)) → (Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) → ℂ)
    (hU : ∀ i, ¬ mark i → ∀ y t, U i (fun j => ((y j).1, (y j).2 + t)) = U i y)
    (hV : ∀ i, ¬ mark i → ∀ y t, V i (fun j => ((y j).1, (y j).2 + t)) = V i y) :
    let row K := ∑ y, hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c K y
    let f (i j : Fin (r + 1)) (y : Fin (2 * ((k j).val + 1)) → JetLeg × Q[Γ]) :=
      if j < i then U j y else if j = i then U j y - V j y else V j y
    ‖row U - row V‖ ≤ ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r *
      ∑ i, ∏ j, hmsosSampledShell_vacuumChildMass Γ κ s (mark j) 0 (f i j) := by
  classical
  intro row f
  let term K y := hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c K y
  have hPoint (y) : term U y - term V y = ∑ i, term (f i) y :=
    vacuumColour_pointwiseCarry Γ k b u ρ c U V y
  have hTel : row U - row V = ∑ i, row (f i) := by
    change (∑ y, term U y) - (∑ y, term V y) = ∑ i, ∑ y, term (f i) y
    rw [← Finset.sum_sub_distrib]
    simp_rw [hPoint]
    exact Finset.sum_comm
  have hTrans (i j : Fin (r + 1)) (hj : ¬ mark j) y t :
      f i j (fun l => ((y l).1, (y l).2 + t)) = f i j y := by
    dsimp only [f]
    rw [hU j hj y t, hV j hj y t]
  rw [hTel]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    hmsosSampledShell_vacuumColourEngineering_sum_le Γ k b mark hMark u hut hκ hs hΛ
      hρ hc hReserve A B hGram hA hB hp hm (f i) (hTrans i)

end TiltedIsing.Impl.Transfer

end
