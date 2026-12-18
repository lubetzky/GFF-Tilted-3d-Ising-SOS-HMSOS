-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearUnits

import Mathlib.Tactic

/-! # Uniform singleton bilinear trim mass on the common cutoff -/

@[expose] public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5BilinearForwardIx

/-- A sample column can read only a zero-jet input. The derivative
carry reads its original jets and needs no extra restriction here. -/
def accepts (c : Item5BilinearForwardIx) (l : Fin 2 → JetLeg) : Prop :=
  match c.2 with
  | .inl _ => True
  | .inr _ => ∀ i, (l i).2 = JetMultiIndex.zero

/-- Forward column mass multiplied by its complete input units. -/
noncomputable def mass (c : Item5BilinearForwardIx) (D : KernelChart) (j : ℕ)
    (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (κ b t : ℝ) : ENNReal :=
  if c.accepts l then (c.output e l x).weight κ b t t 0 *
    ‖((c.output e l x).relativeTrimProbe D j (c.probe x)).weight‖ₑ else 0

/-- The four sample directions have the same shell-gap bound. The
derivative carry contributes at most one in complete input units. -/
theorem tsum_mass_le (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧ ∀ j, D.sampler.Valid D.shell (j + 1) →
      ∀ (b s : ℝ), 0 < b → 0 < s → infraredScale D.shell (j + 1) ≤ s / 2 →
      ∀ (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt),
        let t := infraredScale D.shell (j + 1)
        (∑' c, mass c D j e l x κ b t) ≤
          ENNReal.ofReal (1 + 4 * C * (t / s)) *
            (Item5RelativeSourceSlot.bilinear e l x).weight κ b s t 0 := by
  obtain ⟨cap, hcap, hsample⟩ := Item5SourceTrimAddress.bilinearProbe_columnMass_halfScale_le D
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hsample⟩ := hsample κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro j hv b s hb hs hgap e l x t
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  let I := (Item5RelativeSourceSlot.bilinear e l x).weight κ b s t 0
  let M (π : Equiv.Perm (Fin 2)) (c : Unit ⊕ (Fin 2 × Fin 2 × Pt)) :=
    mass (π, c) D j e l x κ b t
  have hder : (∑ π : Equiv.Perm (Fin 2), M π (.inl ())) ≤ I := by
    have hp (π : Equiv.Perm (Fin 2)) : M π (.inl ()) ≤ ENNReal.ofReal (1 / 2) * I := by
      have hb' : accepts (π, .inl ()) l := trivial
      simpa only [M, mass, hb', ite_true, I] using derivative_weight_le D j e l x π
        hκ.le hb ht (hgap.trans (by linarith))
    refine (Finset.sum_le_sum fun π _ => hp π).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_two, two_nsmul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsam (i a : Fin 2) :
      (∑ π : Equiv.Perm (Fin 2), ∑' y : Pt, M π (.inr (i, a, y))) ≤
        ENNReal.ofReal (C * (t / s)) * I := by
    by_cases hz : ∀ i, (l i).2 = JetMultiIndex.zero
    · have horder : jetWordOrder l = 0 := by simp [jetWordOrder, hz, JetMultiIndex.order, JetMultiIndex.zero]
      have hweight (π : Equiv.Perm (Fin 2)) (y : Pt) :
          let o := Item5SourceTrimAddress.bilinearSampleOutput 0 (Prod.fst ∘ l) x i a y
          let p := Item5SourceTrimAddress.bilinearProbe D (j + 1) (e.val 0)
            (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
          M π (.inr (i, a, y)) =
            ENNReal.ofReal (b ^ 2 / 2) *
              (ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
                Real.exp (κ * wickSpatialLength (wickSpatialSites t
                  (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => 0))))) * ‖p.weight‖ₑ) := by
        intro o p
        have ha : accepts (π, .inr (i, a, y)) l := hz
        rw [show M π (.inr (i, a, y)) = mass (π, .inr (i, a, y)) D j e l x κ b t from rfl,
          mass, ite_eq_left ha]
        change (Item5RelativeSourceSlot.bilinear e (o.1 ∘ π.symm) (o.2 ∘ π.symm)).weight κ b t t 0 *
          ‖((Item5RelativeSourceSlot.bilinear e (o.1 ∘ π.symm) (o.2 ∘ π.symm)).relativeTrimProbe
            D j (.inr (π, .inr (x, i, a, y)))).weight‖ₑ = _
        rw [Item5RelativeSourceSlot.relativeTrimProbe_bilinear,
          Item5RelativeSourceSlot.weight_bilinear_zero e _ _ κ b t t hb ht, mul_assoc]
      simp_rw [hweight, ENNReal.tsum_mul_left, ← Finset.mul_sum]
      have h := hsample (j + 1) hv s hs hgap (e.val 0) (Prod.fst ∘ l) x i a
      simp only [e.property, add_zero] at h
      refine (mul_le_mul_right h _).trans_eq ?_
      dsimp only [I]
      rw [Item5RelativeSourceSlot.weight_bilinear_zero e l x κ b s t hb ht, horder, pow_zero,
        one_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ C * (t / s))]
      ac_rfl
    · have hm (π : Equiv.Perm (Fin 2)) (y : Pt) : M π (.inr (i, a, y)) = 0 := by
        have hna : ¬ accepts (π, .inr (i, a, y)) l := by
          exact hz
        simp only [M, mass, ite_eq_right hna]
      simp only [hm, tsum_zero, Finset.sum_const_zero, zero_le]
  have hsplit (π : Equiv.Perm (Fin 2)) :
      (∑' c, M π c) = M π (.inl ()) + ∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c) := by
    rw [Summable.tsum_sum (f := M π) ENNReal.summable ENNReal.summable, tsum_fintype]
    simp only [Fintype.sum_unique]
  have hperm :
      (∑ π : Equiv.Perm (Fin 2), ∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c)) =
        ∑ i : Fin 2, ∑ a : Fin 2, ∑ π : Equiv.Perm (Fin 2), ∑' y : Pt, M π (.inr (i, a, y)) := by
    have hp (π : Equiv.Perm (Fin 2)) :
        (∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c)) =
          ∑ i : Fin 2, ∑ a : Fin 2, ∑' y : Pt, M π (.inr (i, a, y)) := by
      rw [ENNReal.tsum_prod' (f := fun p : Fin 2 × Fin 2 × Pt => M π (.inr p)), tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.tsum_prod' (f := fun p : Fin 2 × Pt => M π (.inr (i, p))), tsum_fintype]
    simp_rw [hp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  let B := ENNReal.ofReal (C * (t / s))
  have hB : (∑ i : Fin 2, ∑ a : Fin 2, B * I) = ENNReal.ofReal (4 * C * (t / s)) * I := by
    simp only [Fin.sum_univ_two, ← add_mul]
    congr 1
    dsimp only [B]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc
    _ = (∑ π : Equiv.Perm (Fin 2), M π (.inl ())) +
        ∑ π : Equiv.Perm (Fin 2), ∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c) := by
      rw [ENNReal.tsum_prod (f := M), tsum_fintype (f := fun π : Equiv.Perm (Fin 2) => ∑' c, M π c)]
      simp_rw [hsplit, Finset.sum_add_distrib]
    _ ≤ I + ∑ i : Fin 2, ∑ a : Fin 2, B * I := by
      rw [hperm]
      exact add_le_add hder (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hsam i a)
    _ = _ := by
      rw [hB]
      calc
        _ = (ENNReal.ofReal 1 + ENNReal.ofReal (4 * C * (t / s))) * I := by
          rw [add_mul, ENNReal.ofReal_one, one_mul]
        _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]

end Item5BilinearForwardIx

end TiltedIsing.Impl.RG.Packet3
