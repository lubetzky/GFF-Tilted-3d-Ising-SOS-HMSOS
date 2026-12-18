-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfReadout
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import Mathlib.Tactic

/-! # Reconstructing the running source row in the marked chart -/

public section

namespace TiltedIsing.Impl.RG

/-- On a positive even coefficient row, only the column with the
same degree, labels and positions can contribute (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawWeightedCoordinateKernel_apply_even
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) (k : ℕ)
    (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :
    sourceRGRawWeightedCoordinateKernel κ ρ s i (2 * k + 2) α x =
      if i = ⟨k, α, x⟩ then (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ)⁻¹ else 0 := by
  classical
  obtain ⟨j, a, y⟩ := i
  by_cases hj : j = k
  · subst j
    simp only [sourceRGRawWeightedCoordinateKernel, sourceRGRawSector, dite_eq_left rfl,
      Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and]
    split_ifs <;> simp_all [eq_comm]
  · have hd : 2 * k + 2 ≠ 2 * j + 2 := by omega
    have hi : (⟨j, a, y⟩ : SourceRGRawSourceIndex) ≠ ⟨k, α, x⟩ :=
      fun h => hj (congrArg Sigma.fst h)
    simp only [sourceRGRawWeightedCoordinateKernel, sourceRGRawSector, dite_eq_right hd, ite_eq_right hi]

/-- The weighted column expansion of an exact row gives every coefficient
except the omitted zero-jet contact. The missing coefficient is determined
by the row's zero-momentum value and the sum of its off-contact entries.
The column expansion is absolutely summable at each evaluation point
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawRow_eq_columns_add_contact_of_weightedCoordinates
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :
    let F (i : SourceRGRawSourceIndex) :=
      v i * sourceRGRawWeightedCoordinateKernel κ ρ s i (2 * k + 2) α x
    Summable (fun i => ‖F i‖) ∧
    U (2 * k + 2) α x = (∑' i, F i) +
      if k + jetWordOrder α = 0 ∧ x = 0 then
        (∑' z, U (2 * k + 2) α z) - ∑' z, (if z = 0 then 0 else U (2 * k + 2) α z)
      else 0 := by
  classical
  intro F
  let i : SourceRGRawSourceIndex := ⟨k, α, x⟩
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ s i
  let R := U (2 * k + 2) α
  have hF (j : SourceRGRawSourceIndex) : F j = if j = i then v i * (w : ℂ)⁻¹ else 0 := by
    dsimp only [F]
    rw [sourceRGRawWeightedCoordinateKernel_apply_even]
    by_cases hj : j = i
    · subst j
      simp [i, w]
    · simp only [i] at hj
      simp only [i, ite_eq_right hj, mul_zero]
  have hsF : Summable (fun j => ‖F j‖) := by
    apply summable_of_ne_finset_zero (s := {i})
    intro j hj
    rw [hF, ite_eq_right (fun h => hj (Finset.mem_singleton.mpr h)), norm_zero]
  refine ⟨hsF, ?_⟩
  rw [tsum_congr hF, tsum_ite_eq]
  by_cases h : k + jetWordOrder α = 0 ∧ x = 0
  · obtain ⟨hk, rfl⟩ := h
    have hw : w = 0 := by
      simp [w, i, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
        hk, rgIntegerDisplacement]
    rw [hw, Complex.ofReal_zero, inv_zero, mul_zero, zero_add, if_pos ⟨hk, rfl⟩]
    let contact (z : Fin (2 * k + 2) → ℤ × ℤ) := if z = 0 then R 0 else 0
    have hc : Summable contact := summable_of_ne_finset_zero (s := {0})
      fun z hz => ite_eq_right (fun h => hz (Finset.mem_singleton.mpr h))
    have hR := (sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ hs U v hv k α).of_norm
    have he (z) : (if z = 0 then 0 else R z) = R z - contact z := by
      by_cases hz : z = 0 <;> simp [hz, contact]
    change Summable R at hR
    simp_rw [← show R = U (2 * k + 2) α from rfl, he]
    rw [hR.tsum_sub hc, show (∑' z, contact z) = R 0 from tsum_ite_eq _ _, sub_sub_cancel]
  · have hw : 0 < w := by
      unfold w i sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
        sourceRGRawSourceWeight jetPositionWeight
      split_ifs with hz
      · have hx : x ≠ 0 := fun hx => h ⟨hz, hx⟩
        obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
          by_contra! hh
          exact hx (funext hh)
        have hd : rgIntegerDisplacement (x l) ≠ 0 := by
          intro hd
          apply hl
          have h₁ : ((x l).1 : ℝ) = 0 := congrArg Prod.fst hd
          have h₂ : ((x l).2 : ℝ) = 0 := congrArg Prod.snd hd
          exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
        have hm : 0 < ∑ l, ‖rgIntegerDisplacement (x l)‖ :=
          (norm_pos_iff.mpr hd).trans_le
            (Finset.single_le_sum (f := fun l => ‖rgIntegerDisplacement (x l)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ l))
        positivity
      · positivity
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    rw [ite_eq_right h, add_zero, hv i]
    change R x = (w : ℂ) * R x * (w : ℂ)⁻¹
    rw [mul_comm (w : ℂ) (R x), mul_assoc, mul_inv_cancel₀ hw', mul_one]

end TiltedIsing.Impl.RG
