-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDatumDefect
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDegreeReserve
import Mathlib.Tactic

/-! # The absolute planar vacuum mass at one degree and colour choice -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

/-- The pinned planar vacuum contraction, with its engineering and
logarithmic-order normalizations, costs `s^2` times the bulk input
masses. Its signed cumulant is the planar part of the quotient
comparison in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem witnessLastMode_planarVacuumDatum_le
    {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hGram : 0 ≤ cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (htrans : ∀ t l m, G (l.1, l.2 + t) (m.1, m.2 + t) = G l m)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hG : ∀ l m, G l m = ⟪A l, B m⟫_ℂ) (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hlineSum : ∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hline : ∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ Λ / s ^ 2)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, Even (degree i + 2))
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (bulk : Fin (r + 1) → JetKernel p) (hbulk : ∀ i, (bulk i).FiniteAt κ ρ s) :
    let V (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
        (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
    let M (i : Fin (r + 1)) :=
      (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
        ((bulk i).maskedDegreeNorm κ s (degree i) (jetKernelOneStepWordColorMask (col i))).toReal
    let X := {z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ) // (z ((a.words root).get (pivot root))).2 = 0}
    let P (z : X) := jetKernelOneStepInputProduct a V z.val *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance G (fun j => z.val (Fin.castAdd 0 j)))
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    Summable (fun z => ‖P z‖) ∧ ‖factor * ∑' z, P z‖ ≤
      s ^ 2 * (∏ i, M i) * witnessLastModeVacuumBranching Λ r := by
  intro V M X P factor
  have hV (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖V i α (fun j => x j + t)‖ = ‖V i α x‖ :=
    congrArg norm (witnessLastModeLiftedVacuumRow_translate
      (bulk i) θ ρ s (degree i) (col i) _ _ t)
  have hrow (i : Fin (r + 1)) :=
    witnessLastMode_liftedVacuumRow_mass_cast (bulk i) θ hθ κ ρ s hρ hs
      (hbulk i) (degree i) (heven i) (col i) _ (hlen i) (pivot i)
  have hmass := finiteVolumeBBF_liftedHistoryMass_sum_le a root pivot G htrans V hV κ s Λ hs hΛ
    hlineSum hline M (fun i => (hrow i).1) (fun i => (hrow i).2.le)
  let mass (z : X) := ∑ h, finiteVolumeBBFLiftedHistoryMass a h G V κ s z.val
  have hpoint (z : X) : (s ^ 2)⁻¹ * ‖P z‖ ≤ mass z := by
    let Z := fun j => z.val (Fin.castAdd 0 j)
    let C := jetKernelOneStepCovariance G Z
    have hC : ‖renormalizedVertexCumulant a C‖ ≤ jetKernelOneStepWickMajorant a C 1 :=
      jetKernelOneStep_cumulant_le_majorant a (fun i => (hlen i).symm ▸ heven i) C
        (fun i => A (Z (Fin.castAdd q i))) (fun j => B (Z (Fin.natAdd q j))) 1 zero_le_one
        (fun i j => hG _ _) (fun _ => hA _) (fun _ => hB _)
    change (s ^ 2)⁻¹ * ‖jetKernelOneStepInputProduct a V z.val *
      renormalizedVertexCumulant a C‖ ≤ mass z
    rw [norm_mul, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hC (by positivity)).trans ?_
    rw [jetKernelOneStep_majorant_eq_history_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    rw [finiteVolumeBBFLiftedHistoryMass_eq_root_area a h G V κ s hs, one_pow, mul_one, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    apply one_le_mul_of_one_le_of_one_le
    · simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (r + 1) => (1 : ℝ))
          (g := fun i => jetPositionWeight κ s (fun j => (z.val ((a.words i).get j)).2))
          (fun _ _ => zero_le_one) (fun _ _ => Real.one_le_exp (by positivity)))
    · let weight (j : Fin h.1.val.toList.length) := jetKernelOneStepLineWeight κ s
          ((z.val (Fin.castAdd 0 (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
            (z.val (Fin.castAdd 0 (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
      change 1 ≤ ∏ j, weight j
      simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (g := weight)
          (fun _ _ => zero_le_one) (fun j _ => Real.one_le_exp (by positivity)))
  have hunscaled (z : X) : ‖P z‖ ≤ s ^ 2 * mass z :=
    (inv_mul_le_iff₀ (sq_pos_of_pos hs)).mp (hpoint z)
  have hsP : Summable (fun z => ‖P z‖) :=
    (hmass.1.mul_left (s ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hunscaled
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v}))
  have hreserve' : ‖factor‖ * (count * Λ ^ r) ≤ witnessLastModeVacuumBranching Λ r := by
    have hpow : 1 ≤ (5 / 4 : ℝ) ^ (2 * q) := one_le_pow₀ (by norm_num)
    refine (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by dsimp [count]; positivity) hpow) (norm_nonneg _)).trans ?_
    exact witnessLastMode_vacuumDefect_degreeReserve_allOrders a ρ cGram Λ hρ hGram hΛ hreserve
  refine ⟨hsP, ?_⟩
  rw [norm_mul]
  calc
    _ ≤ ‖factor‖ * (∑' z, ‖P z‖) :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsP) (norm_nonneg _)
    _ ≤ ‖factor‖ * (s ^ 2 * ∑' z, mass z) := by
      rw [← tsum_mul_left (a := s ^ 2) (f := mass)]
      exact mul_le_mul_of_nonneg_left
        (hsP.tsum_le_tsum hunscaled (hmass.1.mul_left (s ^ 2))) (norm_nonneg _)
    _ ≤ ‖factor‖ * (s ^ 2 * (count * ((∏ i, M i) * Λ ^ r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass.2 (sq_nonneg _)) (norm_nonneg _)
    _ = (s ^ 2 * ∏ i, M i) * (‖factor‖ * (count * Λ ^ r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hreserve' (by dsimp [M]; positivity)

end TiltedIsing.Impl.Transfer
