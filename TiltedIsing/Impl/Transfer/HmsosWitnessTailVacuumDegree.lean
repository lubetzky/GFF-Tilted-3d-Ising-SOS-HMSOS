-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledBulkScalar
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBalancedOrder
import Mathlib.Tactic

/-! # The vacuum normalization is independent of the degree weight -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
private theorem witnessLastMode_planarVacuumColour_degree_eq_one
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (s cGram : ℝ) {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (degree : Fin (r + 1) → ℕ)
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (bulk : Fin (r + 1) → JetKernel p) :
    witnessLastModePlanarVacuumColour D g ρ s cGram degree col bulk =
      witnessLastModePlanarVacuumColour D g 1 s cGram degree col bulk := by
  let f (i : Fin (r + 1)) := degree i + 2
  let slot := (jetKernelOneStepInputEnum f).symm
  let black j := col (slot j).1 (slot j).2
  let role := firstTreeChoiceRole black Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  unfold witnessLastModePlanarVacuumColour
  dsimp only
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  swap
  · dsimp only [role, black, slot, q, f] at hb
    simp only [dite_eq_right hb]
  let σ := firstTreeBalancedRoleEnum role hb
  let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
  have hlen (i : Fin (r + 1)) : (a.words i).length = f i := by
    simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
  let pivot (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
  let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
    (z ((a.words 0).get (pivot 0))).2 = 0}
  let U (t : ℝ) (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :=
    let e := (finCongr (hlen i)).symm
    let α := l ∘ e
    ((f i).factorial : ℂ)⁻¹ *
      (((t ^ f i * (Real.sqrt s) ^ f i : ℝ) : ℂ) *
        (s : ℂ) ^ jetWordOrder α) *
      (if jetKernelOneStepWordColorMask (col i) α then (bulk i).value (f i) α (x ∘ e) else 0)
  let cumulant (z : X) :=
    renormalizedVertexCumulant a (jetKernelOneStepCovariance
      (jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value)
      (fun j => z.val (Fin.castAdd n j)))
  have hcond := hb
  dsimp only [role, black, slot, q, f] at hcond
  simp only [hcond, dite_eq_left]
  change ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q *
      (∑' z : X, jetKernelOneStepInputProduct a (U ρ) z.val * cumulant z) =
    ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / ((1 : ℝ) : ℂ)^2)^q *
      (∑' z : X, jetKernelOneStepInputProduct a (U 1) z.val * cumulant z)
  have hn : n = 0 := witnessLastMode_vacuumRole_external_eq_zero black
  have htotal : ∑ i, f i = 2 * q := by
    have h := Fintype.card_congr σ
    simp only [Fintype.card_fin] at h
    change q + q + n = _ at h
    rw [hn, add_zero] at h
    simpa only [JetKernelOneStepInputSlots, Fintype.card_sigma, Fintype.card_fin, two_mul] using h.symm
  have hU (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) : U ρ i l x = (ρ : ℂ)^f i * U 1 i l x := by
    dsimp only [U]
    push_cast
    simp only [one_pow, one_mul]
    ring
  have hProduct (z : X) : jetKernelOneStepInputProduct a (U ρ) z.val * cumulant z =
      (ρ : ℂ)^(2 * q) * (jetKernelOneStepInputProduct a (U 1) z.val * cumulant z) := by
    simp only [jetKernelOneStepInputProduct, hU, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, htotal, mul_assoc]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  simp only [hProduct, tsum_mul_left, Complex.ofReal_one, one_pow, div_one]
  rw [div_pow, ← pow_mul, ← mul_assoc, mul_assoc ((r + 1).factorial : ℂ)⁻¹,
    div_mul_cancel₀ _ (pow_ne_zero _ hρ')]

/-- All vacuum fields are paired. Their degree weights cancel the
inverse weights in the vacuum coefficient before any infinite sum is
taken. The sampled bulk scalar is therefore independent of the
positive degree used for the ordinary and marked estimates
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastMode_sampledBulkScalar_eq_of_degree
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (cGram : ℝ) (Δuv : ℂ) :
    lastMode_sampledBulkScalar D V H ρ cGram Δuv =
      lastMode_sampledBulkScalar D V H ρ' cGram Δuv := by
  unfold lastMode_sampledBulkScalar
  dsimp only
  congr 2
  apply tsum_congr
  intro j
  apply tsum_congr
  intro r
  unfold witnessLastModePlanarVacuumOrder
  apply tsum_congr
  intro degree
  unfold witnessLastModePlanarVacuumDegrees
  split_ifs
  · apply Finset.sum_congr rfl
    intro col _
    rw [witnessLastMode_planarVacuumColour_degree_eq_one _ _ hρ,
      witnessLastMode_planarVacuumColour_degree_eq_one _ _ hρ']
  · rfl

end TiltedIsing.Impl.Transfer
