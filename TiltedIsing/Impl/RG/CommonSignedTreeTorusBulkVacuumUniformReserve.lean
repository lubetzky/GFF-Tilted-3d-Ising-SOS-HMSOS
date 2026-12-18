-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumMarkedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusNativeBulkVacuumTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumBudget
import Mathlib.Tactic

/-! # A common bulk vacuum image prefactor from numerical reserves -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

private theorem bulkVacuumDegreeMajorant_of_commonBudgets
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) {κ ρ s Cgram t q M : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (hOrd : (V.normAt κ ρ s).toReal ≤ q)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (ht : 0 ≤ t)
    (hBsum : Summable (fun n => (8 * Real.sqrt (Cgram*s))^(n+2) * B n))
    (hBM : (∑' n, (8 * Real.sqrt (Cgram*s))^(n+2) * B n) ≤ M) :
    ∃ A : ℕ → ℝ, Summable A ∧ (∑' n, A n) ≤ q + t*M ∧
      (∀ n, (ρ * Real.sqrt s) ^ (n+2) * (V.degreeNorm κ s n).toReal / s^2 ≤ A n) ∧
      (∀ n, (8 * Real.sqrt (Cgram*s))^(n+2) * (t * B n) ≤ A n) := by
  let Q (n : ℕ) := V.oneStepInputDegreeMass κ ρ s (n+2)
  let P (n : ℕ) := (8 * Real.sqrt (Cgram*s))^(n+2) * B n
  let A (n : ℕ) := Q n + t * P n
  have hQ : Summable Q := (summable_nat_add_iff 2).mpr hV.oneStepInputDegreeMass_summable
  have hQsum : ∑' n, Q n = (V.normAt κ ρ s).toReal := by
    have h := hV.oneStepInputDegreeMass_summable.sum_add_tsum_nat_add 2
    have hz : ∑ j ∈ Finset.range 2, V.oneStepInputDegreeMass κ ρ s j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [JetKernel.oneStepInputDegreeMass, show ¬ 2 ≤ j from not_le.mpr (Finset.mem_range.mp hj)]
    rw [hz, zero_add, hV.tsum_oneStepInputDegreeMass] at h
    exact h
  have hOrdQ n : (ρ * Real.sqrt s) ^ (n+2) * (V.degreeNorm κ s n).toReal / s^2 = Q n := by
    unfold Q
    rw [JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rw [Real.rpow_sub hs, Real.rpow_two]
    have hPow : (Real.sqrt s)^(n+2) = s^(((n+2 : ℕ) : ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      ring
    rw [mul_pow, hPow]
    push_cast
    ring
  refine ⟨A,hQ.add (hBsum.mul_left t),?_,?_,?_⟩
  · unfold A
    rw [hQ.tsum_add (hBsum.mul_left t),tsum_mul_left,hQsum]
    exact add_le_add hOrd (mul_le_mul_of_nonneg_left hBM ht)
  · intro n
    rw [hOrdQ]
    exact le_add_of_nonneg_right (mul_nonneg ht (mul_nonneg (by positivity) (hB n)))
  · intro n
    dsimp only [A,P]
    rw [mul_left_comm]
    exact le_add_of_nonneg_left (V.oneStepInputDegreeMass_nonneg κ ρ s (n+2))

/-- The same two constants work before the chart, covariance, torus,
and edge are chosen when the ordinary mass, the marked engineering
mass, and the connected-series margin have common numerical bounds.
The mark radius is chosen by `min 1 ((x - q) / (1 + M))`. The
prefactor uses the common margin `η` for the geometric series.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem bulkVacuum_repeatedImages_of_commonDegreeBudgets
    {κ H lo x q M η : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (hx : 0 < x) (hq : q < x) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
        (V : JetKernel p) (U : SourceWord → Raw), U [] = V.value →
        ∀ {ρ s Cint Cgram Cpoint : ℝ},
        JetKernelTreeShellControl g κ s Cint Cgram →
        (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
          Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order))) →
        0 ≤ Cpoint → 0 < ρ → 4 * Real.sqrt Cgram ≤ ρ → V.FiniteAt κ ρ s →
        (V.normAt κ ρ s).toReal ≤ q →
        η ≤ 1 - 2 * max (Cpoint/Cgram) (Cint/Cgram) * x →
        (∀ u t n α y, ‖U (u.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α
          (fun j => y j + t)‖ = ‖U u n α y‖) →
        ∀ B : ℕ → ℝ, (∀ n, 0 ≤ B n) →
        Summable (fun n => (8 * Real.sqrt (Cgram*s))^(n+2) * B n) →
        (∑' n, (8 * Real.sqrt (Cgram*s))^(n+2) * B n) ≤ M →
        (∀ r (owner : Fin 2 → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1))
          (i : Fin (r+1)), i ∈ Finset.univ.image owner → ∀ typ : Fin 2 → Fin 3,
          let child := bulkVacuumRawChild U κ s owner d i typ
          Summable child ∧ (∑' z, child z) ≤ ((d.family.words i).length.factorial : ℝ) * B (d.degree i)) →
        ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ)*s →
        ∀ e : CoefficientRgEdge,
        let Γ := torusFirstStepModePeriodLattice T
        let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
        let row (γ : Γ) (i : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U (word γ) i
        let coeff (γ : Γ) := connectedScalar g U (word γ)
        let Γ' := {γ : Γ // γ ≠ 0}
        let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s))
        Summable (fun i : Γ × BulkVacuumRowIndex 2 => ‖row i.1 i.2‖) ∧
        HasSum (fun i : Γ × BulkVacuumRowIndex 2 => row i.1 i.2) (∑' γ, coeff γ) ∧
        Summable (fun γ => ‖coeff γ‖) ∧
        (∑' i : Γ' × BulkVacuumRowIndex 2, ‖row i.1.val i.2‖) ≤ C * decay ∧
        (∑' γ : Γ', ‖coeff γ.val‖) ≤ C * decay ∧
        (∑' γ, coeff γ) = connectedScalar g U [e,e] + ∑' γ : Γ', coeff γ.val := by
  obtain ⟨C₀,c,hC₀,hc,hTail⟩ := bulkVacuumBBFRows_repeatedImages_of_weightedMass
    (div_pos hκ (by positivity : 0 < Real.sqrt 2)) hH hlo
  let t := min 1 ((x-q)/(1+M))
  have ht : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hq) (by positivity))
  let Z := x * (2 * t⁻¹)^2 / η
  have hZ : 0 < Z := div_pos (mul_pos hx (by positivity)) hη
  refine ⟨Z*C₀,c,mul_pos hZ hC₀,hc,?_⟩
  intro p g V U hUzero ρ s Cint Cgram Cpoint G hpoint hp hρ hρg hV hOrd hMargin hU
    B hB hBS hBM hChild T hT hsize e
  obtain ⟨A,hA,hAx,hOrdA,hMark⟩ := bulkVacuumDegreeMajorant_of_commonBudgets V hρ G.scale_pos
    hV hOrd B hB ht.le hBS hBM
  have hxt : q + t*M ≤ x := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+M)).mp (min_le_right (1 : ℝ) ((x-q)/(1+M)))
    have h' := (mul_le_mul_of_nonneg_left (show M ≤ 1+M by linarith) ht.le).trans h
    linarith
  have hden := hη.trans_le hMargin
  have hsmall : 2 * max (Cpoint/Cgram) (Cint/Cgram) * x < 1 := by linarith
  apply hTail g U T hT s G.scale_pos hsize e Z hZ.le
  intro γ
  let f := (repeatedSourceImageEquiv (torusFirstStepModePeriodLattice T) e γ).val
  have hword : ([e,f] : SourceWord).get = Fin.cons e (fun _ : Fin 1 => f) := by
    funext j
    fin_cases j <;> rfl
  have h := bulkVacuumBBFRows_repeatedMass_of_markedReserve g V U hUzero G hpoint hp hρ hρg
    hV hU B A hB hA ht (min_le_left _ _) hx.le (hAx.trans hxt) hOrdA hMark e f hsmall
    (fun r owner d i hi => hChild r owner d i hi _)
  dsimp only at h
  rw [hword] at h
  refine ⟨h.1,h.2.trans ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) hη hMargin

end TiltedIsing.Impl.RG.Packet3

