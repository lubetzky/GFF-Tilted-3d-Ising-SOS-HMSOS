-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalSeries
import Mathlib.Tactic

/-! # The localized input columns of the one-source branching operator -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- A unit zero-jet contact in one ordered flavor word, placed at the
marked site in relative coordinates. -/
@[expose] noncomputable def sourceRGRawContactColumn (α : Fin 2 → JetLeg) : SourceRGRawKernel :=
  sourceRGRawSector fun a x => if a = α ∧ x = 0 then 1 else 0

/-- The unit contact is supported on complete degree two. The marked
engineering mass including the factor of the shell scale is exactly
`ρ ^ 2 / 2` (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawContactColumn_degreeMass
    {κ ρ s : ℝ} (hs : 0 < s) (α : Fin 2 → JetLeg) (hα : jetWordOrder α = 0)
    (n : ℕ) :
    let mass := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 (sourceRGRawContactColumn α)
    Summable mass ∧
      s * (((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) * ∑' y, mass y) =
        if n = 0 then ρ ^ 2 / 2 else 0 := by
  classical
  intro mass
  by_cases hn : n = 0
  · subst n
    let z : Fin 2 → JetLeg × (ℤ × ℤ) := fun j => (α j, 0)
    have hz (y : Fin 2 → JetLeg × (ℤ × ℤ)) :
        ((fun j => (y j).1) = α ∧ (fun j => (y j).2) = 0) ↔ y = z := by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact funext fun j => Prod.ext (congrFun h₁ j) (congrFun h₂ j)
      · rintro rfl
        exact ⟨rfl, rfl⟩
    have hm (y : Fin 2 → JetLeg × (ℤ × ℤ)) :
        mass y = if y = z then (s ^ 2)⁻¹ else 0 := by
      unfold mass sourceRGChildMassTerm sourceRGRawContactColumn sourceRGRawSector
      simp only [ite_true, hz]
      by_cases hy : y = z
      · subst y
        have hzero : (Fin.cons (0 : ℤ × ℤ) (fun j => (z j).2) : Fin 3 → ℤ × ℤ) = 0 := by
          funext j
          refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
        have hdiam : jetPositionDiameter (0 : Fin 3 → ℤ × ℤ) = 0 := by
          simp [jetPositionDiameter, rgIntegerDisplacement]
        simp [z, hα, hzero, jetPositionWeight, hdiam]
      · simp [hy]
    have hsum : HasSum mass (s ^ 2)⁻¹ := by
      simpa only [hm z, ite_true] using
        (hasSum_single (f := mass) z (fun y hy => by rw [hm, ite_eq_right hy]))
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq, mul_pow, Real.sq_sqrt hs.le]
    norm_num
    field_simp [hs.ne']
  · have hdeg : n + 2 ≠ 2 := by omega
    have hz (y : Fin (n + 2) → JetLeg × (ℤ × ℤ)) : mass y = 0 := by
      simp only [mass, sourceRGChildMassTerm, ite_true, sourceRGRawContactColumn,
        sourceRGRawSector, dite_eq_right hdeg, mul_zero, norm_zero]
    simp only [hz, tsum_zero, mul_zero, ite_eq_right hn, and_true]
    exact summable_zero.congr fun y => (hz y).symm

/-- The signed local branching series of a unit contact is absolutely
summable at the selected causal shell and bounded by the ordinary 
mass times the line and Gram ratio. The contact pays the same scale
factor as an ordinary non-marginal column (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalContact_of_budget
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    ∀ (α : Fin 2 → JetLeg), jetWordOrder α = 0 → ∀ w w' : Fin 2,
      let T := sourceRGRawLocalSeriesTerm g ζ V.value (sourceRGRawContactColumn α) w w'
      Summable (fun v => ‖T v‖) ∧ (∑' v, ‖T v‖) ≤ (c₁ / cΓ) * M * O.dBeta := by
  intro s ζ g V G hV hVbound α hα w w' T
  let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0
    (sourceRGRawContactColumn α)
  let P (n : ℕ) := if 2 ≤ n then
    ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y
    else 0
  have hM n : Summable (mass n) :=
    (sourceRGRawContactColumn_degreeMass (κ := κ) (ρ := ρ) G.scale_pos α hα n).1
  have hP (n : ℕ) : s * P n = if n = 2 then ρ ^ 2 / 2 else 0 := by
    by_cases hn : 2 ≤ n
    · have he : n - 2 = 0 ↔ n = 2 := by omega
      simpa only [P, ite_eq_left hn, he] using
        (sourceRGRawContactColumn_degreeMass (κ := κ) (ρ := ρ) G.scale_pos α hα (n - 2)).2
    · have hne : n ≠ 2 := by omega
      simp [P, hn, hne]
  have hPs : Summable P := by
    apply summable_of_ne_finset_zero (s := {2})
    intro n hn
    have hne : n ≠ 2 := fun h => hn (Finset.mem_singleton.mpr h)
    exact (mul_eq_zero.mp ((hP n).trans (ite_eq_right hne))).resolve_left G.scale_pos.ne'
  have hsum : s * ∑' n, P n = ρ ^ 2 / 2 := by
    rw [← tsum_mul_left, tsum_congr hP, tsum_ite_eq]
  obtain ⟨hT, hbound⟩ :=
    hmsosSampledOneSourceLocalSeries_of_markedDegreeMass O hcausal hnorm hnormSmall
      j hρ hdegree hsmall G hV hVbound (sourceRGRawContactColumn α) w w' hM hPs
  change (∑' v, ‖T v‖) ≤ _ * (s * ∑' n, P n) at hbound
  refine ⟨hT, hbound.trans_eq ?_⟩
  rw [hsum]
  field_simp [hρ.ne']

end TiltedIsing.Impl.RG
