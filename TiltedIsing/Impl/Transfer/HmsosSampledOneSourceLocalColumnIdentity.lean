-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalOperator
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticProjectionIdentity
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceReconstruction
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedHomogeneity
import Mathlib.Tactic

/-! # Identification of the weighted local branching columns -/

public section

namespace TiltedIsing.Impl.RG

/-- A coordinate kernel vanishes away from its one field degree. -/
theorem sourceRGRawWeightedCoordinateKernel_degree
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) {n : ℕ} (hn : n ≠ 2 * i.1 + 2)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawWeightedCoordinateKernel κ ρ s i n α x = 0 := by
  unfold sourceRGRawWeightedCoordinateKernel sourceRGRawSector
  exact dite_eq_right hn

/-- A balanced coordinate has no coefficient in the other charge sectors. -/
theorem sourceRGRawWeightedCoordinateKernel_charge
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex)
    (hi : (∑ l, jetKernelOneStepColorCharge (i.2.1 l)) = 0)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (∑ l, jetKernelOneStepColorCharge (α l)) ≠ 0) :
    sourceRGRawWeightedCoordinateKernel κ ρ s i n α x = 0 := by
  by_cases hn : n = 2 * i.1 + 2
  · subst n
    rw [sourceRGRawWeightedCoordinateKernel_apply_even]
    apply ite_eq_right
    intro he
    obtain ⟨k, β, y⟩ := i
    have hab : β = α ∧ y = x := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] using he
    exact h (hab.1 ▸ hi)
  · exact sourceRGRawWeightedCoordinateKernel_degree κ ρ s i hn α x

/-- Marginal subtraction fixes each nonmarginal coordinate kernel. -/
theorem sourceRGRawMarginalRemainder_coordinate_of_nonmarginal
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) (hi : i.1 + jetWordOrder i.2.1 ≠ 0) :
    sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) =
      sourceRGRawWeightedCoordinateKernel κ ρ s i := by
  funext n α x
  unfold sourceRGRawMarginalRemainder
  split
  · rename_i h
    by_cases hn : n = 2 * i.1 + 2
    · have hk : i.1 = 0 := by omega
      have horder : jetWordOrder α ≠ jetWordOrder i.2.1 := by omega
      simp only [sourceRGRawWeightedCoordinateKernel_eq_zero_of_wordOrder κ ρ s i α _ horder,
        tsum_zero, sub_zero]
    · simp only [sourceRGRawWeightedCoordinateKernel_degree κ ρ s i hn α,
        tsum_zero, sub_zero]
  · exact sub_zero _

private theorem sourceRGRawWeightedCoordinateKernel_origin_zero
    (κ ρ s : ℝ) (α : Fin 2 → JetLeg) (hα : jetWordOrder α = 0) :
    sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, 0⟩ = 0 := by
  let i : SourceRGRawSourceIndex := ⟨0, α, 0⟩
  have hw : sourceRGRawAnchoredRemainderWeight 0 κ ρ s i = 0 := by
    simp [i, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
      hα, rgIntegerDisplacement]
  funext n β x
  by_cases hn : n = 2 * i.1 + 2
  · subst n
    rw [sourceRGRawWeightedCoordinateKernel_apply_even]
    simp [show (⟨0, α, 0⟩ : SourceRGRawSourceIndex) = i from rfl, hw]
  · exact sourceRGRawWeightedCoordinateKernel_degree κ ρ s i hn β x

private theorem sourceRGRawLocalSeriesTerm_zero
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V : SourceRGRawKernel) (w w' : Fin 2) (v : SourceRGRawLocalSeriesIndex) :
    sourceRGRawLocalSeriesTerm g ζ V 0 w w' v = 0 := by
  unfold sourceRGRawLocalSeriesTerm
  split
  · unfold sourceRGRawLocalFiberTerm
    rw [sourceRGRawColorContraction_eq_zero_of_slot g _ _ v.1.2.1
      (fun α x => by simp only [Function.update_self, Pi.zero_apply])]
    simp only [Pi.zero_apply, mul_zero]
  · rfl

private theorem sourceRGRawLocalSeriesTerm_quadratic_zero
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2) (v : SourceRGRawLocalSeriesIndex)
    (hU : ∀ n, n ≠ 2 → ∀ α x, U n α x = 0)
    (h : ¬ (v.1.2.2 v.1.2.1 = 2 ∧ ∀ i, 2 ≤ v.1.2.2 i ∧ Even (v.1.2.2 i))) :
    sourceRGRawLocalSeriesTerm g ζ V (sourceRGRawMarginalRemainder U) w w' v = 0 := by
  obtain ⟨⟨r, root, f⟩, z, x⟩ := v
  by_cases hf : ∀ i, 2 ≤ f i ∧ Even (f i)
  · have hr : f root ≠ 2 := fun e => h ⟨e, hf⟩
    simp only [sourceRGRawLocalSeriesTerm, ite_eq_left hf, sourceRGRawLocalFiberTerm]
    let d := jetKernelOneStepDatumOfFiber (Nat.succ_pos (r + 1))
      (fun i => f i - 2) z.1.val z.2.1 z.2.2
    have hlen : (d.family.words root).length ≠ 2 := by
      rw [d.length]
      change f root - 2 + 2 ≠ 2
      rwa [Nat.sub_add_cancel (hf root).1]
    rw [sourceRGRawColorContraction_eq_zero_of_slot g d _ root (fun α y => by
      simp only [Function.update_self, sourceRGRawMarginalRemainder, hU _ hlen,
        hlen, false_and, ite_false, sub_zero])]
    simp only [Pi.zero_apply, mul_zero]
  · simp only [sourceRGRawLocalSeriesTerm, ite_eq_right hf]

private theorem tsum_sigma_product {I Y : Type*} {X : I → Type*}
    (T : (Σ z, X z × Y) → ℂ) (hT : Summable T) :
    (∑' z : Σ i, X i, ∑' y : Y, T ⟨z.1, z.2, y⟩) = ∑' v, T v := by
  let e := Equiv.sigmaProdDistrib X Y
  have hs := e.summable_iff.mpr hT
  exact hs.tsum_prod.symm.trans (e.tsum_eq T)

set_option backward.isDefEq.respectTransparency false in
private theorem sourceRGRawQuadraticLocalSeriesTerm_eq_tsum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2)
    (hU : ∀ n α x, (∑ l, jetKernelOneStepColorCharge (α l)) ≠ 0 → U n α x = 0)
    (hdeg : ∀ n, n ≠ 2 → ∀ α x, U n α x = 0)
    (z : Σ t : (Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ),
      SourceRGRawQuadraticLocalFiber (fun i => t.2.2 i - 2)) :
    (if h : z.1.2.2 z.1.2.1 = 2 ∧ ∀ i, 2 ≤ z.1.2.2 i ∧ Even (z.1.2.2 i) then
      sourceRGRawQuadraticLocalFiberTerm g ζ V U (fun i => z.1.2.2 i - 2)
        z.1.2.1 (by rw [h.1]) ![jetBlackLabel w, jetWhiteLabel w'] z.2
    else 0) =
      ∑' y, sourceRGRawLocalSeriesTerm g ζ V (sourceRGRawMarginalRemainder U)
        w w' ⟨z.1, z.2, y⟩ := by
  split
  · rename_i hz
    have he := sourceRGRawQuadraticLocalFiberTerm_eq_tsum_of_centeredWord g ζ V U
      (fun i => z.1.2.2 i - 2) z.1.2.1 (by rw [hz.1]) w w' z.2 hU
    rw [he]
    apply tsum_congr
    intro y
    exact (ite_eq_left hz.2).symm
  · rename_i hz
    symm
    calc
      _ = ∑' _ : Fin 2 → ℤ × ℤ, (0 : ℂ) := tsum_congr fun y =>
        sourceRGRawLocalSeriesTerm_quadratic_zero g ζ V U w w' ⟨z.1, z.2, y⟩ hdeg hz
      _ = 0 := tsum_zero

/-- The quadratic column in the bounded operator is the same signed
complete-degree series as the locally subtracted unit input. Only
quadratic marked slots contribute, and the signed position sum is taken
inside its retained color fiber (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceQuadraticLocalBranchColumn_eq_centeredSeries
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V : SourceRGRawKernel) (α : Fin 2 → JetLeg)
    (x : Fin 2 → ℤ × ℤ) (w w' : Fin 2)
    (hα : (∑ l, jetKernelOneStepColorCharge (α l)) = 0) :
    let U := sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩
    let T := sourceRGRawLocalSeriesTerm g ζ V (sourceRGRawMarginalRemainder U) w w'
    Summable (fun v => ‖T v‖) →
    hmsosSampledSourceQuadraticLocalBranchColumn g ζ κ ρ s V α x w w' = ∑' v, T v := by
  intro U T hT
  have hdeg (n : ℕ) (hn : n ≠ 2) (β : Fin n → JetLeg) y : U n β y = 0 :=
    sourceRGRawWeightedCoordinateKernel_degree κ ρ s ⟨0, α, x⟩ hn β y
  unfold hmsosSampledSourceQuadraticLocalBranchColumn
  exact (tsum_congr (sourceRGRawQuadraticLocalSeriesTerm_eq_tsum g ζ V U w w'
    (sourceRGRawWeightedCoordinateKernel_charge κ ρ s ⟨0, α, x⟩ hα) hdeg)).trans
      (tsum_sigma_product T hT.of_norm)

/-- Scaling the marked slot scales each term of the signed local series. -/
theorem sourceRGRawLocalSeriesTerm_mul
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (c : ℂ) (w w' : Fin 2) (z : SourceRGRawLocalSeriesIndex) :
    sourceRGRawLocalSeriesTerm g ζ V (fun n α x => c * U n α x) w w' z =
      c * sourceRGRawLocalSeriesTerm g ζ V U w w' z := by
  unfold sourceRGRawLocalSeriesTerm
  split
  · simp only [sourceRGRawLocalFiberTerm, sourceRGRawColorContraction_update_mul]
    ring
  · exact (mul_zero c).symm

/-- A weighted centered input in the signed local series contributes
exactly its coefficient times the column of the local operator. A
nonzero coordinate of the running state has a charge-balanced label;
the zero-weight marginal contact needs no summation
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceLocalRemainderColumn_apply_eq_centeredSeries
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V : SourceRGRawKernel) (i : SourceRGRawSourceIndex)
    (c : ℂ) (w w' : Fin 2)
    (hcharge : c ≠ 0 → (∑ l, jetKernelOneStepColorCharge (i.2.1 l)) = 0) :
    let U := sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    Summable (fun z => ‖sourceRGRawLocalSeriesTerm g ζ V (fun n α x => c * U n α x) w w' z‖) →
    c * hmsosSampledSourceLocalRemainderColumn g ζ κ ρ s V i w w' =
      ∑' z, sourceRGRawLocalSeriesTerm g ζ V (fun n α x => c * U n α x) w w' z := by
  intro U hS
  simp_rw [sourceRGRawLocalSeriesTerm_mul] at hS ⊢
  rw [tsum_mul_left]
  by_cases hc : c = 0
  · simp only [hc, zero_mul]
  · congr 1
    by_cases hi : i.1 + jetWordOrder i.2.1 = 0
    · obtain ⟨k, α, x⟩ := i
      have hk : k = 0 := Nat.eq_zero_of_add_eq_zero_right hi
      subst k
      by_cases hx : x = 0
      · subst x
        have hα : jetWordOrder α = 0 := by simpa only [zero_add] using hi
        simp only [hmsosSampledSourceLocalRemainderColumn, dite_eq_left hi, ite_true, U,
          sourceRGRawWeightedCoordinateKernel_origin_zero κ ρ s α hα]
        have he : sourceRGRawMarginalRemainder 0 = 0 := by
          funext n β y
          simp [sourceRGRawMarginalRemainder]
        simp only [he, sourceRGRawLocalSeriesTerm_zero, tsum_zero]
      · have hS' : Summable (fun z => ‖sourceRGRawLocalSeriesTerm g ζ V U w w' z‖) :=
          (summable_mul_left_iff (norm_ne_zero_iff.mpr hc)).mp
            (hS.congr (fun _ => norm_mul _ _))
        simp only [hmsosSampledSourceLocalRemainderColumn, dite_eq_left hi, ite_eq_right hx, cast_eq]
        exact hmsosSampledSourceQuadraticLocalBranchColumn_eq_centeredSeries g ζ κ ρ s V α x w w'
          (hcharge hc) hS'
    · rw [hmsosSampledSourceLocalRemainderColumn, dite_eq_right hi]
      simp only [hmsosSampledSourceLocalBranchColumn, U,
        sourceRGRawMarginalRemainder_coordinate_of_nonmarginal κ ρ s i hi]

end TiltedIsing.Impl.RG
