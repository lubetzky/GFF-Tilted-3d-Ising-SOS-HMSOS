-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.PlanePlacedComplexScale
import TiltedIsing.Impl.Reference.PlaneMassMoments
import all TiltedIsing.Impl.Reference.PlaneHistoryIntegrable

/-! # Field factors applied to the incoming words of a Wick row -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The field factors may be applied to the incoming signed measures before
contracting a native plane subset. The powers use the input degrees. -/
theorem selectedPositionPlaneRetainedSubset_inputConversion_of_weighted
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ l, Fin (f l) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ l, Fin (f l) → List (Fin 2)),
        (∀ l k, (dirs l k).length ≤ 2) →
        (∀ l, Nonempty (Fin (f l) ⊕ Fin (src l))) →
        ∀ (keep : Fin m → Σ l, Fin (src l))
          (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
          (a d : Fin (r+1) → ℂ) (c : ℂ),
        (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U l).variation) < ⊤) →
        let G := nativePositionShellGeometryP D g j
        K.coefficient G root dirs keep (fun l => a l^(f l/2) • U l) d c =
          K.coefficient G root dirs keep U (fun l => a l * d l) c := by
  classical
  obtain ⟨_, cap, _, hCap, hIntegrable⟩ := selectedPositionPlaneHistory_integrable P
  refine ⟨cap, hCap, ?_⟩
  intro i g j D R hz κ hκ hcap r m f src β K root dirs hDirs hSlots keep U a d c hU G
  let (l : Fin (r+1)) : IsFiniteMeasure (U l).variation := by
    let := hSlots l
    exact ⟨variation_univ_lt_top_of_scaledSteinerMass κ R hκ (U l) (hU l)⟩
  unfold NativePositionRetainedSubset.coefficient
  apply Finset.sum_congr rfl
  intro H _
  let A := K.occurrences
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let pin : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let coeff := c * (r.factorial : ℂ)⁻¹ * ∏ l, d l^(f l/2)
  let n := H.1.val.toList.length
  let X := ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ
  let Y := Fin n → ℝ × ℝ
  let placed (p : X × Y) := nativePositionHistoryPlacement A K.pick H root p.1 p.2
  let density (p : X × Y) :=
    coeff * planeHistoryDensityAt D g j A K.pick χ ψ dirs H.1.val H.2.val (placed p)
  let retain (p : X × Y) :=
    referenceUV_reanchor pin (Sum.elim
      (fun l => placed p (K.pick (.inr (.inr l))).1 (.inl (K.pick (.inr (.inr l))).2))
      (fun l => placed p (keep l).1 (.inr (keep l).2)))
  let vol : Measure Y := Measure.pi fun _ => volume
  have hI : Integrable density ((referenceUV_coefficientProduct U).variation.prod vol) := by
    simpa only [density, placed, vol, one_mul] using
      hIntegrable i g j hz κ hκ hcap A K.pick rfl rfl H root χ ψ dirs hDirs hSlots keep pin U coeff hU
  have hMeas : Measurable density ∧ Measurable retain :=
    planeHistoryPlaced_measurable D g j hz A K.pick H root χ ψ dirs keep pin coeff
  have hScale := pinnedHistoryPushforward_complex_smul_blocks U vol density hMeas.1 hI retain hMeas.2
    (fun l => a l^(f l/2))
  change nativePositionPlacedHistoryRow G A K.pick H root χ ψ dirs keep pin
      (fun l => a l^(f l/2) • U l) coeff =
    nativePositionPlacedHistoryRow G A K.pick H root χ ψ dirs keep pin U
      (c * (r.factorial : ℂ)⁻¹ * ∏ l, (a l*d l)^(f l/2))
  have hRow (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :
      nativePositionPlacedHistoryRow G A K.pick H root χ ψ dirs keep pin V coeff =
        pinnedHistoryPushforward (referenceUV_coefficientProduct V) vol density retain := by
    simp only [nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow, G,
      nativePositionShellGeometryP, one_mul, density, planeHistoryDensityAt, placed, retain, vol]
    rfl
  rw [hRow, hScale, ← hRow, nativePositionPlacedHistoryRow_factor,
    nativePositionPlacedHistoryRow_factor (factor := c * (r.factorial : ℂ)⁻¹ * _), smul_smul]
  congr 1
  simp only [mul_pow, Finset.prod_mul_distrib, coeff]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
