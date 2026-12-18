-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredTupleLimit
import Mathlib.Tactic

/-! # From grouped receiving defects to anchored terminal tuples -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Filter MeasureTheory TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open scoped ENNReal Topology

/-- The fixed-word receiving comparison gives total-variation convergence
of the exact anchored terminal tuple. The slots keep their labels throughout
the comparison. -/
theorem p8TerminalAnchoredTuple_tendsto_plane_of_jetWordComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    let D := packet7C3SelectedChart P i
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {r : ℕ} {f src : Fin (r+1) → ℕ}
      (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k)), (∀ k, Nonempty (Fin (f k) ⊕ Fin (src k))) →
    let Side := {L : ℝ // 0 < L}
    let l := comap (Subtype.val : Side → ℝ) atTop
    let T (L : Side) := packet7InitialRadius D / 2 * L.val
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let Word := ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ
    ∀ (U : Word) (V : Side → Word) [∀ k, IsFiniteMeasure (U k).variation]
      [∀ L k, IsFiniteMeasure (V L k).variation],
    ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ cap → 0 < ρ →
    (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation) < ⊤) →
    (∀ k, Tendsto (fun L : Side =>
      haveI : Fact (0 < R * T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      nativeJetMass (T L) κ ρ R R (dirs k) (V L k - U k)) l (𝓝 0)) →
    Tendsto (fun L : Side =>
      haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      (p8TerminalAnchoredTuple D g j L.val β dirs keep (V L)).etvDist
        (p8TerminalPlaneAnchoredTuple D g j β dirs keep U)) l (𝓝 0) := by
  obtain ⟨cap, hcap, hTuple⟩ := p8TerminalAnchoredTuple_tendsto_plane_of_movingWords P
  refine ⟨cap, hcap, ?_⟩
  intro i g j D hz r f src β dirs hd hf keep hSlots Side l T R Word U V _ _
    κ ρ hκ hκcap hρ hPlane hCmp
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let weight (L : Side) (k : Fin (r+1)) (μ : VectorMeasure
      ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
    haveI : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂μ.variation
  let plane (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
  let δ (L : Side) (k : Fin (r+1)) := weight L k (V L k-U k)
  have hδ (k : Fin (r+1)) : Tendsto (fun L => δ L k) l (𝓝 0) := by
    let e := ENNReal.ofReal (ρ^(f k)*(Real.sqrt R)^(f k)*R^(ordinaryJetOrder (dirs k) + src k)/R^2)
    have he : e ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have ht : Tendsto (fun L => e * δ L k) l (𝓝 0) := hCmp k
    have hMul := ENNReal.Tendsto.const_mul ht (a := e⁻¹) (Or.inr (by simpa only [ne_eq, ENNReal.inv_eq_top] using he))
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel he ENNReal.ofReal_ne_top, one_mul, mul_zero] using hMul
  let ε L := ∑ k, δ L k
  have hε : Tendsto ε l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hδ k)
  let M := (∑ k, plane k)+1
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.sum_ne_top.2 (fun k _ => (hPlane k).ne), ENNReal.one_ne_top⟩
  apply hTuple i g j hz β dirs hd hf keep hSlots U V M hM ε hε κ hκ hκcap hPlane
  filter_upwards [hε.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < 1))] with L hL k
  haveI : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
  let : Nonempty (Fin (f k) ⊕ Fin (src k)) := hSlots k
  have hU : weight L k (U k) ≤ plane k := lintegral_mono fun x =>
    referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ (R • x)
  have hP : plane k ≤ ∑ k, plane k := Finset.single_le_sum (fun k _ => bot_le) (Finset.mem_univ k)
  have hD : δ L k ≤ ε L := Finset.single_le_sum (fun k _ => bot_le) (Finset.mem_univ k)
  have hV : weight L k (V L k) ≤ weight L k (U k)+δ L k := by
    unfold weight δ
    have ht : (V L k).variation ≤ (U k).variation + (V L k-U k).variation := by
      calc
        (V L k).variation = (U k + (V L k-U k)).variation := by congr 1; abel
        _ ≤ _ := VectorMeasure.variation_add_le
    exact (lintegral_mono' ht le_rfl).trans_eq (lintegral_add_measure ..)
  exact ⟨(hU.trans hP).trans le_self_add, hV.trans (add_le_add (hU.trans hP) (hD.trans hL.le)), hD⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
