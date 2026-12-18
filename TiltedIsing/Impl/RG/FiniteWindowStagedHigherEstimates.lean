-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedChecklist
public import TiltedIsing.Impl.RG.FiniteWindowStagedHigherOrderInfimum
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherStepBound
import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring
import Mathlib.Tactic

/-! # The higher clauses of the selected staged jet estimate -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

private theorem stagedHigher_envelope_of_projectedDirections
    (w : Window) (g : ℝ) (j : ℕ) (X : PreparedCoords w)
    (h :
      ∀ Y ∈ PreparedTame w, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ f : ℕ → ℝ,
          Summable f ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
            ‖stagedCumulantTest w g j U r (fun _ => X + z • stagedLowModeProjection w Y)‖ ≤ f r) :
    ∀ Y ∈ PreparedTame w, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ f : ℕ → ℝ,
        Summable f ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
          ‖stagedCumulantTest w g j U r (fun _ => X + z • Y)‖ ≤ f r := by
  intro Y hY
  obtain ⟨ρ, hρ, hEnv⟩ := h Y hY
  refine ⟨ρ, hρ, fun U => ?_⟩
  obtain ⟨f, hf, hfBound⟩ := hEnv U
  refine ⟨f, hf, fun r z hz => ?_⟩
  have hTame : z • Y ∈ PreparedTame w := fun S hS => by
    change z * Y S = 0
    rw [hY S hS, mul_zero]
  have hEq := staged_subst_add w X (z • Y) hTame
  rw [map_smul] at hEq
  simp only [stagedCumulantTest_apply, hEq]
  simpa only [stagedCumulantTest_apply] using hfBound r z hz

private theorem stagedHigher_stepBound_of_projectedEnvelope_and_orderMass
    (w : Window) (g : ℝ) (j : ℕ) (H : ℝ) (X : PreparedCoords w)
    (hX : X ∈ PreparedTame w)
    (hv : scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates X)) ≠ 0)
    (hb : ∀ Y ∈ PreparedTame w, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ f : ℕ → ℝ,
        Summable f ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
          ‖stagedCumulantTest w g j U r (fun _ => X + z • stagedLowModeProjection w Y)‖ ≤ f r)
    (n : ℕ) (hn : 2 ≤ n) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hOrder : ∀ Y ∈ PreparedTame w, ∀ p : ℕ,
      let v (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
        ((n + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
          stagedCumulantTest w g j U (n + p) (Fin.append (fun _ : Fin n => Y) (fun _ : Fin p => X))
      stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedStepDivision w g j v)) ≤
        ENNReal.ofReal ((C * (stagedSeminormOf w H j Y)^n) * ((p+n).choose n * a^p)))
    (y : Fin n → PreparedCoords w) (hy : ∀ i, y i ∈ PreparedTame w) :
    stagedSeminormOf w H (j+1) (iteratedFDeriv ℂ n (packet9PreparedStep w g j) X y) ≤
      (C / (1 - 1/2)^(n+1) * (n : ℝ)^n / n.factorial) *
        ∏ i, stagedSeminormOf w H j (y i) := by
  refine packet9PreparedStep_higher_bound_of_orderMass w g j H X hX hv
    (stagedHigher_envelope_of_projectedDirections w g j X hb) n hn hC
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num) ?_ y hy
  intro Y hY p
  refine (hOrder Y hY p).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' p) (Nat.cast_nonneg _))
    (mul_nonneg hC (pow_nonneg (apply_nonneg _ _) _))

/-- The selected ordinary cap supplies the higher-step clause. The cap
threshold and the derivative constants precede the chart and the windows. -/
theorem packet9StagedHigherStepEstimates_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (u : ℝ) {m : ℕ}
        (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H κ t : ℝ),
        let D := packet7C3SelectedChart P i
        packet7InitialRadius D / 2 ≤ 1 → 20 * Real.sqrt stagedWordConst ≤ H →
        0 ≤ κ → 0 ≤ t → t ≤ t₀ →
        (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop, StagedStepGuards ⟨D,L,h,M⟩ u) →
        Packet9JointStopGuards D u J → Packet9JointStopVacua D u J →
        Packet9JointStopTerminalVacuum D u J → Packet9StagedOrdinaryCap D u J H κ t →
        Packet9StagedHigherStepEstimates D u J H c := by
  obtain ⟨A, F, hA, hF, hOrder⟩ := stagedHigherOrder_outgoing_le_of_ordinaryCap P
  obtain ⟨δ, hδ, hCluster⟩ := packet9StagedClusterBound_holds P
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  let C (n : ℕ) : ℝ := (n.factorial : ℝ) * (A*F)^(n-1)
  let c (n : ℕ) : ℝ := C n / (1 - 1/2)^ (n+1) * (n : ℝ)^n / n.factorial
  have hC (n : ℕ) : 0 ≤ C n := by unfold C; positivity
  refine ⟨min δ (2*A)⁻¹, lt_min hδ (by positivity), c, ?_, ?_⟩
  · intro n
    dsimp only [c]
    exact div_nonneg (mul_nonneg (div_nonneg (hC n) (pow_nonneg (by norm_num) _))
      (pow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
  intro i u m J H κ t D hD hH hκ ht ht₀ hGuard hReg hVac hTerm hCap
  have htδ : t ≤ δ := ht₀.trans (min_le_left _ _)
  have hAt : A*t ≤ 1/2 := by
    have htA : t ≤ 1 / (2*A) := by
      rw [one_div]
      exact ht₀.trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 2*A)).mp htA
    nlinarith
  filter_upwards [hGuard, hReg, hVac, hTerm, hCap] with L hgL hrL hvL htL hcL hL
  filter_upwards [hgL hL, hrL hL, hvL hL, htL hL, hcL hL] with M hg hr hv hterm hcap
  intro w j hj n hn y hy
  let J' := packet9BareProfileFourier J (packet9InitialDensity D u)
  let X := packet9PreparedShellCoordinates w u J' j 0
  as_aux_lemma =>
    have hregular : Packet9TelescopeRegularity w u J' (jointStop w) :=
      ⟨hv, hr.1, hr.2, hterm⟩
    have hScalar : (fun a => packet9PreparedShellCoordinates w u J' j a ∅) =ᶠ[𝓝 0]
        (fun _ => 0) :=
      packet9PreparedShellCoordinates_scalar_eventually_zero w u J j hj.le hregular
    have hXzero : X ∅ = 0 := hScalar.eq_of_nhds
    have hX : X ∈ PreparedTame w := fun S hh => by
      rcases hh with rfl | hOdd
      · exact hXzero
      · exact packet9PreparedShellCoordinates_odd w u J' j 0 S hOdd
    have hvac := stagedBaseVacuum_ne_zero w u J' j hj (hv (j + 1) hj)
    have hSide := staged_side_ge_one_before_stop w hD j hj
    obtain ⟨hz, hz'⟩ := hg j hj
    have hZ := stagedStepZ_norm_le w u j hz'
    have hcapj := hcap j hj
    have hTest := hCluster i u j L hL M J' H κ t hz hz' hSide hH hκ ht htδ
      hvac hcapj hXzero (PreparedTame w) (fun _ hY => hY)
    have hOrderAt := hOrder i u j L hL M hz hSide hZ H κ t hH hκ ht
    exact stagedHigher_stepBound_of_projectedEnvelope_and_orderMass w u j H X hX hvac hTest
      n hn (hC n) (mul_nonneg hA₀.le ht) hAt
      (fun Y hY p => hOrderAt X Y hY hcapj n p hn) y hy

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
