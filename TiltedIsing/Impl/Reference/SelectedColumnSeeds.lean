-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVUniformColumnSeed
public import TiltedIsing.Impl.Reference.NativeColumnSeedLabels
public import TiltedIsing.Impl.Reference.NativeInitialTransport
import TiltedIsing.Impl.Reference.NativeColumnSymmetry
import Mathlib.Tactic

/-! # Uniform finite-period seed data for the native columns -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The initial column's rotation eigenvalue holds on one coupling disc
after a period threshold chosen before the coupling. -/
theorem selectedInitialIterate_quarterTurn_uniform
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i,
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
        ∀ (hL : 0 < L), 1 ≤ (packet7InitialRadius D/2)*L → ∀ j,
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (nativeInitialIterate D g w L j) =
          (Complex.I * ((w : ℤ) : ℂ)) • nativeInitialIterate D g w L j := by
  obtain ⟨dT, hdT, hTurn⟩ := selectedNativeReceivingTransfer_quarterTurn P
  obtain ⟨dU, hdU, hUV⟩ := selectedNativeUVSource_readout_analyticOnNhd_on_disc P
  refine ⟨min dT dU, lt_min hdT hdU, ?_⟩
  intro i D
  filter_upwards [hUV i] with L hL
  intro g hg w hPos hSide j
  obtain ⟨H, hH⟩ := (hL w).1 g (ball_subset_ball (min_le_right ..) hg)
  let Φ := (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hPos).toLinearMap
  let μ := Complex.I * ((w : ℤ) : ℂ)
  have hT : ∀ k x, Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) :=
    fun k x => hTurn i g ((mem_ball_zero_iff.mp hg).trans_le (min_le_left ..)) L hPos hSide k x
  have hUnit (k : ℕ) : Φ (nativeSourceUnit D g w L k) = μ • nativeSourceUnit D g w L k :=
    quarterTurn_sourceUnit D g w hPos k
  have hR : ∀ k x, Φ x = μ • x → Φ (nativeReceivingRemainder D g w L k x) =
      μ • nativeReceivingRemainder D g w L k x :=
    fun k x hx => trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ μ hT hUnit k hx
  exact sourceRemainderEvolution_eigen (nativeReceivingRemainder D g w L) Φ μ hR 0 j
    (quarterTurn_initialInput_of_uvInteractionLimit D g w hPos hH)

/-- Restricting the spatial exponent preserves a torus word mass bound. -/
theorem nativeJetFamilyMass_le_of_spatial_le
    {I : Type*} {m : ℕ} (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (T : ℝ) {κ κ' : ℝ} (hκ : κ ≤ κ') (ρ s r : ℝ) [Fact (0 < r*T)]
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (A : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMass f T κ ρ s r dirs A ≤ nativeJetFamilyMass f T κ' ρ s r dirs A := by
  unfold nativeJetFamilyMass
  apply ENNReal.tsum_le_tsum
  intro l
  let := hSlots l
  unfold nativeJetMass
  apply mul_le_mul' le_rfl
  exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (r*T) hκ (r • x)

/-- The uniform UV seed written on the same labels as the initial column
entering the receiving induction. -/
theorem selectedNativeInitialInput_labelledSeed_uniform
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ i,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := c/2*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let labels := nativeInitialColumnLabels (decide (w = 1))
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ U : ∀ l, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ,
        (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
          HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
            (labels.colors 1 l) (labels.directions 1 l) (U l))) (read (nativeInitialInput D g w L))) ∧
        nativeJetFamilyMass (labels.degree 1) T κ ρ 1 1 (labels.directions 1) U
          ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨κ, d, C, hκ, hd, hC, hU⟩ := selectedNativeUVCalibratedColumnSeed_uniform P ρ hρ
  refine ⟨κ, d, C, hκ, hd, hC, ?_⟩
  intro i D c
  filter_upwards [hU i] with L hL
  intro g hg w T a labels _ _
  obtain ⟨u, γ, hRead, hMass⟩ := hL g hg w
  let U := nativeInitialColumnWords (decide (w = 1)) u γ
  refine ⟨U, fun read => ?_, ?_⟩
  · refine (hRead read).congr_fun ?_
    intro l
    cases l <;> rfl
  · let mass (l : NativeUVMarkedIndex ⊕ Unit) :=
      nativeJetMass (T : ℝ) κ ρ 1 1 (labels.directions 1 l) (U l)
    change (∑' l, mass l) ≤ ENNReal.ofReal (C * ‖g‖)
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      tsum_eq_single ()]
    · exact hMass
    · exact fun v hv => (hv (Subsingleton.elim v ())).elim

end TiltedIsing.Impl.Reference.Packet7R1
