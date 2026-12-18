-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnSeedLabels
public import TiltedIsing.Impl.Reference.NativeInitialTransport
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import Mathlib.Tactic

/-! # The selected signed initial column as an incoming family -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The calibrated UV seed supplies finite plane mass, convergence in the
incoming weight, and signed reads of the actual initial remainder. The
comparison continues to hold at any smaller working spatial exponent. -/
theorem selectedNativeInitialColumn_base
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ k₀ d A : ℝ, 0 < k₀ ∧ 0 < d ∧ 0 < A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), g ∈ ball (0 : ℂ) d →
      ∀ (w : ℤˣ) (κ : ℝ), κ ≤ k₀ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let labels := nativeInitialColumnLabels (decide (w = 1))
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeUVMarkedIndex ⊕ Unit,
          VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeUVMarkedIndex ⊕ Unit, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ),
        nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) V < ⊤ ∧
        Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ 1 1 (labels.directions 1)
          (U L - V)) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < T L)],
          nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ 1 1 (labels.directions 1) (U L) ≤
            ENNReal.ofReal (A*‖g‖) ∧
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
            HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
              (labels.colors 1 l) (labels.directions 1 l) (U L l)))
              (read (nativeInitialInput D g w L)) := by
  obtain ⟨κT, κP, d, A, hκT, hκP, hd, hA, hBase⟩ :=
    selectedNativeUVCalibratedColumn_planeSeed P ρ hρ
  refine ⟨min κT κP, d, A, lt_min hκT hκP, hd, hA, ?_⟩
  intro i g hg w κ hκ D c T labels a
  obtain ⟨u, v, γ, γP, hγ, hV, hCmp, hU⟩ := hBase i g hg w
  let χ := decide (w = 1)
  let U (L : ℝ) := nativeInitialColumnWords χ (u L) (γ L)
  let V := nativeInitialColumnWords χ v γP
  have hκP' := hκ.trans (min_le_right κT κP)
  have hκT' := hκ.trans (min_le_left κT κP)
  have hT : ∀ᶠ L in atTop, 0 < T L :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hL => mul_pos (half_pos (packet7InitialRadius_pos D)) hL
  let slots (l : NativeUVMarkedIndex ⊕ Unit) :
      Nonempty (Fin (labels.degree 1 l) ⊕ Fin 1) := ⟨.inr 0⟩
  refine ⟨U, V, ?_, ?_, ?_⟩
  · refine (nativeJetPlaneFamilyMass_mono_spatial (labels.degree 1) slots
      (hκP'.trans (by linarith only [hκP] : κP ≤ 2*κP)) ρ 1 1 (labels.directions 1) V).trans_lt ?_
    let p (l : NativeUVMarkedIndex ⊕ Unit) :=
      ENNReal.ofReal (ρ^(labels.degree 1 l) * (Real.sqrt 1)^(labels.degree 1 l) *
        (1 : ℝ)^(ordinaryJetOrder (labels.directions 1 l) + (1 : ℕ)) / (1 : ℝ)^2) *
        ∫⁻ x, referencePlanar_steinerWeight (2*κP) ((1 : ℝ) • x) ∂(V l).variation
    change (∑' l : NativeUVMarkedIndex ⊕ Unit, p l) < ⊤
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    apply ENNReal.add_lt_top.mpr
    constructor
    · refine lt_of_le_of_lt ?_ (hV.trans_lt ENNReal.ofReal_lt_top)
      apply ENNReal.tsum_le_tsum
      intro l
      dsimp only [p, V, nativeInitialColumnWords]
      simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
      rfl
    · rw [tsum_eq_single () (fun l h => (h (Subsingleton.elim l ())).elim)]
      simp only [p, V, nativeInitialColumnWords, VectorMeasure.variation_dirac, lintegral_smul_measure]
      have hMeas : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
          referencePlanar_steinerWeight (2*κP) ((1 : ℝ) • x)) :=
        (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
      have hDirac : (∫⁻ x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ,
          referencePlanar_steinerWeight (2*κP) ((1 : ℝ) • x) ∂Measure.dirac 0) < ⊤ := by
        rw [lintegral_dirac' _ hMeas]
        exact ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top enorm_lt_top hDirac)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (nativeInitialColumnWords_tendsto_of_uv_and_atom χ T κP ρ u v γ γP hγ hT hCmp)
      (fun _ => bot_le) (fun L => ?_)
    exact nativeJetFamilyMassAt_mono_spatial (labels.degree 1) slots
      (T L) hκP' ρ 1 1 (labels.directions 1) (U L - V)
  · filter_upwards [hU, hT] with L hL hTL
    intro _
    have hRT : 0 < (1 : ℝ) * T L := by simpa only [one_mul] using hTL
    let : Fact (0 < (1 : ℝ)*T L) := ⟨hRT⟩
    obtain ⟨hMass, hReads⟩ := hL
    constructor
    · refine (nativeJetFamilyMassAt_mono_spatial (labels.degree 1) slots (T L) hκT'
        ρ 1 1 (labels.directions 1) (U L)).trans ?_
      change nativeJetFamilyMassAt (labels.degree 1) (T L) κT ρ 1 1
        (labels.directions 1) (U L) ≤ _
      simp only [nativeJetFamilyMassAt, dite_eq_left hRT, nativeJetFamilyMass]
      let q (l : NativeUVMarkedIndex ⊕ Unit) := nativeJetMass (T L) κT ρ 1 1
        (labels.directions 1 l) (U L l)
      change (∑' l : NativeUVMarkedIndex ⊕ Unit, q l) ≤ _
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
        tsum_eq_single () (fun l h => (h (Subsingleton.elim l ())).elim)]
      exact hMass
    · intro read
      exact (hReads read).congr_fun (fun l => by cases l <;> rfl)

end TiltedIsing.Impl.Reference.Packet7R1
