-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedKineticInput
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredZeroVacuum
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
import Mathlib.Tactic

/-! # The degree-weighted signed ordinary input on the plane at shell zero -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A weighted bound on the finite coefficients transfers along the same
width-scaled sequence of periods as the signed variation limit. -/
theorem receivingPlane_steinerMass_le_of_tendsto {I : Type*} [Fintype I] [Nonempty I]
    {t κ : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ)
    (U : ℝ → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hV : Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0))
    (a B : ℝ≥0∞) (ha : a ≠ ⊤)
    (hB : ∀ (L : ℝ) (hL : 1 ≤ t*L),
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      a * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L).variation) ≤ B) :
    a * (∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation) ≤ B := by
  let side (k : ℕ) := referencePlanar_side k / t
  have hside : Tendsto side atTop atTop :=
    referencePlanar_side_tendsto.atTop_div_const ht
  have hdist : Tendsto (fun k => (V - U (side k)).variation univ) atTop (𝓝 0) := by
    refine (hV.comp hside).congr fun k => ?_
    exact VectorMeasure.etvDist_comm (U (side k)) V
  let W := referencePlanar_steinerWeight (I := I) κ
  let E (R : ℕ) := univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (R : ℝ))
  have hE : ∀ R, MeasurableSet (E R) :=
    fun _ => MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hmono : Monotone E := fun _ _ h => Set.pi_mono fun _ _ =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  have hcover : ⋃ R, E R = univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, ‖y i‖)
    refine ⟨R, fun i _ => mem_closedBall_zero_iff.mpr ?_⟩
    exact (Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ i)).trans hR
  have hw := referencePlanar_steinerWeight_measurable (I := I) κ
  rw [← lintegral_const_mul _ hw]
  refine referencePlanar_lintegral_variation_le_of_tendsto (fun k => U (side k)) V
    hdist (fun x => a * W x) (measurable_const.mul hw)
    (fun k x => a * referencePlanar_torusSteinerWeight k κ x) E hE hmono hcover ?_ ?_ B ?_
  · intro R
    obtain ⟨K, hK, hbound⟩ := referencePlanar_steinerWeight_bdd (I := I) κ R
    exact ⟨a*K, ENNReal.mul_ne_top ha hK, fun y hy => mul_le_mul' le_rfl (hbound y hy)⟩
  · intro R
    filter_upwards [referencePlanar_steinerWeight_eventually_le (I := I) κ hκ R] with k hk y hy
    exact mul_le_mul' le_rfl (hk y hy)
  · refine Eventually.of_forall fun k => ?_
    have hk : t * side k = referencePlanar_side k := by dsimp only [side]; field_simp
    have hl : 1 ≤ t * side k := by
      rw [hk]
      change 1 ≤ (k : ℝ) + 1
      linarith [(show 0 ≤ (k : ℝ) from Nat.cast_nonneg k)]
    -- Use the measurable torus weight on this particular side.
    have hmeas : Measurable (referencePlanar_torusSteinerWeight (I := I) k κ) := by
      let positive : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      exact referenceUV_torusSteinerWeight_measurable _ _
    rw [lintegral_const_mul _ hmeas]
    simpa only [referencePlanar_torusSteinerWeight, hk] using hB (side k) hl

/-- The ordinary positive-field input after the shell-zero kinetic
subtraction and one division has a linear degree-weighted plane budget.
The limiting measures are for the same signed words that reconstruct
the finite input coordinates (the proof of Proposition 5.31 [`prop:source-flow-bound`]; §5.7.1 [`sec:sharp-source-flow`]). -/
theorem selectedCenteredZero_planeInputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ L₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 0 ≠ 0 ∧
      (∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      (∀ L > 0, 1 ≤ t*L → ((0 : ℤ),(0 : ℤ)) ∈ irModes c L →
        nativeReceivingVacuum D g L 0 ≠ 0) ∧
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let J := rescaleEven (1+z)⁻¹
            (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
              nativeCenteredKinetic Q c L 0 z)
          let B l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (U L l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (B l)) ((basis _).coord u J))) ∧
        (∀ (L : ℝ) (hSide : 1 ≤ t*L),
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L l).variation)) ≤
              ENNReal.ofReal (C*‖g‖)) ∧
        (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation)) ≤ ENNReal.ofReal (C*‖g‖) := by
  classical
  obtain ⟨d,C,κ,hd,hC,hκ,H⟩ := selectedCenteredZeroInput_weightedMeasureLimit P ρ hρ
  obtain ⟨dz, _, hdz, _, Hz⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨dv, _, _, hdv, _, _, Hv⟩ := selectedCenteredZeroLog_vacuum_summable P
  obtain ⟨du, hdu, L₀, Hu⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  let d' := min (min d dz) (min dv du)
  refine ⟨d',6*C,κ,L₀,lt_min (lt_min hd hdz) (lt_min hdv hdu),by positivity,hκ,?_⟩
  intro i g hg D Q c t z a
  have hgd := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgz := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hgv := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hgu := hg.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(Hz i g hgz).2.1,(Hz i g hgz).2.2,Hu i g hgu,?_,?_⟩
  · intro L hL hSide hn
    have hv := (Hv i g 1 hgv hL 0 0 hSide hn (by simp)).2.2
    simpa only [nativeReceivingVacuum, nativeCenteredOrdinaryWeight, zero_mul, add_zero, mul_one] using hv
  obtain ⟨U,V,hU,hV,hlim,hreconstruct,henvelope⟩ := H i g hgd
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  let E (l : NativeCenteredZeroIndex) := match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  have htotal : (∑' l, ENNReal.ofReal (C*‖g‖) * E l) ≤ ENNReal.ofReal (6*C*‖g‖) := by
    refine (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_eq ?_
    rw [← show ENNReal.ofReal (6 : ℝ) = 6 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨U,V,hU,hV,hlim,fun L hL hSide => (hreconstruct L hL hSide).2,?_,?_⟩
  · intro L hSide
    exact (ENNReal.tsum_le_tsum (henvelope L hSide)).trans htotal
  have hle (l : NativeCenteredZeroIndex) : ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation) ≤
        ENNReal.ofReal (C*‖g‖) * E l := by
    have : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) := by
      have hh : 0 < nativeCenteredZeroDegree l := by
        cases l with
        | inl k => exact zero_lt_two.trans_le k.1.property.1
        | inr w => exact Nat.zero_lt_succ 1
      exact ⟨.inl ⟨0,hh⟩⟩
    exact receivingPlane_steinerMass_le_of_tendsto ht hκ.le (fun L => U L l) (V l) (hlim l)
      _ _ ENNReal.ofReal_ne_top (fun L hL => henvelope L hL l)
  exact (ENNReal.tsum_le_tsum hle).trans htotal

end TiltedIsing.Impl.Reference.Packet7R1
