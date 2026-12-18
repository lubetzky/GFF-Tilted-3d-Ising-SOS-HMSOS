-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedKineticHistoryLimit
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWord
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Signed plane limit of one ordinary incoming tuple -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- All placements and contraction histories of one actual incoming tuple
have a signed kinetic limit on the same native receiving covariance. -/
theorem tendsto_nativeOrdinaryKineticWord_of_variation_and_mass
    {n : ℕ} {f : Fin (n+1) → ℕ} (hPos : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0))
    (B : Fin (n+1) → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hMass : ∀ᶠ L : ℝ in atTop,
      ∀ (hT : 0 < (packet7InitialRadius D/2)*L),
      letI : Fact (0 < (packet7InitialRadius D/2)*L) := ⟨hT⟩
      ∀ i,
      (∫⁻ x, referenceUV_torusSteinerWeight ((packet7InitialRadius D/2)*L) 0 x
        ∂(U L i).variation) ≤ ENNReal.ofReal (B i)) :
    ∃ v, Tendsto (fun L : ℝ =>
      if hT : 0 < (packet7InitialRadius D/2)*L then
        letI : Fact (0 < (packet7InitialRadius D/2)*L) := ⟨hT⟩
        nativeOrdinaryKineticWord D g L j β (U L)
      else 0) atTop (𝓝 v) := by
  classical
  let T (L : ℝ) := (packet7InitialRadius D/2)*L
  let K := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let Placement (k : K) (L : ℝ) :=
    if hT : 0 < T L then
      letI : Fact (0 < T L) := ⟨hT⟩
      nativeOrdinaryKineticPlacement D g L j β k.val k.property (U L)
    else 0
  have hPlace (k : K) : ∃ v, Tendsto (Placement k) atTop (𝓝 v) := by
    by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastBlack
    · let role := referenceUV_torusPlacedRole β k.val
      let m := firstTreeRoleCount role .fastBlack
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let p := nativeCenteredPlacementSlots β k.val k.property hb
      let χ (l : Fin m) := (β (p (.inl l)).1 (p (.inl l)).2).1
      let ψ (l : Fin m) := (β (p (.inr (.inl l))).1 (p (.inr (.inl l))).2).1
      let α (l : Fin 2) := β (p (.inr (.inr l))).1 (p (.inr (.inr l))).2
      let e := (nativeCenteredExteriorPair_uniformSign (nativeCenteredExternalLabels β k.val k.property)).choose
      let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
      let coeff (H : Hist) := if α 0 = (true,true) ∧ α 1 = (true,false) then
        (e : ℂ) * (A.wickSign * (contractionHistorySign H.2.val : ℂ)) else 0
      let F (H : Hist) (L : ℝ) :=
        if hT : 0 < T L then
          letI : Fact (0 < T L) := ⟨hT⟩
          ∫ᵛ y, nativeOrdinaryKineticHistoryTest D g L j H.1.val H.2.val p χ ψ α y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
              (fun i => referenceUV_restoreCoefficient (T L) (U L i))]
        else 0
      have hlim (H : Hist) : ∃ v, Tendsto (F H) atTop (𝓝 v) :=
        tendsto_nativeOrdinaryKineticHistory_pair_of_variation_and_mass hEven hPos D g j hz
          p χ ψ α H 0 U V hU B hB hMass
      choose v hv using hlim
      refine ⟨_, (tendsto_finsetSum Finset.univ fun H _ => (hv H).const_mul (coeff H)).congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hL hmode
      have hT : 0 < T L := mul_pos (half_pos (packet7Radius_pos D)) hL
      letI : Fact (0 < T L) := ⟨hT⟩
      simp only [Placement, F, dite_eq_left hT]
      rw [(nativeOrdinaryKineticPlacement_eq_histories D g hL j hmode β k.val k.property hb (U L)).2]
      dsimp only [coeff, α, p, e, χ, ψ, role, A, m]
      split_ifs <;> simp [T] <;>
        exact Finset.sum_congr rfl (fun H _ => rfl)
    · refine ⟨0, tendsto_const_nhds.congr fun L => ?_⟩
      simp only [Placement]
      split_ifs with ht
      · simp [nativeOrdinaryKineticPlacement, nativeOrdinaryRetainedPair, hb]
      · rfl
  choose v hv using hPlace
  refine ⟨∑ k : K, v k, (tendsto_finsetSum Finset.univ fun k _ => hv k).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hL hMode
  have hT : 0 < T L := mul_pos (half_pos (packet7Radius_pos D)) hL
  letI : Fact (0 < T L) := ⟨hT⟩
  have hPeriod : 0 < (packet7InitialRadius D/2)*L := hT
  simp only [Placement, dite_eq_left hT, dite_eq_left hPeriod]
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (T L) (U L i))
  have hInt (k : K) : μ.Integrable (fun y =>
      nativeKineticTestTwo (packet7InitialRadius D) L
        (nativeOrdinaryRetainedPair D g L j β k.val k.property y)) := by
    by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastBlack
    · exact (nativeOrdinaryKineticPlacement_eq_histories D g hL j hMode β k.val k.property hb (U L)).1
    · simp [nativeOrdinaryRetainedPair, hb]
  unfold nativeOrdinaryKineticWord nativeOrdinaryKineticPlacement
  dsimp only
  simp_rw [nativeOrdinaryKineticCumulant_eq_histories D g L j β hEven]
  exact (VectorMeasure.integral_finsetSum Finset.univ (fun k _ => hInt k)).symm

end TiltedIsing.Impl.Reference.Packet7R1
