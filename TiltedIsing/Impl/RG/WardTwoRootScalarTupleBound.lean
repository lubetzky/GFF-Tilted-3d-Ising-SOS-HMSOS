-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootScalarTuple
public import TiltedIsing.Impl.RG.WardTwoRootScalarReadout
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

/-- Bound the signed scalar of an ordinary-order tuple with two
prescribed roots. An unbalanced fully contracted tuple contributes zero. -/
theorem selectedWardTwoRootScalarCumulantTuple_geometricMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {n : ℕ} {f src : Fin (n+2) → ℕ} (keep : Fin 2 → Σ i, Fin (src i))
          (hf : ∀ i, Even (f i)) (β : ∀ i, Fin (f i) → Bool × Bool)
          (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (U : ∀ i, VectorMeasure (Slots (f i) (src i)) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (n+2) → ℂ) (a : ℝ),
          4*Real.sqrt Γ ≤ a →
          let V i := if i.val < 2 then U i else referenceUV_restoreCoefficient T (U i)
          let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
          let X i := rootedJetWord D L (β i) (dirs i) (V i)
          let factor := (n.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)
          let w (i : Fin (n+2)) := ‖inputScale i^(f i/2)‖ₑ *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
          let b (i : Fin (n+2)) := ENNReal.ofReal
            (a^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) * w i
          let e (i : Fin (n+2)) := ENNReal.ofReal
            (a^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2) * w i
          ‖factor * scalarPart (phiEmbed (gaussianCovarianceJointCumulant C
            (fun i => splitAlg (substitute (X i)))))‖ₑ ≤
            (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) * (b 0 * b 1 * ∏ i : Fin n, e i.succ.succ) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hHist⟩ := selectedWardTwoRootScalarTuple_geometricMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap n f src keep hf β dirs hDirs U _ inputScale a ha
    V C X factor w B E
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let bound := (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) *
    (B 0 * B 1 * ∏ l : Fin n, E l.succ.succ)
  let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β k
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · let q := firstTreeRoleCount role .fastBlack
    let t := firstTreeRoleCount role .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    let pick := centeredProjectedWickSlot β k hb
    let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
    let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
    have ht : t = 0 := by
      simpa only [Fintype.card_fin] using
        Fintype.card_congr (nativeCenteredExternalLabels β k (fun l => l.elim0))
    have hEstimate {t' : ℕ} (ht' : t' = 0)
        (A' : GaussianOccurrenceFamily (Fin (n+2)) (q+q+t'))
        (pick' : Fin q ⊕ (Fin q ⊕ Fin t') ≃ Σ i, Fin (f i))
        (χ' ψ' : Fin q → Bool)
        (hBlack : A'.blackVertex = fun l => (pick' (.inl l)).1)
        (hWhite : A'.whiteVertex = fun l => (pick' (.inr (.inl l))).1) :
        ‖factor * ∑ H : JetKernelOneStepWickHistories A'.blackVertex A'.whiteVertex,
          (wardTwoRootAbsoluteHistoryRow D g j L A'
            (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1)
            (Finset.univ.image (@nativeCenteredRetainedGenerator t'))
            pick' χ' ψ' dirs keep H U) Set.univ‖ₑ ≤ bound := by
      subst t'
      let Hist := JetKernelOneStepWickHistories A'.blackVertex A'.whiteVertex
      let row₀ (H : Hist) := wardTwoRootAbsoluteHistoryRow D g j L A'
        (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ pick' χ' ψ' dirs keep H U
      let row (H : Hist) := factor • row₀ H
      have he : (fun l : Fin 0 => Pi.single (nativeCenteredRetainedGenerator l) (1 : ℂ)) =
          (Fin.elim0 : Fin 0 → GeneratorSpace 0) := funext fun l => l.elim0
      have hu : Finset.univ.image (@nativeCenteredRetainedGenerator 0) = ∅ := by
        rw [show (Finset.univ : Finset (Fin 0)) = ∅ from Finset.univ_eq_empty, Finset.image_empty]
      rw [he, hu, Finset.mul_sum]
      have hFactor (H : Hist) : factor * row₀ H Set.univ = row H Set.univ := by
        change _ = (factor • row₀ H) Set.univ
        rw [smul_apply, smul_eq_mul]
      change ‖∑ H : Hist, factor * row₀ H Set.univ‖ₑ ≤ bound
      simp_rw [hFactor]
      refine (enorm_sum_le _ _).trans ?_
      have h := hHist i g j hz L hrL κ hκ hcap keep A' pick' χ' ψ' dirs hDirs hBlack hWhite U inputScale a ha
      dsimp only at h
      rw [tsum_fintype] at h
      refine le_trans ?_ h
      apply Finset.sum_le_sum
      intro H _
      exact ((row H).enorm_measure_le_variation Set.univ).trans (by
        rw [← lintegral_one]
        exact lintegral_mono fun y =>
          referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun l => R • y l))
    rw [wardTwoRootScalarCumulant_eq_historyMass_of_balanced D g j L hL hf β dirs keep U hb]
    exact hEstimate ht A pick χ ψ rfl rfl
  · let c := packet7InitialRadius D
    let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Dir : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let Y := ∀ i, Slots (f i) (src i)
    let dir (i : Fin (n+2)) (l : Fin (f i)) := (dirs i l).map Dir
    let Q (y : Y) i := ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => nativeOrdinaryOccurrenceJet c L T amp (β i l) (dir i l) (y i (.inl l)))
    haveI (l : Fin (n+2)) : IsFiniteMeasure (V l).variation := by
      by_cases hl : l.val < 2
      · simpa only [V, hl, ite_true] using (inferInstance : IsFiniteMeasure (U l).variation)
      · simpa only [V, hl, ite_false] using
          isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U l))
    have hPair := rootedJetWord_cumulant_eq_integral D L β dirs V C scalarPart
    have hZero (y : Y) :
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun l =>
          splitAlg (substitute (Q y l))))) = 0 := by
      rw [wardScalarCumulant_eq_emptyPlacement D g j L hf β dirs y]
      let xy (l : Fin (n+2)) : Slots (f l) 0 :=
        Sum.elim (fun h => y l (.inl h)) Fin.elim0
      have h := nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T amp C β k dir
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c L)) xy hb
      simp only [nativeOrdinaryPlacedJetWord, k, Option.elim_none, xy, Sum.elim_inl] at h
      rw [h, map_zero, map_zero]
    change scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun l =>
      splitAlg (substitute (X l))))) =
      ∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun l =>
        splitAlg (substitute (Q y l))))) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] at hPair
    rw [hPair]
    simp only [hZero, VectorMeasure.integral_zero, mul_zero, enorm_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.WardMerger
