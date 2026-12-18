-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardScalarTupleIntegral
public import TiltedIsing.Impl.RG.WardAbsoluteScalarTuple
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

private theorem scalarHistory_pair_eq_mass_of_degree_zero
    {r q t : ℕ} {f src : Fin (r+1) → ℕ} (ht : t = 0) (hf : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (hRoot : 0 < src 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D/2*L
    let keep := fun _ : Fin 1 => (⟨0,⟨0,hRoot⟩⟩ : Σ i, Fin (src i))
    let e (l : Fin t) : GeneratorSpace t := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator t)
    let V (i : Fin (r+1)) := if i = 0 then U i else referenceUV_restoreCoefficient T (U i)
    (∫ᵛ y, nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val pick χ ψ dirs
      keep (.inr 0) (fun _ => 1) y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      (nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
        A pick H 0 χ ψ dirs keep (.inr 0) U 1) Set.univ := by
  subst t
  have he : (fun l : Fin 0 => Pi.single (nativeCenteredRetainedGenerator l) (1 : ℂ)) =
      (Fin.elim0 : Fin 0 → GeneratorSpace 0) := funext fun l => l.elim0
  have hu : Finset.univ.image (@nativeCenteredRetainedGenerator 0) = ∅ := by
    rw [Finset.univ_eq_empty, Finset.image_empty]
  dsimp only
  rw [he, hu]
  exact wardScalarHistory_pair_eq_mass hf D g j L hL A pick χ ψ dirs H hRoot U

/-- The signed scalar of each positive ordinary order obeys the rooted
geometric bound. This retains the actual ordinary Haar restoration and
uses the native covariance before taking the absolute value. -/
theorem selectedWardScalarCumulantTuple_geometricMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 0 < L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {r : ℕ} {f src : Fin (r+1) → ℕ} (_hr : 0 < r) (hRoot : 0 < src 0)
          (hf : ∀ l, Even (f l)) (β : ∀ i, Fin (f i) → Bool × Bool)
          (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (a : ℝ),
          4*Real.sqrt Γ ≤ a →
          let V i := if i = 0 then U i else referenceUV_restoreCoefficient T (U i)
          let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
          let X i := rootedJetWord D L (β i) (dirs i) (V i)
          let factor := (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)
          let w (i : Fin (r+1)) := ‖inputScale i^(f i/2)‖ₑ *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
          ‖factor * scalarPart (phiEmbed (gaussianCovarianceJointCumulant C
            (fun i => splitAlg (substitute (X i)))))‖ₑ ≤ ENNReal.ofReal θ^r *
            ((ENNReal.ofReal (a^(f 0) * (Real.sqrt R)^(f 0) * R^(ordinaryJetOrder (dirs 0))) * w 0) *
              ∏ i : Fin r, ENNReal.ofReal (a^(f i.succ) * (Real.sqrt R)^(f i.succ) *
                R^(ordinaryJetOrder (dirs i.succ)) / R^2) * w i.succ) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ, hHist⟩ := selectedWardAbsoluteScalarTuple_geometricMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ₀ hκcap r f src hr hRoot hf β dirs hDirs U _ inputScale a ha
    V C X factor w
  let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β k
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · let q := firstTreeRoleCount role .fastBlack
    let t := firstTreeRoleCount role .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    let pick := centeredProjectedWickSlot β k hb
    let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
    let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
    let keep := fun _ : Fin 1 => (⟨0,⟨0,hRoot⟩⟩ : Σ i, Fin (src i))
    have hk : referenceUV_hasUniquePlacementLabels k := fun l => l.elim0
    have ht : t = 0 := by
      simpa only [Fintype.card_fin] using
        Fintype.card_congr (nativeCenteredExternalLabels β k hk)
    have hRead := wardScalarCumulantTuple_eq_historyIntegrals_of_balanced D g j L hL hf β dirs hRoot U hb
    let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let row (H : Hist) := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
      A pick H 0 χ ψ dirs keep (.inr 0) U factor
    let row₁ (H : Hist) := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
      A pick H 0 χ ψ dirs keep (.inr 0) U 1
    have hEq : scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun l => splitAlg
        (substitute (X l))))) = ∑ H : Hist, row₁ H Set.univ :=
      hRead.trans (Finset.sum_congr rfl fun H _ =>
        scalarHistory_pair_eq_mass_of_degree_zero ht hf D g j L hL A pick χ ψ dirs H hRoot U)
    rw [hEq, Finset.mul_sum]
    have hFactor (H : Hist) : factor * row₁ H Set.univ = row H Set.univ := by
      have h := nativePositionPlacedHistoryRow_factor (wardAbsoluteShellGeometry D g j L)
        A pick H 0 χ ψ dirs keep (.inr 0) U factor
      change row H = factor • row₁ H at h
      rw [h, smul_apply, smul_eq_mul]
    simp_rw [hFactor]
    refine (enorm_sum_le _ _).trans ?_
    have h := hHist i g j hz L hL κ hκ₀ hκcap hr ht hRoot A pick χ ψ dirs hDirs rfl rfl U inputScale a ha
    dsimp only at h
    rw [tsum_fintype] at h
    exact h
  · let c := packet7InitialRadius D
    let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let Q (y : Y) i := ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => nativeOrdinaryOccurrenceJet c L T amp (β i l) (dir i l) (y i (.inl l)))
    haveI (l : Fin (r+1)) : IsFiniteMeasure (V l).variation := by
      by_cases hl : l = 0
      · simpa only [V, hl, ite_true] using (inferInstance : IsFiniteMeasure (U l).variation)
      · simpa only [V, hl, ite_false] using
          isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U l))
    have hPair := rootedJetWord_cumulant_eq_integral D L β dirs V C scalarPart
    have hZero (y : Y) :
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
          splitAlg (substitute (Q y i))))) = 0 := by
      rw [wardScalarCumulant_eq_emptyPlacement D g j L hf β dirs y]
      let xy (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
        Sum.elim (fun l => y i (.inl l)) Fin.elim0
      have h := nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T amp C β k dir
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c L)) xy hb
      simp only [nativeOrdinaryPlacedJetWord, k, Option.elim_none, xy, Sum.elim_inl] at h
      rw [h, map_zero, map_zero]
    change scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute (X i))))) =
      ∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
        splitAlg (substitute (Q y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] at hPair
    rw [hPair]
    simp only [hZero, VectorMeasure.integral_zero, mul_zero, enorm_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.WardMerger
