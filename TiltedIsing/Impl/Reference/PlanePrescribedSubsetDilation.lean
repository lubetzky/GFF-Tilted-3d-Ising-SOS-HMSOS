-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneSubsetEngineering
public import TiltedIsing.Impl.Reference.PlanePrescribedHistoryMass
import TiltedIsing.Impl.Reference.PlaneShellDilationMoments
import TiltedIsing.Impl.Reference.PlaneCoefficientProductDilation
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import Mathlib.Tactic

/-! # Dyadic transport of weighted prescribed-ratio Wick branches -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A retained subset and all its outgoing Taylor branches align on the
two adjacent shells at equal ratio and divisor. Finite incoming Steiner
mass supplies integrability and the displacement moments of the signed
coefficient before trim. -/
theorem selectedPositionPlaneTrimmedSubsetAtRatio_half_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^(j+1))⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/4 →
      ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i)),
        (∑ i, src i = m) → ∀ (hm : m ≤ 1)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ),
          (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
          let weight (n k : ℕ) : ℝ := (Real.sqrt (1/2))^n * (1/2 : ℝ)^k / (1/2 : ℝ)^2
          let V (i : Fin (r+1)) := weight (f i) (ordinaryJetOrder (dirs i) + src i) •
            (U i).map (fun x => (1/2 : ℝ) • x)
          let G := nativePositionShellGeometryPAtRatio D j z
          let G' := nativePositionShellGeometryPAtRatio D (j+1) z
          weight K.degree (ordinaryJetOrder (K.directions dirs) + m) •
              (K.coefficient G' root dirs keepSource U inputScale orderFactor).map
                (fun x => (1/2 : ℝ) • x) =
            K.coefficient G root dirs keepSource V inputScale orderFactor ∧
          ∀ br : (K.trim dirs hm).Branch,
            weight K.degree (ordinaryJetOrder ((K.trim dirs hm).directions br) + m) •
                (K.trimmedCoefficient G' nativePositionTrimGeometryP root dirs keepSource hm U
                  inputScale orderFactor ζ br).map (fun x => (1/2 : ℝ) • x) =
              K.trimmedCoefficient G nativePositionTrimGeometryP root dirs keepSource hm V
                inputScale orderFactor ζ br := by
  classical
  obtain ⟨κ₀, hκ₀, hBound⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g z j D R hg hg' hz κ hκ hcap r m f src β K root dirs hDirs hSlots
    keepSource hsrc hm U inputScale orderFactor ζ hWin weight V G G'
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
  let U' (k : Fin (r+1)) := (U k).map (fun x => (1/2 : ℝ) • x)
  let E (k : Fin (r+1)) :
      ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ≃ᵐ ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :=
    (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
  have hR : 0 < R := by dsimp [R]; positivity
  have hRadius : ((2 : ℝ)^j)⁻¹ * (1/2) = R := by
    simp only [R, pow_succ, mul_inv_rev]
    ring
  have hWin' (k : Fin (r+1)) : (∫⁻ y, referencePlanar_steinerWeight κ
      (((2 : ℝ)^j)⁻¹ • y) ∂(U' k).variation) < ⊤ := by
    change (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
      ∂((U k).map (E k)).variation) < ⊤
    rw [(E k).measurableEmbedding.variation_map, (E k).measurableEmbedding.lintegral_map]
    change (∫⁻ y, referencePlanar_steinerWeight κ
      (((2 : ℝ)^j)⁻¹ • ((1/2 : ℝ) • y)) ∂(U k).variation) < ⊤
    simpa only [smul_smul, hRadius] using hWin k
  let (k : Fin (r+1)) : IsFiniteMeasure (U k).variation := by
    let := hSlots k
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y)).trans_lt (hWin k)
  let (k : Fin (r+1)) : IsFiniteMeasure (U' k).variation := by
    change IsFiniteMeasure ((U k).map (E k)).variation
    rw [(E k).measurableEmbedding.variation_map]
    infer_instance
  have hProduct : referenceUV_coefficientProduct U' =
      (referenceUV_coefficientProduct U).map (MeasurableEquiv.piCongrRight E) := by
    change _ = (referenceUV_coefficientProduct U).map (fun x k => (1/2 : ℝ) • x k)
    simpa only [U', one_smul, Finset.prod_const_one] using
      referenceUV_coefficientProduct_scaled_maps U (fun _ x => (1/2 : ℝ) • x)
        (fun _ => by fun_prop) (fun _ => 1)
  have hNew (H : Hist) := hBound i g (j+1) z hg' hz κ hκ hcap A K.pick rfl rfl H
    root χ ψ dirs hDirs hSlots keepSource anchor U factor hWin
  have hOld (H : Hist) := hBound i g j z hg hz κ hκ hcap A K.pick rfl rfl H
    root χ ψ dirs hDirs hSlots keepSource anchor U'
    (factor * (1/2 : ℂ)^(K.pairs +
      (∑ a, ((dirs (K.pick (.inl a)).1 (K.pick (.inl a)).2).count 0 +
        (dirs (K.pick (.inl a)).1 (K.pick (.inl a)).2).count 1)) +
      ∑ a, ((dirs (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).count 0 +
        (dirs (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).count 1))) hWin'
  have hTransport : weight K.degree (ordinaryJetOrder (K.directions dirs) + m) •
      (K.coefficient G' root dirs keepSource U inputScale orderFactor).map
        (fun x => (1/2 : ℝ) • x) = K.coefficient G root dirs keepSource V inputScale orderFactor := by
    refine K.coefficient_half_engineering root dirs keepSource U inputScale orderFactor
      hsrc D z j (hz.trans_lt (by norm_num)) ?_
    intro H
    refine ⟨(hNew H).1, (hOld H).1, (hNew H).2.1, ?_⟩
    exact hProduct ▸ (hOld H).2.1
  refine ⟨hTransport, fun br => ?_⟩
  let Wout (x : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • x)
  let row (H : Hist) := nativePositionPlacedHistoryRow G' A K.pick H root χ ψ dirs
    keepSource anchor U factor
  have hFinite : (∫⁻ x, Wout x ∂(K.coefficient G' root dirs keepSource U inputScale orderFactor).variation) < ⊤ := by
    change (∫⁻ x, Wout x ∂(∑ H : Hist, row H).variation) < ⊤
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ row Wout).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun H _ => (hNew H).2.2
  obtain ⟨hF, hLinear, hQuad⟩ := planeTrimCoordinateMoments_of_scaledSteinerMass
    (K.coefficient G' root dirs keepSource U inputScale orderFactor) K.degree_pos κ R hκ hR hFinite
  let := hF
  exact K.trimmedCoefficient_half_of_coefficient_half root dirs keepSource hm U V
    inputScale orderFactor ζ G G' br hLinear hQuad hTransport

end TiltedIsing.Impl.Reference.Packet7R1
