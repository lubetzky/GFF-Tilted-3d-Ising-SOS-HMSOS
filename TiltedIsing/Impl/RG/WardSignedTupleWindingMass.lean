-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSignedSubsetWindingMass
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- Summing retained subsets of a connected tuple preserves the volume
tail and allows the same input-degree reserve as the absolute rows. -/
theorem selectedWardConnectedTuple_signedWinding_engineeringMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ C η c κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
        ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ), 0 ≤ a → a + 4*Real.sqrt Γ ≤ A →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let M := ∏ i, ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation) < ⊤) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        let diff (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor -
            K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
        (∑' K, ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(diff K).variation)) ≤
          ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))) *
          (M * (‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
            ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))) := by
  obtain ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hc, hκ₀, hSubset⟩ :=
    selectedWardRetainedSubset_signedWinding_engineeringMass P
  refine ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hc, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap r m f src β hr root dirs hDirs
    keepSource inputScale orderFactor a A ha hReserve U _ factor M hWin hSlots diff
  let F := ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)))
  let E := ‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
    R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let cost (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(diff K).variation
  refine (positionSubsetSum_le_of_treeBound hr B Γ a A hB.le hΓ ha hReserve cost (F*(M*E)) ?_).trans_eq
    (mul_assoc F (M*E) _)
  intro K
  have h := hSubset i g j hz L hrL κ hκ hcap K root dirs hDirs keepSource inputScale orderFactor
    a ha U hWin hSlots
  let price := ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
    ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))
  change cost K ≤ F*(M*E*price) at h
  exact h.trans_eq (mul_assoc F (M*E) price).symm

end TiltedIsing.Impl.RG.Weak51.WardMerger
