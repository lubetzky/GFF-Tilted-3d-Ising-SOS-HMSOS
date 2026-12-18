-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootSubsetMass
public import TiltedIsing.Impl.RG.WardRootedCarryMass
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 GMT20Parameters Packet7R1

/-- The two-root rows satisfy the assigned-tree reserve in absolute
engineering mass, including the zeroth ordinary order. The outgoing
Steiner weight uses the next shell scale. -/
theorem selectedWardTwoRootConnectedTuple_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 1000*B ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {n m : ℕ} {f src : Fin (n+2) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (n+2) → ℂ) (ρ A : ℝ), 0 ≤ ρ →
        ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let factor := (n.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let row (K : NativePositionRetainedSubset f β) :=
          wardTwoRootSubsetCoefficient D g j L K dirs keepSource U inputScale
        (∀ K, IsFiniteMeasure (row K).variation) ∧
          (∑' K, rootedJetMass T κ ρ (R/2) (K.directions dirs) (row K)) ≤
          ((∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation) *
            ENNReal.ofReal (R^2)) *
          (‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*(n+1)))) *
          ENNReal.ofReal ((n.factorial : ℝ) / 4^((n+1)+1) * (B/Γ)^(n+1) * A^(∑ k, f k)) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hΓB, hκ₀, hEach⟩ := selectedWardTwoRootSubset_engineeringMass P
  refine ⟨B, Γ, κ₀, hB, hΓ, hΓB, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ _ κ hκ hcap n m f src β dirs hDirs
    keepSource inputScale ρ A hρ hRes U _ factor row
  let a := ρ * Real.sqrt (1/2)
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hT : 0 < T := Fact.out
  have hR : 0 < R := by dsimp only [R]; positivity
  have hScale : ρ * Real.sqrt (R/2) = a*Real.sqrt R := by
    rw [show R/2 = (1/2)*R by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact (mul_assoc _ _ _).symm
  let w (K : NativePositionRetainedSubset f β) :=
    rootedJetMass T κ ρ (R/2) (K.directions dirs) (row K)
  let common :=
    ((∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation) *
      ENNReal.ofReal (R^2)) *
      (‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
        R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*(n+1))))
  have hBound (K : NativePositionRetainedSubset f β) := hEach i g j hz L hrL κ hκ hcap K
    dirs hDirs keepSource inputScale a ha U
  refine ⟨fun K => (hBound K).1, positionSubsetSum_le_of_treeBound (Nat.succ_pos n) B Γ a A hB.le hΓ ha hRes w common ?_⟩
  intro K
  refine le_trans ?_ (hBound K).2
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨.inl ⟨0, K.degree_pos⟩⟩
  unfold w rootedJetMass
  rw [hScale]
  apply mul_le_mul'
  · apply ENNReal.ofReal_le_ofReal
    gcongr
    linarith
  · exact lintegral_mono fun y =>
      referencePlanar_scaledTorusSteinerWeight_mono T (R/2) R κ hT
        (half_pos hR) hR (by linarith) hκ y

end TiltedIsing.Impl.RG.Weak51.WardMerger
