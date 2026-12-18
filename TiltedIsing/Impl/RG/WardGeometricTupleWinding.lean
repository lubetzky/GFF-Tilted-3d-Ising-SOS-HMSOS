-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSignedTupleWindingMass
import all TiltedIsing.Impl.Reference.PositionTorusConnectedBudget
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The area-normalized pretrim defect has a geometric price per
ordinary activity with the additional linear count of winding sites. -/
theorem selectedWardConnectedTuple_signedWinding_geometricMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ C η c κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ 0 < c ∧ 0 < κ₀ ∧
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
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ), 0 ≤ a → a + 4*Real.sqrt Γ ≤ A →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation) < ⊤) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        let W (i : Fin (r+1)) :=
          ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation
        let diff (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor -
            K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
        ENNReal.ofReal (32/R^2*R^m) *
          (∑' K, ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(diff K).variation)) ≤
          (32 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) *
            (2*(r : ℝ≥0∞)+ENNReal.ofReal C) * ‖orderFactor‖ₑ * ENNReal.ofReal θ^r *
            ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) *
              R^(ordinaryJetOrder (dirs i) + src i) / R^2) *
              (‖inputScale i^(f i/2)‖ₑ * W i) := by
  obtain ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hc, hκ₀, hTuple⟩ :=
    selectedWardConnectedTuple_signedWinding_engineeringMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, C, η, c, κ₀, by positivity, hΓ, hC, hη, hc, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap r m f src β hr root dirs hDirs
    keepSource inputScale orderFactor a A ha hReserve U _ hWin hSlots W diff
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hA : 0 ≤ A := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hReserve
  have hSrc : m = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
  let F := ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)))
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
  let price := ‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
    R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let count := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k))
  have h := hTuple i g j hz L hrL κ hκ hcap β hr root dirs hDirs keepSource inputScale orderFactor
    a A ha hReserve U hWin hSlots
  have hEngineering := positionTorusTuple_geometricWeight_le hr f (fun i => ordinaryJetOrder (dirs i)) src
    hSrc R A θ hR hA hθ.le inputScale orderFactor 1 W
  have hUnit : ENNReal.ofReal (32/R^2*R^m) =
      8*ENNReal.ofReal (4/R^2*R^m) := by
    rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hF : F = (2*(r : ℝ≥0∞)+ENNReal.ofReal C)*ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) := by
    dsimp only [F]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) hC.le,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  refine (mul_le_mul' le_rfl h).trans ?_
  calc
    ENNReal.ofReal (32/R^2*R^m) * (F * ((∏ i, W i) * price * count)) =
        F * ((∏ i, W i) * (8 * 1 * (ENNReal.ofReal (4/R^2*R^m) * (price*count)))) := by
      rw [hUnit, mul_one]
      ac_rfl
    _ ≤ F * _ := mul_le_mul' le_rfl hEngineering
    _ = _ := by rw [hF, mul_one]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
