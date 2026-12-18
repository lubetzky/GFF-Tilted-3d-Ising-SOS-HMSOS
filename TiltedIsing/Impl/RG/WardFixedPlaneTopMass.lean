-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryGrowingHorizon
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWeightedInput
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- A bound on the signed UV order differences in the native field units
supplies the initial defect consumed by the growing-horizon comparison. -/
theorem wardFixedPlane_topMass_of_signedOrderDifferences
    (T κ ρ J w₀ L : ℝ) [Fact (0 < T)] (g z γ : ℂ)
    (U V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K Kplane : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let base := nativePositionOrdinaryTrackSeedLabels
    let u : NativePositionWords base.2 :=
      Fin.cases (nativeCenteredZeroMeasure z γ U K) (fun _ l => PEmpty.elim l)
    let v : NativePositionWords base.2 :=
      Fin.cases (nativeCenteredZeroMeasure z γ V Kplane) (fun _ l => PEmpty.elim l)
    let M (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U f hf β (r+1)-V f hf β (r+1)).variation)
      else 0
    (∑' f : ℕ, ENNReal.ofReal (ρ^f) * M f) +
      ENNReal.ofReal (ρ^2) * (‖(1+z)⁻¹‖ₑ *
        ∑ w, (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(K w - Kplane w).variation)) ≤
      ENNReal.ofReal (J*‖g‖*Real.exp (-w₀*Real.sqrt L)) →
    nativeJetFamilyMassAt (base.2.degree 0) T κ ρ 1 1 (base.2.directions 0) (u 0-v 0) ≤
      ENNReal.ofReal (J*‖g‖*Real.exp (-w₀*Real.sqrt L)) := by
  intro base u v M hMass
  let A f hf β r := U f hf β r - V f hf β r
  let B w := K w - Kplane w
  have hDiff (l : NativeCenteredZeroIndex) :
      u 0 l - v 0 l = nativeCenteredZeroMeasure z γ A B l := by
    change nativeCenteredZeroMeasure z γ U K l - nativeCenteredZeroMeasure z γ V Kplane l = _
    cases l <;> simp only [nativeCenteredZeroMeasure, A, B, smul_sub] <;> rfl
  have hT : 0 < (1 : ℝ)*T := by simpa only [one_mul] using (Fact.out : 0 < T)
  have h := nativeCenteredZeroMeasure_steinerMass_le T κ z γ A B ρ
  refine le_trans ?_ (h.trans hMass)
  simp only [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass, nativeJetMass,
    Real.sqrt_one, one_pow, mul_one, one_pow, div_one, one_smul]
  simp only [one_mul]
  refine le_of_eq (tsum_congr fun l => ?_)
  exact congrArg (fun μ => ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
    ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) (hDiff l)

end TiltedIsing.Impl.RG.Weak51.WardMerger
