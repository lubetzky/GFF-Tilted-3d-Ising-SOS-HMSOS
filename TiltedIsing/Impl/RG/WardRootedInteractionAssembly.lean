-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInteractionResummation
public import TiltedIsing.Impl.RG.WardRootedCoordinateMass
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import Mathlib.Tactic

public section

open MeasureTheory PowerSeries
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A finite-mass family of positive-order Wick rows represents the
native interaction when its per-order reads give the marked coefficients.
The scalar coefficient summability pays for the native logarithm
resummation before its scalar is removed from the outgoing field. -/
theorem rootedWardRepresented_interaction_of_coefficients
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hT : 0 < (packet7InitialRadius D/2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x : Field D L) (a : ℝ≥0∞) (ha : a < ⊤) (hW : nativeReceivingVacuum D g L j ≠ 0)
    {I : ℕ → Type} [∀ r, Countable (I r)] (U : (Σ r, I r) → RootedWardWord) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^(j+1))⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ x)
    let S := markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j)) X J
    let Z (l : Σ r, I r) := rootedJetWord D L (U l).colors (U l).directions (U l).coefficient
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    scalarPart X = 0 →
    (∑' l, rootedJetMass T κ ρ R (U l).directions (U l).coefficient) ≤ a →
    Summable (fun r : ℕ => ‖scalarPart (coeff (r+1) S)‖) →
    (∀ (r : ℕ) (u : Finset (Fin (4*irDim c L))), u.Nonempty →
      HasSum (fun l : I r => (basis _).coord u (Q (Z ⟨r,l⟩)))
        ((basis _).coord u (Q (coeff (r+1) S)))) →
    RootedWardRepresented D L hT κ ρ (j+1) (nativeInteractionInsertion D g L j x) a := by
  intro c T R Q P X J S Z hX hMass hScalar hRows
  have hR : 0 < R := by dsimp only [R]; positivity
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let b := basis (irDim c L)
  let Q' := nativeReceivingLowModeProjection c L (j+1)
  let out := nativeInteractionInsertion D g L j x
  have hFin : (∑' l, rootedJetMass T κ ρ R (U l).directions (U l).coefficient) < ⊤ :=
    hMass.trans_lt ha
  have hSumm (u : Finset (Fin (4*irDim c L))) : Summable (fun l => b.coord u (Q (Z l))) :=
    wardRootedProjected_summable D L j κ ρ R hκ hρ hR u U hFin
  have hS (z : Field D L) : scalarPart (Q z) = scalarPart z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L) (fun k => if blockMode k ∈ lowShellModes c L j then 1 else 0) z)
  have hC (u : Finset (Fin (4*irDim c L))) :
      Summable (fun r => ‖b.coord u (Q (coeff (r+1) S))‖) := by
    by_cases hu : u = ∅
    · subst u
      change Summable (fun r => ‖scalarPart (Q (coeff (r+1) S))‖)
      simpa only [hS] using hScalar
    · have hn := (tsum_enorm_ne_top_iff_summable_norm).mpr (hSumm u).norm
      have hTop : (∑' r, ‖b.coord u (Q (coeff (r+1) S))‖ₑ) ≤
          ∑' l : (Σ r, I r), ‖b.coord u (Q (Z l))‖ₑ := by
        rw [ENNReal.tsum_sigma']
        exact ENNReal.tsum_le_tsum fun r =>
          (hRows r u (Finset.nonempty_iff_ne_empty.mpr hu)).enorm_le_of_bounded
            ENNReal.summable.hasSum (fun _ => le_rfl)
      exact (Summable.of_enorm (hTop.trans_lt (lt_top_iff_ne_top.mpr hn)).ne).norm
  have hOut : scalarPart out = 0 := scalarPart_gmt20NativeLogInsertion _ _
  have hOld (u : Finset (Fin (4*irDim c L))) :
      HasSum (fun l => b.coord u (Q (Z l))) (b.coord u (Q out)) := by
    by_cases hu : u = ∅
    · subst u
      have hZ (l : Σ r, I r) : scalarPart (Z l) = 0 :=
        coord_rootedJetWord_eq_zero_of_degree_ne D L _ _ _ ∅
          (by simpa only [Finset.card_empty] using (U l).positive.ne)
      change HasSum (fun l => scalarPart (Q (Z l))) (scalarPart (Q out))
      simp only [hS, hZ, hOut, hasSum_zero]
    · have hu' := Finset.nonempty_iff_ne_empty.mpr hu
      have h := wardInteraction_projected_hasSum_of_coordinateSummable D g L j x hW hX hC u hu'
      exact wardHasSum_sigma_of_rows (fun l => b.coord u (Q (Z l))) _ _ (hSumm u)
        (fun r => (hRows r u hu').tsum_eq) h
  refine ⟨hOut, (Σ r, I r), U, inferInstance, ?_, hMass⟩
  intro u
  obtain ⟨a₀, -, hFactor⟩ := coord_receivingProjection c L (j+1) u
  have hQ (z : Field D L) : b.coord u (Q' z) = a₀ * b.coord u (Q z) := by
    rw [← nativeReceivingLowModeProjection_succ_apply c L (packet7Radius_pos D) j z]
    exact hFactor (Q z)
  change HasSum (fun l => b.coord u (Q' (Z l))) (b.coord u (Q' out))
  simpa only [hQ] using (hOld u).mul_left a₀

end TiltedIsing.Impl.RG.Weak51.WardMerger
