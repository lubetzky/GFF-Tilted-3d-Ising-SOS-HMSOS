-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
public import TiltedIsing.Impl.RG.FirstTreesOutputWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightFourierCoordinates
import Mathlib.Tactic

/-! # Absolute source mass for the initial bilinear readout -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- An ordered black-white bilinear reads each two-field physical support
at most once. A support mass bound therefore controls the full position
sum, including a black-white pair at one site. -/
theorem sourceRGRawBilinear_absoluteMass_le_of_initialSupportMass
    [LinearOrder FieldOccurrence]
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) (ω ω' : Fin 2)
    {B : ℝ} (hB : 0 ≤ B)
    (hMass : (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal ‖K S.val‖) ≤ ENNReal.ofReal B) :
    let V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    Summable (fun x => ‖V 2 ![(jetBlackLabel ω, JetMultiIndex.zero),
      (jetWhiteLabel ω', JetMultiIndex.zero)] x‖) ∧
      (∑' x, ‖V 2 ![(jetBlackLabel ω, JetMultiIndex.zero),
        (jetWhiteLabel ω', JetMultiIndex.zero)] x‖) ≤ B := by
  classical
  intro V
  let I := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty}
  let S (x : Fin 2 → ℤ × ℤ) : I :=
    ⟨{((0 : Fin 4), -x 0), ((1 : Fin 4), -x 1)}, by simp [FirstTreePhysicalSupport]⟩
  have hInj : Function.Injective S := by
    intro x y h
    have he := congrArg Subtype.val h
    have h₀ : ((0 : Fin 4), -x 0) ∈ (S y).val := he ▸ (by simp [S])
    have h₁ : ((1 : Fin 4), -x 1) ∈ (S y).val := he ▸ (by simp [S])
    funext i
    fin_cases i
    · simpa [S, Prod.mk.injEq] using h₀
    · simpa [S, Prod.mk.injEq] using h₁
  let α : Fin 2 → Fin 4 := ![jetBlackLabel ω, jetWhiteLabel ω']
  let A : Fin 2 → JetLeg := ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω', JetMultiIndex.zero)]
  have hc₀ : initialEndpoint_originalColor (jetBlackLabel ω) = 0 := by
    fin_cases ω <;> rfl
  have hc₁ : initialEndpoint_originalColor (jetWhiteLabel ω') = 1 := by
    fin_cases ω' <;> rfl
  have hrow (x : Fin 2 → ℤ × ℤ) : ‖V 2 A x‖ = ‖K (S x).val‖ := by
    have htuple : initialEndpoint_originalTuple α (fun i => -x i) =
        ![((0 : Fin 4), -x 0), ((1 : Fin 4), -x 1)] := by
      funext i
      fin_cases i <;> simp [initialEndpoint_originalTuple, α, hc₀, hc₁]
    have hjet : ∀ i, (A i).2 = JetMultiIndex.zero := by intro i; fin_cases i <;> rfl
    have hα : (fun i => (A i).1) = α := by funext i; fin_cases i <;> rfl
    have hdistinct : Function.Injective (![ ((0 : Fin 4), -x 0), ((1 : Fin 4), -x 1)] :
        Fin 2 → FieldOccurrence) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    have htwo : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
      ext i
      fin_cases i <;> simp
    rw [show V 2 A x = coefficientRgTorusFirstStepOrderedBulkKernel K p 2 α x by
      unfold V coefficientRgZeroJetRaw
      rw [if_pos ⟨le_rfl, hjet⟩, hα]]
    rw [coefficientRgTorusFirstStepOrderedBulkKernel, htuple, norm_mul, infraredFermiPhase_norm,
      mul_one, initialEndpoint_orderedSupport_norm, if_pos hdistinct]
    apply congrArg (fun X => ‖K X‖)
    ext y
    simp [S, htwo]
  have hsum : (∑' x, ENNReal.ofReal ‖V 2 A x‖) ≤ ENNReal.ofReal B := by
    simp_rw [hrow]
    exact (ENNReal.tsum_comp_le_tsum_of_injective hInj
      (fun S : I => ENNReal.ofReal ‖K S.val‖)).trans hMass
  have hs : Summable (fun x => ‖V 2 A x‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hsum

/-- The signed bilinear readout is bounded by its absolute position mass. -/
theorem sourceRGRawBilinearReadout_le_of_initialSupportMass
    [LinearOrder FieldOccurrence]
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) (ω ω' : Fin 2)
    {B : ℝ} (hB : 0 ≤ B)
    (hMass : (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal ‖K S.val‖) ≤ ENNReal.ofReal B) :
    let V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    Summable (fun x => ‖V 2 ![(jetBlackLabel ω, JetMultiIndex.zero),
      (jetWhiteLabel ω', JetMultiIndex.zero)] x‖) ∧
      ‖sourceRGRawBilinearReadout V ω ω'‖ ≤ B := by
  obtain ⟨hs, hbound⟩ :=
    sourceRGRawBilinear_absoluteMass_le_of_initialSupportMass K p ω ω' hB hMass
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans hbound⟩

/-- The diagonal black-white phase at the origin edge is the negative
height phase at the reflected momentum used by the density estimate. -/
theorem packet8_originEdge_fermiPhase_eq_heightPhase
    (p : Fin 2 → ℝ × ℝ) (ω : Fin 2) (r : Fin 3) :
    let x := honeycombNeighborCoord (0, 0) r
    let k := WithLp.toLp 2 ![(p ω).1, (p ω).2]
    infraredFermiPhase p ![jetBlackLabel ω, jetWhiteLabel ω]
      ![0, torusFirstStepModeCoordinates x] =
        Complex.exp (-Complex.I * (Height.heightTestAngle (packet8ModeMomentum k) x : ℂ)) := by
  intro x k
  rw [← packet8ModeMomentum_angle]
  have hBlack : infraredLabelFlavor (jetBlackLabel ω) = ω := by fin_cases ω <;> rfl
  have hWhite : infraredLabelFlavor (jetWhiteLabel ω) = ω := by fin_cases ω <;> rfl
  have hSignBlack : infraredSignedMomentum (jetBlackLabel ω) (p ω) = p ω := by
    fin_cases ω <;> rfl
  have hSignWhite : infraredSignedMomentum (jetWhiteLabel ω) (p ω) = -p ω := by
    fin_cases ω <;> rfl
  unfold infraredFermiPhase
  rw [Fin.sum_univ_two]
  change Complex.exp (Complex.I * ((sourceMomentumDot
    (infraredSignedMomentum (jetBlackLabel ω) (p (infraredLabelFlavor (jetBlackLabel ω))))
    (rgIntegerDisplacement 0) + sourceMomentumDot
    (infraredSignedMomentum (jetWhiteLabel ω) (p (infraredLabelFlavor (jetWhiteLabel ω))))
    (rgIntegerDisplacement (torusFirstStepModeCoordinates x))) : ℂ)) = _
  rw [hBlack, hWhite, hSignBlack, hSignWhite]
  congr 1
  simp [Height.heightTestAngle, k, sourceMomentumDot, rgIntegerDisplacement]
  ring

end TiltedIsing.Impl.RG
