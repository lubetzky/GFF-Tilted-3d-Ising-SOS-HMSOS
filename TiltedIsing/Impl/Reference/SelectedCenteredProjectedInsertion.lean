-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredZeroVacuum
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import Mathlib.Tactic

/-! # Resummation of the selected first centered insertion -/

public section

open Filter MeasureTheory PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

attribute [local instance] resumFinite resumNormed resumAlgebra resumComplete

/-- At every guarded shell, summability of the connected scalar vacuum
gives absolute summability of the rooted cumulants at the fixed period.
The sum of the positive orders is the actual projected insertion. -/
theorem nativeCenteredAtom_projected_hasSum_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    (hVac : nativeReceivingVacuum D g L j ≠ 0)
    (hmesh : planeNorm (adaptedMode L (0, 0)) ≤ packet7InitialRadius D / 2^j)
    (hlog : Summable (fun n => ‖scalarPart (nativeCenteredLogCoefficient D g w L j x 0 n)‖)) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
      Summable (fun r => ‖(basis _).coord u (Q (nativeCenteredProjectedCumulant D g L j V (r+1)))‖) ∧
      HasSum (fun r => (basis _).coord u (Q (nativeCenteredProjectedCumulant D g L j V (r+1))))
        ((basis _).coord u (Q (nativeInteractionInsertion D g L j V))) := by
  intro c Q X V
  let F := partialWick (nativeReceivingCovariance D g L j)
  let B := substitute (nativeCenteredPositionInput D g L j)
  let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
  have hB : scalarPart B = 0 := by
    have h := scalarPart_nativePotential_eq_zero_of_vacua D g L j hUV hIR
    simp only [B, scalarPart_substitute, nativeCenteredPositionInput, scalarPart_rescaleEven,
      map_sub, h, nativeCenteredKinetic, map_smul, map_sum, scalarPart_mul, scalarPart_phiMode,
      mul_zero, Finset.sum_const_zero, smul_zero, sub_zero]
  have hseries (n : ℕ) :
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (scalarPart ∘ₗ F) B) n =
        scalarPart (nativeCenteredLogCoefficient D g w L j x 0 n) := by
    dsimp only [F]
    rw [vacuumLogCoefficient_eq_cumulant,
      (nativeCenteredLogCoefficient_eq_localizedKinetic D g w L j x 0 n hmesh).1]
    simp only [zero_mul, add_zero, mul_one, ← show substitute
      (rescaleEven (1 + nativeStepRatio D g j)⁻¹
        (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j L -
          nativeCenteredKinetic (packet7C3Parameters D) c L j (nativeStepRatio D g j))) = B from rfl]
    rw [stepLogCoefficient_eq_cumulant, scalarPart_phiEmbed, map_smul, smul_eq_mul]
  have hs := summable_norm_markedStepLogSeries_of_vacuumLog F (partialWick_one _) hB J
    (by simpa only [hseries] using hlog)
  have hV : parityMap _ V = V := by
    simp only [V, X, map_sub, map_smul, nativeReceivingBilinear_even, parityMap_nativeSourceUnit]
  have hcoeff (n : ℕ) : coeff n (markedStepLogSeries F B J) =
      nativeCenteredProjectedCumulant D g L j V n :=
    coeff_localizedMarkedSeries_eq_rootedCumulant D g L j V hV n
  have hsum (u : Finset (Fin (4*irDim c L))) :
      Summable (fun r => ‖(basis _).coord u (Q (nativeCenteredProjectedCumulant D g L j V (r+1)))‖) := by
    let proj := ((basis (irDim c L)).coord u).comp Q.toLinearMap
    letI projectedAddGroup : IsTopologicalAddGroup (Alg (irDim c L)) :=
      SeminormedAddCommGroup.toIsTopologicalAddGroup
    letI projectedBoundedSMul : IsBoundedSMul ℂ (Alg (irDim c L)) :=
      IsBoundedSMul.of_norm_smul_le (resumAlgebra _).norm_smul_le
    letI projectedContinuousSMul : ContinuousSMul ℂ (Alg (irDim c L)) :=
      IsBoundedSMul.continuousSMul
    have h := ((summable_nat_add_iff 1).mpr hs).of_norm.hasSum.map proj
      proj.continuous_of_finiteDimensional
    simpa only [proj, Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hcoeff]
      using h.summable.norm
  exact fun u hu => ⟨hsum u,
    nativeCenteredAtom_projected_hasSum_of_rootedCumulants D g w L j x hUV hIR hVac hsum u hu⟩

/-- At shell zero the selected UV and vacuum estimates supply the
guards for resumming every nonempty projected coordinate of the actual
centered insertion on one common complex disc. -/
theorem selectedCenteredZero_projectedInsertion_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        ∀ᶠ L : ℝ in atTop, ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ)),
          let Q := nativeReceivingLowModeProjection c L 0
          let X := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
          let V := X - (nativeOutgoingProbe D g w L 0 X) • nativeSourceUnit D g w L 0
          ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
            Summable (fun r => ‖(basis _).coord u (Q (nativeCenteredProjectedCumulant D g L 0 V (r+1)))‖) ∧
            HasSum (fun r => (basis _).coord u (Q (nativeCenteredProjectedCumulant D g L 0 V (r+1))))
              ((basis _).coord u (Q (nativeInteractionInsertion D g L 0 V))) := by
  obtain ⟨dv,Cv,κv,hdv,_,_,Hv⟩ := selectedCenteredZeroLog_vacuum_summable P
  obtain ⟨du,Cu,ku,hdu,_,_,U,Uplane,hPlane,Hu⟩ :=
    selectedCenteredZeroInput_signedBudget P 1 zero_lt_one
  refine ⟨min dv du, lt_min hdv hdu, ?_⟩
  intro i g hg D c
  have ht : 0 < c/2 := half_pos (packet7Radius_pos D)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ c/2*L := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D,
    eventually_selectedProbe_in_lowShell D 0, hSide] with L hL hn hmesh hSide w x
  have hUV := ((Hu i g (hg.trans_le (min_le_right _ _))).2 L hL hSide).2.1
  obtain ⟨_,hs,hVac⟩ := Hv i g w (hg.trans_le (min_le_left _ _)) hL x 0 hSide hn (by simp)
  rw [nativeCenteredOrdinaryWeight_zero] at hVac
  exact nativeCenteredAtom_projected_hasSum_of_vacuumLog D g w L 0 x hUV
    (by simp) hVac hmesh hs

end TiltedIsing.Impl.Reference.Packet7R1
