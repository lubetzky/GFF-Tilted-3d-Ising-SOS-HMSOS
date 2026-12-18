-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedRepresentation
public import TiltedIsing.Impl.RG.WardReceivingCarry
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- Field division scales the signed rooted coefficient at its exact
degree, with the prescribed positions retained. -/
theorem rootedJetWord_rescaleEven (D : AdaptedInfraredCutoffData) (L : ℝ) (ζ : ℂ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation] :
    rescaleEven ζ (rootedJetWord D L β dirs U) =
      rootedJetWord D L β dirs (ζ^(f/2) • U) := by
  classical
  let c := packet7InitialRadius D
  let s := c/2
  let amp : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  unfold rootedJetWord
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  let F (y : Slots f m) := nativeOrdinaryLabelledRetainedRead c L (s*L) amp ((basis _).coord u)
    β (fun i => (dirs i).map ![(1,0), (0,1)]) (y ∘ Sum.inl)
  have hDegree : rescaleEven ζ (basis _ u : Field D L) = ζ^(u.card/2) • basis _ u := by
    simp only [rescaleEven, Module.Basis.constr_basis]
  change rescaleEven ζ ((∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; U]) • basis _ u) =
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ζ^(f/2) • U]) • basis _ u
  rw [map_smul, hDegree, smul_smul]
  obtain ⟨hF, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L (s*L) amp
    ((basis _).coord u) β (fun i => (dirs i).map ![(1,0), (0,1)])
  have hMeas : Measurable F := hF.comp
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin m))
  rw [coefficientPair_complex_smul U _ F hMeas B (fun y => hB (y ∘ Sum.inl))]
  by_cases hu : u.card = f
  · rw [hu]
    let μ := U.variation
    let k := ComplexMeasure.rnDeriv U μ
    have hk : Integrable k μ := ComplexMeasure.integrable_rnDeriv U μ
    have hkU : μ.withDensityᵥ k = U := complex_withDensity_rnDeriv_variation U
    have hPull :
        (∫ᵛ y, ζ^(f/2) * F y ∂[ContinuousLinearMap.mul ℝ ℂ; U]) =
          ζ^(f/2) * (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; U]) := by
      rw [← hkU, referenceUV_pair_withDensityᵥ _ _ hk F hMeas B (fun y => hB (y ∘ Sum.inl)),
        referenceUV_pair_withDensityᵥ _ _ hk _ (hMeas.const_mul _) (‖ζ^(f/2)‖*B)
          (fun y => (norm_mul _ _).trans_le
            (mul_le_mul_of_nonneg_left (hB (y ∘ Sum.inl)) (norm_nonneg _))),
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rw [hPull]
    exact congrArg (fun b : ℂ => b • basis _ u) (mul_comm _ _)
  · have hZero (y : Slots f m) : F y = 0 :=
      coord_wedge_eq_zero_of_card_ne _ u (2*irDim (packet7InitialRadius D) L) (by omega) hu
    simp only [hZero, VectorMeasure.integral_zero, zero_mul, mul_zero]

/-- The uncontracted carry transports every rooted representing family to
the next receiving mask with engineering cost at most two thirds. -/
theorem rootedWardRepresented_carry (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (j : ℕ) (hd : ‖nativeDivisor D g j - 1‖ ≤ 1/4) (x : Field D L) (a : ℝ≥0∞)
    (hx : RootedWardRepresented D L hT κ ρ j x a) :
    RootedWardRepresented D L hT κ ρ (j+1)
      (rescaleEven (nativeDivisor D g j)⁻¹ x) (ENNReal.ofReal (2/3) * a) := by
  let c := packet7InitialRadius D
  let T := (c/2)*L
  let R := ((2 : ℝ)^j)⁻¹
  let ζ := (nativeDivisor D g j)⁻¹
  let Q := nativeReceivingLowModeProjection c L j
  let Q' := nativeReceivingLowModeProjection c L (j+1)
  have hc : 0 < c := packet7Radius_pos D
  have hR : 0 < R := by dsimp only [R]; positivity
  haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  obtain ⟨hScalar, I, U, hI, hRead, hMass⟩ := hx
  let U' (i : I) : RootedWardWord :=
    { U i with
      coefficient := ζ^((U i).fields/2) • (U i).coefficient
      finite_variation := by
        haveI := (U i).finite_variation
        rw [VectorMeasure.variation_smul]
        infer_instance }
  refine ⟨(scalarPart_rescaleEven ζ x).trans hScalar, I, U', hI, ?_, ?_⟩
  · intro u
    obtain ⟨μ, -, hμ⟩ := coord_receivingProjection c L (j+1) u
    have hCoord (Y : Field D L) : (basis _).coord u (Q' (rescaleEven ζ Y)) =
        (ζ^(u.card/2) * μ) * (basis _).coord u (Q Y) := by
      have hComm : Q' (rescaleEven ζ Y) = rescaleEven ζ (Q' Y) := by
        simpa only [Q', nativeReceivingLowModeProjection_eq] using
          torus_rescale (m := irDim c L)
            (fun i => if blockMode i ∈ lowShellModes c L (j+1) then 1 else 0) ζ Y
      have hProj : Q' (Q Y) = Q' Y := nativeReceivingLowModeProjection_succ_apply c L hc j Y
      rw [hComm, coord_rescaleEven, ← hProj]
      change ζ^(u.card/2) * (basis _).coord u (nativeReceivingLowModeProjection c L (j+1) (Q Y)) = _
      rw [hμ, mul_assoc]
    have hU (i : I) : rootedJetWord D L (U' i).colors (U' i).directions (U' i).coefficient =
        rescaleEven ζ (rootedJetWord D L (U i).colors (U i).directions (U i).coefficient) := by
      haveI := (U i).finite_variation
      exact (rootedJetWord_rescaleEven D L ζ (U i).colors (U i).directions (U i).coefficient).symm
    change HasSum (fun i => (basis _).coord u (Q' (rootedJetWord D L
      (U' i).colors (U' i).directions (U' i).coefficient))) ((basis _).coord u (Q' (rescaleEven ζ x)))
    simpa only [hU, hCoord] using (hRead u).mul_left (ζ^(u.card/2) * μ)
  · have hs : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by dsimp only [R]; rw [pow_succ, mul_inv]; ring
    have hTerms (i : I) :
        rootedJetMass T κ ρ (R/2) (U' i).directions (U' i).coefficient ≤
          ENNReal.ofReal (2/3) * rootedJetMass T κ ρ R (U i).directions (U i).coefficient := by
      have hB := rootedJetMass_carry T κ ρ R hT hκ hρ hR ζ (U i).even (U i).positive
        (U i).directions (U i).coefficient
      refine hB.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      have hf : 2 ≤ (U i).fields := by
        obtain ⟨n, hn⟩ := (U i).even
        have hp := (U i).positive
        omega
      exact (receivingCarry_degreeFactor_le _ hd hf).1
    haveI : Fact (0 < (((2 : ℝ)^(j+1))⁻¹)*T) := ⟨by rw [hs]; positivity⟩
    have hScale (S : ℝ) [Fact (0 < S*T)] (h : S = R/2) (i : I) :
        rootedJetMass T κ ρ S (U' i).directions (U' i).coefficient =
          rootedJetMass T κ ρ (R/2) (U' i).directions (U' i).coefficient := by
      subst S
      rfl
    change (∑' i, rootedJetMass T κ ρ (((2 : ℝ)^(j+1))⁻¹)
      (U' i).directions (U' i).coefficient) ≤ _
    simp only [hScale _ hs]
    exact (ENNReal.tsum_le_tsum hTerms).trans
      (by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hMass)

end TiltedIsing.Impl.RG.Weak51.WardMerger
