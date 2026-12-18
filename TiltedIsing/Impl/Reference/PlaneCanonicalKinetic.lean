-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneQuadraticRayReadout
public import TiltedIsing.Impl.Reference.PlanePrefixKineticReadout
import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource
import Mathlib.Tactic

/-! # The native kinetic contact of a pure canonical plane expansion -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

private theorem diagonalQuadratic_conserves (D : AdaptedInfraredCutoffData)
    (w : Fin 2) (q : ℝ × ℝ) :
    ∑ k, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) (fun _ => q) k = 0 := by
  fin_cases w <;>
    simp [infraredPhysicalMomenta, infraredSignedMomentum, jetQuadraticLabels,
      jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, Fin.sum_univ_two] <;> rfl

private theorem inwardQuadraticRay (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, momentumNorm (D.A (t • q)) < 2 * infraredScale D.shell j := by
  have hA : Continuous (fun t : ℝ => D.A (t • q)) :=
    D.A.continuous.comp (continuous_id.smul continuous_const)
  have hF : Continuous (fun t : ℝ => momentumNorm (D.A (t • q))) := by
    unfold momentumNorm
    exact ((hA.fst.pow 2).add (hA.snd.pow 2)).sqrt
  refine hF.continuousAt.eventually_lt continuousAt_const ?_
  simp only [zero_smul, map_zero, momentumNorm, Prod.fst_zero, Prod.snd_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero]
  exact mul_pos zero_lt_two (div_pos D.shell.dStar.property (by positivity))

/-- The pure canonical integration symbol fixes the signed kinetic contact sum.
The two readout momenta use the same untrimmed expansion and its first moments. -/
theorem planeKineticContact_hasSum_prefixScalar_of_symbolInv
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q z : Fin (j+1) → ℂ)
    {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (trim : ∀ l, NativePositionTrim (deg l) 0 (dirs l))
    (hdeg : ∀ l, 0 < deg l)
    (hNeutral : ∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0)
    {κm ρm sm rm R : ℝ} (hκm : 0 < κm) (hρm : 0 < ρm) (hsm : 0 < sm) (hrm : 0 < rm)
    (hR : 0 ≤ R) (hp : momentumNorm (D.A ((packet7C3Parameters D).chart (0, 1))) ≤ R)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κm ρm sm rm dirs U < ⊤)
    (hsize : PlaneLabelSizeData D deg dirs U R) :
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    let s := infraredScale D.shell (j+1)
    PlaneLeafSymbolInv D deg col dirs U j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) K →
    ∀ {κ ρ : ℝ}, 0 < κ → 0 < ρ → K.FiniteAt κ ρ s →
    K.ReferenceSymbolPhaseAt .quarterTurn D j → K.ReferenceSymbolPhaseAt .reflection D j →
    HasSum (fun l => nativePositionContactAmplitude (m := 0) (trim l)
      nativePositionTrimGeometryP (col l) 1 (U l) (nativePositionKineticLabel true 1))
      (Complex.I * criticalComplexPrefixScalar D j (q, z)) := by
  intro K s hInv κ ρ hκ hρ hK hrot href
  letI : ∀ l, IsFiniteMeasure (U l).variation := hsize.1
  let w := referenceLatticeOrientedFlavor D 0
  let c : ℂ := packet7C3SeedPhysicalFactor D 2
  have hc : c ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rw [packet7C3SeedPhysicalFactor_two]
    exact (mul_pos (packet7C3PositionScale_pos D) (packet7C3Parameters D).sqrtDisc_pos).ne'
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hLoc (p : ℝ × ℝ) (hp' : momentumNorm (D.A p) ≤ R) :=
    planeLabelLoc_weighted_hasSum_localize_of_full_quadraticRay D deg col dirs U hNeutral
      w p (diagonalQuadratic_conserves D w p) hκm.le hρm hsm hrm hR hp' hmass hsize c hc K
      (by
        filter_upwards [inwardQuadraticRay D j p] with t ht
        exact hInv 0 (jetQuadraticLabels w) (fun _ => t • p) (fun _ => ht)
          (diagonalQuadratic_conserves D w (t • p)))
      hK hκ hρ hs
  have hZero : momentumNorm (D.A 0) ≤ R := by simpa [momentumNorm] using hR
  have hMom := planeLabelMomentData_of_planeFamilyMass deg dirs U κm ρm sm rm hκm.le hρm
    hsm hrm hdeg hmass.ne
  have hFirst (l) (a b : Fin (deg l)) :
      (U l).Integrable (fun x => ((x (.inl b) - x (.inl a)).2 : ℂ)) := by
    apply ((hMom l).2.1 (.inl b) (.inl a)).mono
    · exact (by fun_prop : Measurable (fun x : (Fin (deg l) ⊕ Fin 0) → ℝ × ℝ =>
        ((x (.inl b) - x (.inl a)).2 : ℂ))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_snd_le (x (.inl b) - x (.inl a))
  exact planeKineticContact_hasSum_prefixScalar_of_localSymbols D j q z hκ hρ
    deg col dirs U hFirst trim hK hrot href (hLoc _ hp) (hLoc _ hZero)

end TiltedIsing.Impl.Reference.Packet7R1
