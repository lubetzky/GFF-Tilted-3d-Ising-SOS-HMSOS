-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleActivity
public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
import TiltedIsing.Impl.RG.TorusFirstTreesThinSpatialBound

/-! # Rooted bound for the explicit moving support-tree thin activity -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge
open scoped Classical ENNReal Topology

/-- A fixed class budget gives one moving thin rooted mass on the common source disc.
The weight varies after the temperature threshold since the normalized twisted edge product
has norm at most one (the proof of Theorem 5.15 [`thm:torus-first-step`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingSupportThinRootedSum_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (C : FirstStepFamilyConstants)
    (u rB rW s q ρ v : ℝ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) :
    ∃ M : ℝ, 0 < M ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange,
        ∀ (w : LiquidHoneycombWeights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori),
        ∀ (y : Fin 3 → ℂ), (∀ i, ‖y i‖ = 1) →
        ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ) →
        ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          let activity (P : RGTorusPattern T) :=
            torusFirstTreesMovingSupportActivity (TorusFirstTreesInputChart.ordinary P).selected
              C u rB rW q (2*s*(3*(rgTorusPatternSupport P).card))
              (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A) 1
          (∑' P, if root ∈ rgTorusPatternSupport P then
            activity P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
            else 0) ≤ ENNReal.ofReal (M * Real.exp (-family.c₀ * Real.rpow β (2/5))) := by
  let white := rW * (Real.exp q * C.externalMass) + max 1 (Real.sqrt (1 + u ^ 2))
  let black := rB * (Real.exp q * C.externalMass) + max 1 (C.rowMass / u)
  let L := max 1 (max white black)
  let K := L * (Real.exp ρ * Real.exp (6*s))
  have hL : 1 ≤ L := le_max_left _ _
  have hK : 1 ≤ K := by
    have h₁ := Real.one_le_exp hρ
    have h₂ := Real.one_le_exp (by positivity : 0 ≤ 6*s)
    exact one_le_mul_of_one_le_of_one_le hL (one_le_mul_of_one_le_of_one_le h₁ h₂)
  obtain ⟨M, hM, hroot⟩ := torusFirstTrees_thinRootedSum_expBound_indexed family K v hK hv
  refine ⟨M, hM, ?_⟩
  filter_upwards [hroot] with β hroot
  intro D hβ w ξ hξ split T hT y hy A hA root activity
  refine hroot hβ ξ hξ split T hT activity ?_ root
  intro P
  let n := rgTorusPatternSize P
  let rate := rgFermionThinRate D β
  let bare := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P
  let mark := rgTorusPatternSourceMultiplier P A
  let ch := TorusFirstTreesInputChart.ordinary P
  have hn : ch.n = n := ch.size_eq
  have hbare : ‖bare‖ ≤ rate ^ (2*n) := by
    have h := split.torus_thin_bound T hT P
    have hthin : ‖((split.torusThinPart T hT P : ℝ) : ℂ)‖ ≤ rate ^ (2*n) := by
      have hr : rate ^ (2*n) = Real.exp (-D.c₀ * Real.rpow β (2/5) * n) := by
        dsimp only [rate, rgFermionThinRate]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hr]
      simpa [rgSplitCutoff, Complex.norm_real, Real.norm_eq_abs, n] using h
    unfold bare rgTorusLabelledThinCoefficient
    rw [norm_mul]
    exact (mul_le_mul hthin (rgBerezinPatternEdgeProduct_norm_le_one w y hy P)
      (norm_nonneg _) (by unfold rate rgFermionThinRate; positivity)).trans_eq (mul_one _)
  have hmark := rgTorusPatternSourceMultiplier_norm_le P A P.val ρ
    (fun e _ => hA e) (fun _ he hne => (hne he).elim)
  rw [Finset.inter_self] at hmark
  have hmark' : ‖mark‖ ≤ Real.exp ρ ^ (2*n) := by
    rw [← Real.exp_nat_mul]
    apply hmark.trans (Real.exp_le_exp.mpr _)
    push_cast
    change ρ * (n : ℝ) ≤ 2 * (n : ℝ) * ρ
    nlinarith [mul_nonneg hρ (Nat.cast_nonneg (α := ℝ) n)]
  have h := torusFirstTrees_movingSupportActivity_le_of_ordinary ch.selected (fun _ => rfl)
    C u rB rW q (2*s*(3*(rgTorusPatternSupport P).card)) (bare * mark)
  dsimp only at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [norm_mul, hn, rgTorusPatternSupport_card]
  have hgeometry : Real.exp (2*s*(3*((2 * n : ℕ) : ℝ))) = Real.exp (6*s) ^ (2*n) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change (‖bare‖ * ‖mark‖) * L ^ (2*n) * Real.exp (2*s*(3*((2 * n : ℕ) : ℝ))) ≤
    (K * rate) ^ (2*n)
  rw [hgeometry, show K * rate = rate * Real.exp ρ * L * Real.exp (6*s) by unfold K; ring]
  repeat rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hbare hmark' (norm_nonneg _) (by unfold rate rgFermionThinRate; positivity))
      (pow_nonneg (zero_le_one.trans hL) _))
    (by positivity)

/-- On the common source disc, the thin coefficients pay the bounded
ordinary external and Gram costs and the spatial reserve. The rooted
count keeps patterns with both thin and fat parts. -/
theorem torusFirstTrees_movingSupportThinRootedSum_le
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (w : LiquidHoneycombWeights) (C : FirstStepFamilyConstants)
    (u rB rW s q ρ v : ℝ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) :
    ∃ M : ℝ, 0 < M ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori),
        ∀ (y : Fin 3 → ℂ), (∀ i, ‖y i‖ = 1) →
        ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ) →
        ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          let activity (P : RGTorusPattern T) :=
            torusFirstTreesMovingSupportActivity (TorusFirstTreesInputChart.ordinary P).selected
              C u rB rW q (2*s*(3*(rgTorusPatternSupport P).card))
              (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A) 1
          (∑' P, if root ∈ rgTorusPatternSupport P then
            activity P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
            else 0) ≤ ENNReal.ofReal (M * Real.exp (-family.c₀ * Real.rpow β (2/5))) := by
  obtain ⟨M, hM, hroot⟩ := coefficientRgMovingSupportThinRootedSum_uniform family C
    u rB rW s q ρ v hs hρ hv
  refine ⟨M, hM, ?_⟩
  filter_upwards [hroot] with β hroot
  exact fun hβ => hroot hβ w

end TiltedIsing.Impl.RG
