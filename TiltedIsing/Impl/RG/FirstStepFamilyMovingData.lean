-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyMovingSupport
import Mathlib.Tactic

/-! # The complete moving class from periodic external charts

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. Support is expressed by actual lifts of the moving torus
cutoff. The external kernels retain the original Kasteleyn symbol.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A periodic external chart covers every small lifted bare ball. -/
theorem firstStepFamilyPeriodicExternal_one_of_lift (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1)
    {d : ℝ} (hd : 0 < d) (hboundary : d < firstIntegrationBoundaryScale w)
    (hsep : 3*d < ‖liquidRootPlus w-liquidRootMinus w‖)
    (t : ℝ × ℝ) (m n : ℤ)
    (ht : ‖t-liquidRootPlus w‖ ≤ d ∨ ‖t-liquidRootMinus w‖ ≤ d) :
    firstStepFamilyPeriodicExternal w ζ d (t+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ))) = 1 := by
  rw [firstStepFamilyPeriodicExternal_periodic]
  have htball : ‖t‖ < Real.pi := by
    have hscale : 2*d+max (liquidRootAngle₁ w) (liquidRootAngle₂ w) < Real.pi := by
      unfold firstIntegrationBoundaryScale at hboundary
      linarith
    have hr := firstIntegration_liquidRoot_norm w
    rcases ht with ht | ht
    · have hh := norm_add_le (t-liquidRootPlus w) (liquidRootPlus w)
      simp only [sub_add_cancel] at hh
      rw [hr.1] at hh
      linarith
    · have hh := norm_add_le (t-liquidRootMinus w) (liquidRootMinus w)
      simp only [sub_add_cancel] at hh
      rw [hr.2] at hh
      linarith
  have htsq : t ∈ momentumSquare := by
    have hx : |t.1| < Real.pi := lt_of_le_of_lt
      (by rw [Prod.norm_def]; exact le_max_left _ _) htball
    have hy : |t.2| < Real.pi := lt_of_le_of_lt
      (by rw [Prod.norm_def]; exact le_max_right _ _) htball
    exact ⟨⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩,
      ⟨(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩⟩
  unfold firstStepFamilyPeriodicExternal
  rw [firstStepFamily_centered_eq_on_square _
    (firstStepFamily_external_zero_boundary w hs hd hboundary) t htsq]
  exact firstIntegrationExternalCutoffSymbol_one w hp hs d hd hsep t ht

/-- Assemble all three class ingredients from the actual moving covariance.
This helper isolates the exact original-symbol identification and geometric
support conclusion; neither is added as a premise of a source node. -/
theorem firstStepFamilyMovingData_of_symbol_and_support
    (F : DressedDispersionSourceFastFamily) (w : LiquidHoneycombWeights)
    (hbare : (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) = kasteleynSymbol w)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1)
    (d : ℝ) (hd : 0 < d) (hdhalf : d ≤ 1/2)
    (hboundary : d < firstIntegrationBoundaryScale w/2)
    (hsep : 6*d < ‖liquidRootPlus w-liquidRootMinus w‖)
    (hsupport : ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
      ∀ k, physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0 →
      ∃ t : ℝ × ℝ, ∃ m n : ℤ,
        k = t+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ)) ∧
        (‖t-liquidRootPlus w‖ ≤ 2*d ∨ ‖t-liquidRootMinus w‖ ≤ 2*d)) :
    ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData
        (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C,
      C.scale = d ∧ K.weights = w ∧
      (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
      (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w ζ (2*d) k) ∧
      C.externalMass = (firstStepFamilyExternalControl w hζ hs hp).mass ∧
      C.externalExponent ≤ (firstStepFamilyExternalControl w hζ hs hp).exponent := by
  obtain ⟨Cg,cov,hcov,hmult,hcut⟩ := firstStepFamilyMoving_covariance F
  have hsymbol : cov.symbol = kasteleynSymbol w := hcov.trans hbare
  have hkernel (y) (x) : cov.kernel y x = dressedSourceFastSpatialMatrixElement F y x := by
    rw [FirstStepFamilyCovariance.kernel, hmult]
    exact (firstStepFamilyMoving_normalizedInverse F y x).symm
  obtain ⟨a,G,envelope,ha,hG,hnonneg,hsum,hmass,hdom⟩ := movingCutoffFirstStep_commonEnvelope F
  let E := firstStepFamilyExternalControl w hζ hs hp
  let Ce := E.mass
  have hCe : 0 < Ce := E.mass_pos
  obtain ⟨ae,hae,haeb,hfourier⟩ := E.bounds d hd hdhalf hboundary
  have hneighbor := firstIntegrationExternalKernel_neighbor w hζ.1
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs)
    (2*d) (by positivity)
  let C : FirstStepFamilyConstants :=
    { toFirstStepFamilyGramConstants := Cg
      scale := d
      scale_pos := hd
      scale_le_half := hdhalf
      externalExponent := ae
      externalExponent_pos := hae
      externalMass := Ce
      externalMass_pos := hCe
      rowExponent := a
      rowExponent_pos := ha
      rowMass := G
      rowMass_pos := hG }
  refine ⟨C, { weights := w
               covariance := cov
               symbol_eq := hsymbol
               externalMultiplier := fun _ => firstStepFamilyPeriodicExternal w ζ (2*d)
               external_plateau := ?_
               externalKernel := fun _ => firstIntegrationExternalKernel w ζ (2*d) 0
               external_fourier := ?_
               externalInterior := fun _ => firstIntegrationExternalKernel w ζ (2*d) 1
               external_interior_fourier := ?_
               external_neighbor := fun _ => hneighbor
               external_summable := fun _ => (hfourier 0).2.1
               external_mass := ?_
               external_interior_summable := fun _ => (hfourier 1).2.1
               external_interior_mass := ?_
               envelope := envelope
               envelope_nonneg := hnonneg
               envelope_summable := hsum
               envelope_mass := hmass
               ordinary_le := ?_
               restricted_le := ?_ }, rfl,rfl,hkernel,(fun _ _ => rfl),rfl,haeb⟩
  · intro y k hk
    rw [hcut] at hk
    have hX : physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0 := by
      intro hzero
      apply hk
      simp [hzero]
    obtain ⟨t,m,n,hk',ht⟩ := hsupport y k hX
    rw [hk']
    exact firstStepFamilyPeriodicExternal_one_of_lift w hs hp (by positivity)
      (by linarith) (by linarith) t m n ht
  · intro y x
    simpa only [Fin.val_zero, pow_zero, one_mul] using (hfourier 0).1 x
  · intro y x
    rw [hsymbol]
    simpa only [Fin.val_one, pow_one] using (hfourier 1).1 x
  · intro y
    simpa only [Fin.val_zero, pow_zero, mul_one] using (hfourier 0).2.2
  · intro y
    simpa only [Fin.val_one, pow_one] using (hfourier 1).2.2
  · intro y x
    rw [hkernel]
    exact (hdom y).1 x
  · intro y J c hc x
    simp_rw [hkernel]
    exact (hdom y).2 J c hc x

end TiltedIsing.Impl.RG
