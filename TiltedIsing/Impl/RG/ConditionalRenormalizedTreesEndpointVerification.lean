-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGain
public import TiltedIsing.Impl.RG.BulkFirstStepNode
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFirstStepNorm
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceMoments
import Mathlib.Tactic

/-! # Verification of the actual bulk dimer initial endpoints

Source node `thm:conditional-renormalized-trees#endpoint-verification`,
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The endpoint conclusions are internal norm, moment and localization
statements. No GMT estimate is an assumed input.
-/

public section
open Classical Filter
open scoped Topology ENNReal NNReal BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers
variable [LinearOrder FieldOccurrence]

/-- The explicit endpoint budget, with all choices fixed before β. -/
@[expose] noncomputable def initialEndpoint_initialBudget
    (s η C c₁ β : ℝ) : ℝ :=
  (16 * (1 + 4/η^2 + 24/η^4) * (s^2)⁻¹) *
    (C * (C * Real.exp (-c₁ * Real.rpow β (2/5))))

/-- Internal assembly for `thm:conditional-renormalized-trees#endpoint-verification`.
The physical interaction is constructed from the actual first-step
coefficients at the same witnesses as the marked and free-source bounds. -/
theorem initialEndpoint_verification_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (ε : ConditionalRGDegreeParameter) :
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.val = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      ∃ s κ : {x : ℝ // 0 < x}, ∃ η : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ sites : ℕ ≃ HexCoord,
      let δ := C * Real.exp (-c₁ * Real.rpow β (2/5))
      ∃ W : RenormalizedQuasiparticleInteraction,
        W.lattice.coefficient = (fun _ α x =>
          initialEndpoint_orderedSupport (initialEndpoint_bulkSignedKernel Q L T D twist ζ.toFun d sites)
            (initialEndpoint_originalTuple α x)) ∧
        W.kernel = initialEndpoint_fermiKernel
          (initialEndpoint_bulkSignedKernel Q L T D twist ζ.toFun d sites)
          (initialEndpoint_fermiPoints w) ∧
        W.fermiPoint = initialEndpoint_fermiPoints w ∧ W.radius = d ∧
        conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤
          ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointMomentBudget W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointLocalization W ∧
        InitialEndpointScaleGain W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
          (∀ (J : Finset FirstSourceEdge) (sites' : ℕ ≃ HexCoord)
            (window : Finset HexVertex) (r : ℕ),
            initialEndpoint_sourceMomentNorm
              (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
                (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
                L T D ζ.toFun d sites' window)
              ⟨a.val/2, half_pos a.property⟩ c ρ r ≤
            ENNReal.ofReal ((Nat.factorial r : ℝ)/(a.val/2)^r) *
              ENNReal.ofReal (C*(δ+(ρ : ℝ)))) ∧
          ∀ (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ),
            (∀ e ∈ J, ‖A e‖ ≤ (ρ : ℝ)) → ∀ (v : ℝ) (root : HexVertex),
            (∑ e ∈ J, if root ∈ firstSourceFreeSupport e then
              ‖firstSourceFreeCoefficient D.weights twist A e‖ *
                Real.exp (v*(firstSourceFreeSupport e).card) else 0) ≤
              (6*Real.exp (2*v)) * (ρ : ℝ)) := by
  dsimp only
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepNode_of_externalInputs hexistence hparity hbulk w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,hbounds⟩ := hnode D hw hD hprofile
  let s : {x : ℝ // 0 < x} := ⟨min d 1/2, by positivity⟩
  let κ : {x : ℝ // 0 < x} := ⟨a.val/8, div_pos a.property (by norm_num)⟩
  let η := a.val/2
  have hs : s.val ≤ 1 := by dsimp [s]; have h := min_le_right d (1 : ℝ); linarith
  have hsd : s.val ≤ d := by dsimp [s]; have h := min_le_left d (1 : ℝ); linarith
  obtain ⟨hκ,hη,hmargin⟩ := initialEndpoint_spatialChoices a.val s.val a.property s.property hs
  have hlim : Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) := by
    have h := initialEndpoint_budget_tendsto_zero s.val η (C*C) c₁ hc₁
    unfold initialEndpoint_initialBudget
    simpa only [mul_assoc] using h
  refine ⟨L,T,a,R,C,c₁,s,κ,η,hR,hR₁,hC,hc₁,hs,hsd,hη,hmargin,hlim,
    initialEndpoint_scaleExponent_ge_one,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist sites
  obtain ⟨_,_,_,_,hsource⟩ := hβbounds hβ ξ hξ Q twist htwist
  have hzero := (hsource 0 hR.le).1
  have hraw := ((hzero.1.1 ∅ 0 0 (by intro e; simp) (by intro e he; simp at he)).1 sites).2.1
  simp only [NNReal.coe_zero, add_zero] at hraw
  have hK : anchoredKernelNorm (initialEndpoint_bulkSignedKernel Q L T D twist ζ.toFun d sites) a c ≠ ⊤ := by
    unfold initialEndpoint_bulkSignedKernel
    rw [initialEndpoint_signedEffectiveKernel_anchoredNorm]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw
  have hangle : D.d.val ≤ liquidRootAngle₁ D.weights/4 := by rw [hw,hD]; exact hdangle
  have hboundary : 4*D.d.val + max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi := by
    rw [hw,hD]; exact hexternal
  let W := initialEndpoint_physicalInteraction Q L T D twist ζ.toFun d sites a c hK hangle hboundary
  have hkernel : W.kernel = initialEndpoint_fermiKernel
      (initialEndpoint_bulkSignedKernel Q L T D twist ζ.toFun d sites)
      (initialEndpoint_fermiPoints w) := by
    rw [← hw]
    rfl
  have hnormAt (e : ConditionalRGDegreeParameter) (he : 4 / e.val ≤ c.val) :
      conditionalRGInfraredEndpointNorm e s κ W.kernel ≤
      ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) := by
    rw [hkernel]
    unfold initialEndpoint_bulkSignedKernel
    rw [initialEndpoint_norm_congr _ _ _
      (initialEndpoint_signedEffectiveKernel_norm _ _ L T D ζ.toFun d sites) e s κ]
    have hnorm := initialEndpoint_norm_le
      (firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
        (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
        L T D ζ.toFun d sites) (initialEndpoint_fermiPoints w) e s κ η a c hs hη hmargin he
    apply (hnorm.trans (mul_le_mul' le_rfl hraw)).trans_eq
    exact (ENNReal.ofReal_mul (by positivity)).symm
  have hbound := hnormAt ε (by exact div_le_div_of_nonneg_right (by norm_num) ε.property.1.le)
  have hreserve := hnormAt (initialEndpoint_reservedDegreeParameter ε) (by
    change 4 / (ε.val / 4) ≤ 16 / ε.val
    rw [div_div_eq_mul_div]
    norm_num)
  refine ⟨W,rfl,hkernel,?_,?_,hbound,
    initialEndpoint_momentBudget W ε s κ _ hs hbound,(initialEndpoint_localization W).2,
    initialEndpoint_scaleGain W ε s κ _ hs hreserve,?_⟩
  · change initialEndpoint_fermiPoints D.weights = _
    rw [hw]
  · exact hD
  · intro ρ hρ
    refine ⟨?_,?_⟩
    · intro J sites' window r
      have hmarked := (hsource ρ hρ).2.2.2.2.2 J sites' window
      exact (initialEndpoint_sourceMomentNorm_le _ a ⟨a.val/2,half_pos a.property⟩ c ρ r
        (a.val/2) (half_pos a.property) (by dsimp; linarith)).trans
          (mul_le_mul' le_rfl hmarked)
    · intro J A hA v root
      exact initialEndpoint_freeSource_le D.weights twist htwist J A ρ v ρ.property
        (hρ.trans hR₁) hA root

end TiltedIsing.Impl.RG
