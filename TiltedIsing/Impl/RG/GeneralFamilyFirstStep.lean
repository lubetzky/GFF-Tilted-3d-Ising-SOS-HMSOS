-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointVerificationFamily
public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning
import Mathlib.Tactic

/-! # The first bulk integration at a slope of a general admissible family

See Theorem 5.13 [`thm:bulk-first-step`]; §5.4.1 [`sec:infrared-scales`]. The bulk estimates and
endpoint verification use one cutoff, packing, degree weight and source radius.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge Dimers Filter
open scoped ENNReal NNReal Topology

local instance generalFamilyFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- All bulk and initial-endpoint readouts at the same split, twist and first-step
parameters. Here `δ` is the bulk budget and `B` its converted endpoint budget. -/
@[expose] noncomputable def GeneralFamilyFirstStepAt
    {F : Family} {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {p : ℝ × ℝ} {hp : p ∈ (F.D.slice β).parameterRange}
    (Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p hp)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (c a : {x : ℝ // 0 < x}) (R δ C B : ℝ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) (twist : Fin 3 → ℂ) : Prop :=
  FirstBulkSourceWindowNormAt Q L T D ζ.toFun D.d.val c a 0 (ENNReal.ofReal δ) twist ∧
  FirstBulkScalarBoundAt Q L T D ζ.toFun D.d.val c.val 0 δ C twist ∧
  FirstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun D.d.val ∧
  FirstBulkMatchingRecoveryAt Q L T D ζ ∧
  (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
    FirstSourcesAt Q L T D ζ.toFun D.d.val c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
    FirstBulkSourceWindowNormAt Q L T D ζ.toFun D.d.val c a ρ
      (ENNReal.ofReal (C*(δ+ρ))) twist ∧
    FirstBulkScalarBoundAt Q L T D ζ.toFun D.d.val c.val ρ δ C twist ∧
    FirstBulkFastIdentityAt Q L T D ζ.toFun D.d.val 1 ρ twist ∧
    FirstBulkWindowConvergenceAt Q L T D ζ.toFun D.d.val c a ρ twist ∧
    FirstBulkMarkedNormAt Q L T D ζ.toFun D.d.val c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist) ∧
  (∀ sites : ℕ ≃ HexCoord,
    let K := initialEndpoint_bulkSignedKernel Q L T D twist ζ.toFun D.d.val sites
    ∃ W : RenormalizedQuasiparticleInteraction,
      W.lattice.coefficient = (fun _ α x =>
        initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α x)) ∧
      W.kernel = initialEndpoint_fermiKernel K (initialEndpoint_fermiPoints D.weights) ∧
      W.fermiPoint = initialEndpoint_fermiPoints D.weights ∧ W.radius = D.d.val ∧
      conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤ ENNReal.ofReal B ∧
      InitialEndpointMomentBudget W ε s κ B ∧
      InitialEndpointLocalization W ∧ InitialEndpointScaleGain W ε s κ B) ∧
  ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
    (∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord) (window : Finset HexVertex) (r : ℕ),
      initialEndpoint_sourceMomentNorm
        (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
          (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
          L T D ζ.toFun D.d.val sites window)
        ⟨a.val/2, half_pos a.property⟩ c ρ r ≤
      ENNReal.ofReal ((Nat.factorial r : ℝ)/(a.val/2)^r) *
        ENNReal.ofReal (C*(δ+(ρ : ℝ)))) ∧
    ∀ (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ),
      (∀ e ∈ J, ‖A e‖ ≤ (ρ : ℝ)) → ∀ (v : ℝ) (root : HexVertex),
        (∑ e ∈ J, if root ∈ firstSourceFreeSupport e then
          ‖firstSourceFreeCoefficient D.weights twist A e‖ *
            Real.exp (v*(firstSourceFreeSupport e).card) else 0) ≤
        (6*Real.exp (2*v)) * (ρ : ℝ)

/-- A general admissible family has its actual bulk first-step endpoint at
each admitted slope, with common bulk and endpoint constants chosen before
temperature. The weights are the free normalized liquid weights of the slope. -/
theorem generalFamilyFirstStep_of_externalInputs
    (F : Family) (hF : Admissible F) (p : ℝ × ℝ) (hp : p ∈ F.K)
    (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    let w := coefficientRgOrientedFreeWeights (coefficientRgOpenDensityOfSlopes p.1 p.2 (hF.1.2 p hp))
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ (u d b : ℝ) (D : FirstIntegrationCutoff) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
      (a : {x : ℝ // 0 < x}) (R C c₁ : ℝ) (s κ : {x : ℝ // 0 < x}) (η : ℝ),
      0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      D.weights = w ∧ D.d.val = d ∧ FirstParametersUsesProfile D firstParametersProfile ∧
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p
          (coefficientRgSlopeMemSlice F.range hp β),
        ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
          GeneralFamilyFirstStepAt Q L T D firstParametersProfile c a R
            (C * Real.exp (-c₁ * Real.rpow β (2/5))) C
            (initialEndpoint_initialBudget s.val η C c₁ β) ε s κ twist := by
  dsimp only
  let w := coefficientRgOrientedFreeWeights (coefficientRgOpenDensityOfSlopes p.1 p.2 (hF.1.2 p hp))
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepNode_of_externalInputs_family hexistence hparity hbulk w F.D
      firstParametersProfile c
  let D := firstParametersCutoff w d hd hdangle
  obtain ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,hbounds⟩ :=
    hnode D rfl rfl (firstParametersCutoff_usesProfile w d hd hdangle)
  let s : {x : ℝ // 0 < x} := ⟨d / 2, half_pos hd⟩
  let κ : {x : ℝ // 0 < x} := ⟨a.val/8, div_pos a.property (by norm_num)⟩
  let η := a.val/2
  have hsd : s.val ≤ d := by
    dsimp [s]
    linarith
  have hs : s.val ≤ 1 := hsd.trans (hd₁.trans (by norm_num))
  obtain ⟨_,hη,hmargin⟩ := initialEndpoint_spatialChoices a.val s.val a.property s.property hs
  have hlim : Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) := by
    have h := initialEndpoint_budget_tendsto_zero s.val η (C*C) c₁ hc₁
    unfold initialEndpoint_initialBudget
    simpa only [mul_assoc] using h
  refine ⟨u,d,b,D,L,T,a,R,C,c₁,s,κ,η,hu,hd,hd₁,hdangle,hexternal,hb,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,hR,hR₁,hC,hc₁,hs,hsd,hη,hmargin,hlim,
    initialEndpoint_scaleExponent_ge_one,?_⟩
  filter_upwards [hbounds, hF.2.2.1] with β hβbounds hβ
  let hξ := coefficientRgSlopeMemSlice F.range hp β
  obtain ⟨Q⟩ := propFermionInputCoefficientSplitting (F.D.slice β) β hβ p hξ
  refine ⟨hβ,Q,?_⟩
  intro twist htwist
  obtain ⟨hwindow,hscalar,htrans,hrecovery,hsource⟩ := hβbounds hβ p hξ Q twist htwist
  refine ⟨hwindow,hscalar,htrans,hrecovery,hsource,?_,?_⟩
  · intro sites
    have hzero := (hsource 0 hR.le).1
    have hraw := ((hzero.1.1 ∅ 0 0 (by intro e; simp) (by intro e he; simp at he)).1 sites).2.1
    simp only [NNReal.coe_zero, add_zero] at hraw
    have hK : anchoredKernelNorm
        (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
        a c ≠ ⊤ := by
      unfold initialEndpoint_bulkSignedKernel
      rw [initialEndpoint_signedEffectiveKernel_anchoredNorm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw
    let W := initialEndpoint_physicalInteraction Q L T D twist firstParametersProfile.toFun d
      sites a c hK hdangle hexternal
    have hnormAt (e : ConditionalRGDegreeParameter) (he : 4 / e.val ≤ c.val) :
        conditionalRGInfraredEndpointNorm e s κ W.kernel ≤
          ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) := by
      change conditionalRGInfraredEndpointNorm e s κ
        (initialEndpoint_fermiKernel
          (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
          (initialEndpoint_fermiPoints D.weights)) ≤ _
      unfold initialEndpoint_bulkSignedKernel
      rw [initialEndpoint_norm_congr _ _ _
        (initialEndpoint_signedEffectiveKernel_norm _ _ L T D firstParametersProfile.toFun d sites) e s κ]
      have hnorm := initialEndpoint_norm_le
        (firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
          (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
          L T D firstParametersProfile.toFun d sites) (initialEndpoint_fermiPoints D.weights)
        e s κ η a c hs hη hmargin he
      apply (hnorm.trans (mul_le_mul' le_rfl hraw)).trans_eq
      exact (ENNReal.ofReal_mul (by positivity)).symm
    have hbound := hnormAt ε (div_le_div_of_nonneg_right (by norm_num) ε.property.1.le)
    have hreserve := hnormAt (initialEndpoint_reservedDegreeParameter ε) (by
      change 4 / (ε.val / 4) ≤ 16 / ε.val
      rw [div_div_eq_mul_div]
      norm_num)
    exact ⟨W,rfl,rfl,rfl,rfl,hbound,initialEndpoint_momentBudget W ε s κ _ hs hbound,
      (initialEndpoint_localization W).2,initialEndpoint_scaleGain W ε s κ _ hs hreserve⟩
  · intro ρ hρ
    refine ⟨?_,?_⟩
    · intro J sites window r
      have hmarked := (hsource ρ hρ).2.2.2.2.2 J sites window
      exact (initialEndpoint_sourceMomentNorm_le _ a ⟨a.val/2,half_pos a.property⟩ c ρ r
        (a.val/2) (half_pos a.property) (by dsimp; linarith)).trans
          (mul_le_mul' le_rfl hmarked)
    · intro J A hA v root
      exact initialEndpoint_freeSource_le D.weights twist htwist J A ρ v ρ.property
        (hρ.trans hR₁) hA root

/-- Restrict the actual endpoint's anchored Taylor sum to a fixed even fermion degree and to multi-indices repeating the edge `e`.
Terms rooted only at marked edges are retained. -/
theorem GeneralFamilyFirstStepAt.repeatedSource
    {F : Family} {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {p : ℝ × ℝ} {hp : p ∈ (F.D.slice β).parameterRange}
    {Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p hp}
    {L : ℕ+} {T : Dimers.PlaneHoneycombMatching} {D : FirstIntegrationCutoff}
    {ζ : FirstParametersProfile} {c a : {x : ℝ // 0 < x}} {R δ C B : ℝ}
    {ε : ConditionalRGDegreeParameter} {s κ : {x : ℝ // 0 < x}} {twist : Fin 3 → ℂ}
    (h : GeneralFamilyFirstStepAt Q L T D ζ c a R δ C B ε s κ twist)
    (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ R) (m : ℕ) (e : FirstSourceEdge)
    (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord) (window : Finset HexVertex) :
    let K := firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
      L T D ζ.toFun D.d.val sites window
    firstBulkSourceMarkedNorm
      (fun S α => if S.card = 2*m ∧ 2 ≤ α e then K S α else 0) a c ρ ≤
      ENNReal.ofReal (C*(δ+(ρ : ℝ))) := by
  classical
  have hmarked := (h.2.2.2.2.1 ρ hρ).2.2.2.2.2 J sites window
  dsimp only
  refine le_trans ?_ hmarked
  unfold firstBulkSourceMarkedNorm
  refine iSup_mono fun root => ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun α => ?_
  by_cases hterm : S.card = 2*m ∧ 2 ≤ α e
  · simp [hterm]
  · simp [hterm]

/-- For a rooted exterior word of degree `2 * (m + 1)`, its nonroot orderings
recover the same weighted Taylor summand after division by `(2 * m + 1)!`.
The source multiplicity is kept in the original Taylor coefficient. -/
theorem generalFamilyFirstStep_sourceTaylor_rootFactorial
    {F : Family} {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {p : ℝ × ℝ} {hp : p ∈ (F.D.slice β).parameterRange}
    (Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p hp)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (c a : {x : ℝ // 0 < x}) (twist : Fin 3 → ℂ)
    (ρ : ℝ≥0) (m : ℕ) (α : FirstBulkSourceMultiIndex)
    (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord) (window : Finset HexVertex)
    (v : Fin (2*m+2) → FieldOccurrence) (hv : Function.Injective v) :
    let K := firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
      L T D ζ.toFun D.d.val sites window
    let S := Finset.univ.image v
    let weight := c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree α *
      Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S α))
    ((∑ σ : Equiv.Perm (Fin (2*m+1)),
      ‖initialEndpoint_orderedSupport (fun U => K U α) (v ∘ initialEndpoint_tailPerm σ)‖) /
      (Nat.factorial (2*m+1) : ℝ)) * weight = ‖K S α‖ * weight := by
  dsimp only
  rw [initialEndpoint_orderedSupport_rootFactorial _ v hv]

end TiltedIsing.Impl.RG.Weak51
