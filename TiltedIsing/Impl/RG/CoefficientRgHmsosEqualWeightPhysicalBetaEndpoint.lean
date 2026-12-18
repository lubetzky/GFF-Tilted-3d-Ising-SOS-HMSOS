-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightReferenceBeta
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightScaledExteriorChart
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightAnchoredRate
import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalEndpoint
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Physical compensated endpoints in the beta estimate -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge
open scoped ENNReal

/-- At the initial outer scale the sampler removes the local compensating
jet. The same calculus record estimates the trim of the uncompensated
ordered interaction with the first-integration degree reserve
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCompensatedInitial_trim_le_of_calculusBounds
    (D : AdaptedInfraredCutoffData) (K : JetFlowConstants)
    (hK : @JetFlowCalculusBounds coefficientRgReferenceSampler K)
    (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
    (y : PhysicalChartParameter) (ε : ConditionalRGDegreeParameter)
    (hρε : K.ρ ≤ ε.val⁻¹) {δ : ℝ}
    (hE : conditionalRGInfraredEndpointNorm ε
      ⟨infraredScale D.shell 0, div_pos D.shell.dStar.property (by positivity)⟩
      ⟨K.κ, K.κ_pos⟩ W.kernel ≤ ENNReal.ofReal δ) :
    let s := infraredScale D.shell 0
    let U : JetKernel D.shell.p := hp ▸ W.toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U s y
    (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt K.κ K.ρ s ≤
      ENNReal.ofReal (3 * K.cS * δ) := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  intro s U V
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 < K.ρ := zero_lt_one.trans_le K.rho_ge_one
  have hU : U.FiniteAt K.κ K.ρ s := by
    have hW := (W.toJetKernel.normAt_le_initialMomentNorm K.κ K.ρ s hs.le).trans
      ((W.initialMomentNorm_le_endpointNorm ε ⟨s, hs⟩ ⟨K.κ, K.κ_pos⟩ K.ρ hρ.le hρε).trans hE)
    have htransport {p q : Fin 2 → ℝ × ℝ} (L : JetKernel p) (he : p = q) :
        (he ▸ L : JetKernel q).normAt K.κ K.ρ s = L.normAt K.κ K.ρ s := by
      subst q
      rfl
    exact (htransport W.toJetKernel hp).trans_lt (hW.trans_lt ENNReal.ofReal_lt_top)
  let J := JetKernel.localize D.shell.p s (coefficientRgCompensatingJet y)
  have hJ : J.FiniteAt K.κ K.ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hd := coefficientRgReferenceSampler_valid D 0
  have htrim : V.trim D.shell 0 = U.trim D.shell 0 := by
    change (U.add J).trim D.shell 0 = _
    rw [JetKernel.trim_add_of_finiteAt hU hJ K.κ_pos hρ hs D.shell 0 hd,
      show J.trim D.shell 0 = JetKernel.zero D.shell.p from
        JetKernel.trim_localize _ _ _ _ _]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  have htransport {p q : Fin 2 → ℝ × ℝ} (L : JetKernel p) (he : p = q) :
      ((he ▸ L : JetKernel q).trim D.shell 0).normAt K.κ K.ρ s =
        (L.trim D.shell 0).normAt K.κ K.ρ s := by
    subst q
    rfl
  change (V.trim D.shell 0).normAt K.κ K.ρ s ≤ _
  rw [htrim, htransport W.toJetKernel hp, ENNReal.ofReal_mul (mul_nonneg (by norm_num) K.cS_pos.le)]
  exact (hK.initial_bound D.shell hd ε hρε W).trans (mul_le_mul_right hE _)

/-- On the physical equal-weight chart the ordered first integration
supplies the initial trim for the beta estimate. The calculus
degree and spatial exponents are chosen jointly with the exterior
reserves before selecting the chart. The cutoff can obey a further
positive ceiling and the exterior degree can cover a second degree weight.
The conclusion applies on the actual compensated interaction for every
prefix, with one temperature rate and one complex history ball
(§5.4.2 [`sec:critical-flow`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem hmsosEqualWeight_nonreferenceBeta_decay_of_referenceSlope_and_externalInputs
    [LinearOrder FieldOccurrence]
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights))
    (sMax : {u : ℝ // 0 < u}) (ρMin : ℝ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ (K : JetFlowConstants) (ε : ConditionalRGDegreeParameter) (e₀ C Cd cd : ℝ)
      (a : {u : ℝ // 0 < u})
      (A : HmsosEqualWeightMovingSourceClass (4 / ε.val))
      (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
      (r : {u : ℝ // 0 < u}),
      ∃ hp : ∀ y w w', w ≠ w' →
        2 * r.val < momentumTorusDistance ((D y).shell.p w) ((D y).shell.p w'),
      0 < e₀ ∧ 0 < C ∧ 0 < Cd ∧ 0 < cd ∧ K.ρ ≤ ε.val⁻¹ ∧
      ρMin ≤ ε.val⁻¹ ∧ A.witness = W ∧ A.b = A.s.val ∧ A.s.val ≤ sMax.val ∧
      (∀ y, let P := sourceFastSetup A.fastFamily y
        (D y).shell.dStar = A.s ∧
        movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p ∧
        (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
        (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
        (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
        (∀ q, (D y).shell.chi q = P.chi q)) ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (hmsosEqualWeightFamily.slice β).betaRange)
          (Q : RGCoefficientSplitCertificate (hmsosEqualWeightFamily.slice β) β hβ () trivial)
          (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        let c : {u : ℝ // 0 < u} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
        let d := Cd * Real.exp (-cd * Real.rpow β (2 / 5 : ℝ))
        ∃ hU : ∀ y, anchoredKernelNorm (movingFirstStepSignedKernel Q A.data L T 1 sites y)
            a c ≠ ⊤,
          ∀ y, let E := D y
            let U := (movingFirstStepPhysicalInteraction Q L T A.data y sites a c r
              E.shell.p (hp y) (hU y)).toJetKernel
            let V := coefficientRgCompensatedInitialInteraction U A.s.val y.val
            (@JetKernel.trim coefficientRgReferenceSampler _ V E.shell 0).normAt
              K.κ K.ρ (infraredScale E.shell 0) ≤ ENNReal.ofReal (3 * K.cS * d) ∧
            ∀ (H : SourceCriticalComplexHistory) (e : ℝ), 0 ≤ e → e ≤ e₀ →
              H.InDomain e → CoefficientRgComplexReferenceSlopeAt E H →
              ∀ j, ‖sourceCriticalComplexNonreferenceBeta E V H j‖ ≤
                C * (d + e ^ 2 + e * A.s.val) * criticalHistoryDecay ^ j := by
  obtain ⟨a₀, ha₀, hchart⟩ := hmsosEqualWeight_scaledExteriorChart_of_witness W
  let κmax : {u : ℝ // 0 < u} := ⟨a₀ / 4, by positivity⟩
  obtain ⟨K, S, e₀, C, hS, he₀, hC, hκmax, hK, hbeta⟩ :=
    hmsosEqualWeight_nonreferenceBeta_decay_of_trimBound_and_referenceSlope W κmax
  let ρ := max K.ρ ρMin
  have hρ : 1 ≤ ρ := K.rho_ge_one.trans (le_max_left _ _)
  let ε : ConditionalRGDegreeParameter :=
    ⟨(ρ + 1)⁻¹, inv_pos.mpr (by linarith),
      inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hρε : ρ ≤ ε.val⁻¹ := by
    change ρ ≤ ((ρ + 1)⁻¹)⁻¹
    rw [inv_inv]
    linarith
  have hKρε : K.ρ ≤ ε.val⁻¹ := (le_max_left _ _).trans hρε
  have hMinρε : ρMin ≤ ε.val⁻¹ := (le_max_right _ _).trans hρε
  have hc : 1 ≤ 4 / ε.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨A, D, r, hW, hb, hs, hrow, hext, hpressure, hunit, hgeom⟩ :=
    hchart hc (lt_min hS sMax.property)
  let a : {u : ℝ // 0 < u} := ⟨a₀ * Real.sqrt A.s.val, mul_pos ha₀ (Real.sqrt_pos.mpr A.s.property)⟩
  let η := a.val / 2
  have hη : 0 < η := half_pos a.property
  have hmargin : 2 * K.κ * Real.sqrt A.s.val + η ≤ a.val := by
    have h := mul_le_mul_of_nonneg_right hκmax (Real.sqrt_nonneg A.s.val)
    change K.κ * Real.sqrt A.s.val ≤ (a₀ / 4) * Real.sqrt A.s.val at h
    dsimp [a, η]
    linarith
  obtain ⟨E₀, cd, hE₀, hcd, hendpoint⟩ :=
    hmsosEqualWeight_anchoredRate_at_exponent_of_externalInputs
      (div_pos (by norm_num : (0 : ℝ) < 4) ε.property.1) A a
      hrow hext hpressure hunit hexistence hparity
  let cost := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (A.s.val ^ 2)⁻¹
  let M := max 1 cost
  let Cd := M * E₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hCd : 0 < Cd := mul_pos hM hE₀
  let hp y := (hgeom y).2.2.2.2.2.2
  refine ⟨K, ε, e₀, C, Cd, cd, a, A, D, r, hp, he₀, hC, hCd, hcd, hKρε, hMinρε, hW, hb,
    hs.trans (min_le_right _ _), ?_, ?_⟩
  · intro y
    obtain ⟨hs, hp', hD, hlin, hmap, hχ, _⟩ := hgeom y
    exact ⟨hs, hp', hD, hlin, hmap, hχ⟩
  filter_upwards [hendpoint, (firstBulkRate_tendsto_zero Cd cd hcd).eventually_le_const K.epsilon_pos]
    with β hendpoint hsmall
  intro hβ Q L T sites c d
  have hAnchored := hendpoint hβ Q L T sites
  refine ⟨fun y => ((hAnchored y).trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  intro y E U V
  obtain ⟨hscale, _, hsymbol, _, hmap, hchi, _⟩ := hgeom y
  have hs₀ : infraredScale E.shell 0 = A.s.val := by simp [E, infraredScale, hscale]
  let I := movingFirstStepPhysicalInteraction Q L T A.data y sites a c r
    E.shell.p (hp y) ((hAnchored y).trans_lt ENNReal.ofReal_lt_top).ne
  have hId : conditionalRGInfraredEndpointNorm ε A.s ⟨K.κ, K.κ_pos⟩ I.kernel ≤
      ENNReal.ofReal d := by
    rw [movingFirstStepPhysical_endpointNorm_eq_of_reflectedLattice I _ (fun _ _ _ => rfl)]
    apply (initialEndpoint_norm_le _ _ ε A.s ⟨K.κ, K.κ_pos⟩ η a c
      A.s_le_one hη hmargin le_rfl).trans
    calc
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (E₀ * Real.exp (-cd * Real.rpow β (2 / 5))) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (hAnchored y)
      _ = ENNReal.ofReal d := by
        rw [← ENNReal.ofReal_mul hM.le, ← mul_assoc]
  have hsEq :
      (⟨infraredScale E.shell 0, div_pos E.shell.dStar.property (by positivity)⟩ :
        {u : ℝ // 0 < u}) = A.s := Subtype.ext hs₀
  have ht := coefficientRgCompensatedInitial_trim_le_of_calculusBounds E K hK I rfl y.val ε hKρε
    (hsEq.symm ▸ hId)
  simp only [hs₀] at ht
  have htrim : (@JetKernel.trim coefficientRgReferenceSampler _ V E.shell 0).normAt
      K.κ K.ρ (infraredScale E.shell 0) ≤ ENNReal.ofReal (3 * K.cS * d) := by
    rw [hs₀]
    change (@JetKernel.trim coefficientRgReferenceSampler _
      (coefficientRgCompensatedInitialInteraction I.toJetKernel A.s.val y.val) E.shell 0).normAt
      K.κ K.ρ A.s.val ≤ _
    exact ht
  refine ⟨htrim, ?_⟩
  intro H e he he₁ hH hSlope
  have hb₁ : A.b ≤ 1 := hb ▸ A.s_le_one
  exact hbeta A hW hb₁ (hs.trans (min_le_left _ _)) y E hscale hsymbol hmap hchi V H e d he he₁
    (mul_nonneg hCd.le (Real.exp_pos _).le) hsmall hH htrim hSlope

end TiltedIsing.Impl.RG
