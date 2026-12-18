-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyActivities
public import TiltedIsing.Impl.RG.FirstStepFamilyParameters
import Mathlib.Tactic

/-! # Common canonical packing parameters for a cutoff class

See the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The numerical choices and canonical
packing precede every family member and every coefficient certificate.
The explicit scale inequality is a helper premise discharged for the
moving class by its scale construction.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Canonical padded fat bound and invertibility for every common split,
with all numerical and geometric witnesses chosen before the member. -/
theorem firstStepFamilyCanonicalParameters_of_smallScale_and_externalInputs
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C c * Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u : ℝ, 0 < u ∧ ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
    ∀ member : ι,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
    ∀ P : RGPlanarPattern, Q.planarFatPart P ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2 D.weights).det ≠ 0 ∧
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,true)).2.2 c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
        Real.exp ((-freeDimerPressure D.weights/2)*(rgPlanarPatternSize P : ℝ)) := by
  have hP : 0 < freeDimerPressure D.weights := (fatPatternPositivePressure D.weights).2
  obtain ⟨u,η,ε₀,hu,hη,hε₀,hmargin⟩ :=
    firstStepFamily_parameters_of_smallScale C (freeDimerPressure D.weights) c hP hsmall
  obtain ⟨ε,R,L,T,hgain⟩ := firstIntegrationAnchoredFatGain_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) D.weights η hη
  refine ⟨u,hu,L,T,?_⟩
  have heps : ∀ᶠ β in atTop, F.epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hrad : ∀ᶠ β in atTop, 2*R.val ≤ F.fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  filter_upwards [heps,hrad] with β heps hrad
  intro hβ ξ hξ Q member W B hgram twist htwist P hactive
  obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
  have hcoeff := (hQ₀ D.weights twist htwist P).2
  rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
  have hfat := firstNodePattern_isFat_of_fat F β hβ ξ hξ P
    (Q.planar_fat_support P hactive) ε R (heps.le.trans (min_le_left _ _)) (by linarith)
  obtain ⟨n,t,S,heq,hn,_,_,hdet,_,hcount⟩ := hgain (firstNodePattern P) hfat
  have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
  have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) := by
    rw [← hn] at hcount
    nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hdet' : Real.exp ((freeDimerPressure D.weights-η)*n) ≤
      ‖(selectedPatchMatrix S D.weights).det‖ := by simpa only [← hn] using hdet
  have hnonzero : (selectedPatchMatrix S D.weights).det ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet')
  have hcanonical : (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2
      D.weights).det ≠ 0 := by
    let det := fun data : Σ n t, SelectedPatchSupport n t => (selectedPatchMatrix data.2.2 D.weights).det
    change det ⟨n,t,S⟩ ≠ 0 at hnonzero
    rw [heq] at hnonzero
    exact hnonzero
  refine ⟨hcanonical,?_⟩
  apply firstStepFamilyCanonicalFatEnvelope_of_packed_bound Q L T D member twist c
    (freeDimerPressure D.weights) W B P
  refine ⟨n,t,S,heq,hsize,?_⟩
  have hb := firstStepFamilyPaddedPatchEnvelope_le_of_gram_and_gain D c hc u hu member W B hgram
    n t S (freeDimerPressure D.weights) η (F.epsilon β)
    (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) hcount' (by
      simpa only [firstTreeCanonicalInputCoefficient,ite_true,
        rgPlanarPatternSupportFinset_card,← hsize,Nat.cast_mul,Nat.cast_ofNat] using hcoeff) hdet'
  apply hb.trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact hmargin η (F.epsilon β) hη.le le_rfl (heps.le.trans (min_le_right _ _))

end TiltedIsing.Impl.RG
