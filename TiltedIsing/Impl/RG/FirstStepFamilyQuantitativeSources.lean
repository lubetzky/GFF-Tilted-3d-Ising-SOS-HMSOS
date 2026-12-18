-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceRate
public import TiltedIsing.Impl.RG.FirstStepFamilySourceBounds
public import TiltedIsing.Impl.RG.FirstSourcesQuantitativeRooted
import Mathlib.Tactic

/-! # Class-uniform quantitative original mixed-source bounds

See the proof of Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The interaction rate is retained
through the actual mixed cumulants; pure sources cost `O(ρ)` uniformly
in their number and locations. Constants precede the class member.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann TiltedIsing.Impl
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Quantitative mixed-source first-step bounds on the original paired
Gaussian coefficients, with one spatial weight and source radius for all
members. At zero source the marked kernel norm is `O(exp(-q β^(2/5)))`;
pure sources contribute `O(ρ)`. See the proof of Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
def FirstStepFamilyQuantitativeSourceBounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) : Prop :=
  ∃ a R M q H : ℝ, 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧
  0 < R ∧ R ≤ 1 ∧ 0 < M ∧ 0 < q ∧ 0 ≤ H ∧
  ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
  ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
  ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ, ∀ member : ι,
  ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
  ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
  ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
  (∀ e, ‖A e‖ ≤ ρ) → (∀ e ∈ J, ‖Afree e‖ ≤ ρ) →
  ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
  ∀ (colour : Fin (2*dout) → Fin 4) (root : Fin (2*dout)),
    (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
      firstTreeMarkedPolynomialNorm
        (firstStepFamilySourceCombinedSeriesTerm (firstSourceFiniteInputMap J)
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
          L T D member c site i)
        (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤
      ENNReal.ofReal (M*Real.exp (-q*Real.rpow β (2/5))+H*ρ)

/-- The actual source series has a quantitative class-uniform bound.
All smallness and rooted criteria are discharged inside the proof. -/
theorem firstStepFamilyQuantitativeSourceBounds_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) : FirstStepFamilyQuantitativeSourceBounds D F c := by
  obtain ⟨u,a,hu,ha,hab,haone,L,T,hrow,C₀,q,hC₀,hq,hinteraction⟩ :=
    firstStepFamilySourceSpatialInteractionRate_of_smallScale_and_externalInputs
      hexistence hparity D F c hc hsmall
  let G := 8*C.rowMass
  have hG : 0 < G := by dsimp [G]; have := C.rowMass_pos; positivity
  let v := freeDimerPressure D.weights/32
  have hv : 0 < v := by have := (fatPatternPositivePressure D.weights).2; dsimp [v]; positivity
  let H := Real.exp (12*a)*(6*Real.exp (2*v)*(firstStepFamilyThinConstant C (2*Real.exp 1*c) u)^2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let cap := v/(8*(G+1))
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hcapeq : cap*(8*(G+1)) = v := div_mul_cancel₀ _ (by positivity)
  let R := min (6*a) (min 1 (cap/(2*(H+1))))
  have hR : 0 < R := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hRone : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hRa : R ≤ 6*a := min_le_left _ _
  have hRc : R ≤ cap/(2*(H+1)) := (min_le_right _ _).trans (min_le_right _ _)
  let κ := 72*Real.exp (2*a)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨a,R,κ*C₀,q,κ*H,ha,hab,haone,hR,hRone,by positivity,hq,by positivity,L,T,?_⟩
  have hsmallrate := (tendsto_order.1 (firstBulkRate_tendsto_zero C₀ q hq)).2 (cap/2) (by positivity)
  filter_upwards [hinteraction,hsmallrate] with β hactual hδsmall
  intro hβ ξ hξ Q member twist htwist ρ hρ hρR J A Afree hA hAfree dout site hinj colour root
  obtain ⟨W,B,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  obtain ⟨hdet,hinter⟩ := hactual hβ ξ hξ Q member W B hgram twist htwist
  let δ := C₀*Real.exp (-q*Real.rpow β (2/5))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδcap : δ ≤ cap/2 := hδsmall.le
  have hρone : ρ ≤ 1 := hρR.trans hRone
  have hρcap : H*ρ ≤ cap/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*(H+1))).mp (hρR.trans hRc)
    nlinarith
  have hbudget : 8*G*(δ+H*ρ) ≤ v := by
    have hle : δ+H*ρ ≤ cap := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8*G)
    nlinarith
  let support := fun p : FirstSourceFiniteInput J => firstTreePatchSupport
    (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2
  let coefficient := firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J
  let activity := firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J)
    L T D member a c coefficient W B
  have htotal (x : HexVertex) :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeSupportActivity support activity S.val * rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
          ENNReal.ofReal (δ+H*ρ) := by
    have he : support = Sum.elim
        (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
        (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val)) := by
      funext p; cases p <;> rfl
    have heact : activity = Sum.elim
        (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L T D member a c
          (fun p => rgPlanarPatternSourceMultiplier p.1 A *
            firstTreeCanonicalInputCoefficient Q D.weights twist p) W B)
        (firstStepFamilySourceCombinedSpatialActivity (fun e : {e // e ∈ J} => Sum.inr e.val)
          L T D member a c (fun e => firstSourceFreeCoefficient D.weights twist Afree e.val) W B) := by
      funext p
      cases p with
      | inl p => rfl
      | inr e => simp [activity,coefficient,firstStepFamilySourceCombinedSpatialActivity,
          firstSourceCombinedCoefficient,firstSourceFiniteInputMap,e.property,Function.comp_def]
    rw [he,heact,firstSourceSupportActivity_sum]
    simp_rw [add_mul,ENNReal.tsum_add]
    have hi := hinter A (fun e => (hA e).trans (hρR.trans hRa)) x
    have hf := firstStepFamilySourceSpatialFree_rooted_bound L T D member a c
      (3*C.ordinaryMass) u v ρ (by positivity) hv.le hρ hρone W B hgram twist htwist J Afree hAfree x
    have hcost : Real.exp (12*a)*(6*Real.exp (2*v)*
        firstStepFamilySourceFreeCost D member (2*Real.exp 1*c) (3*C.ordinaryMass) u)*ρ ≤ H*ρ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (firstStepFamilySourceFreeCost_le D member
            (2*Real.exp 1*c) u (by positivity) hu) (by positivity)) (Real.exp_pos _).le) hρ
    apply (add_le_add hi (hf.trans (ENNReal.ofReal_le_ofReal hcost))).trans_eq
    exact (ENNReal.ofReal_add hδ.le (mul_nonneg hH hρ)).symm
  have hroot (x : HexVertex) : firstTreePatternSeries support activity
      (firstStepFamilyEndpointEdges D (2*a)) x ≤ ENNReal.ofReal (2*(δ+H*ρ)) := by
    apply firstSourcePatternSeries_le_twice_budget _ _ _ v G (δ+H*ρ) hv hG.le (by positivity) hrow _ hbudget x
    intro x
    rw [← firstTreeSupportActivity_rooted_sum]
    exact htotal x
  have hdet' (p : FirstSourceFiniteInput J) (hp : coefficient p ≠ 0) :=
    firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree hdet
      (firstSourceFiniteInputMap J p) hp
  have hroot' := hroot
  simp only [support,firstSourceCombinedPattern_support] at hroot'
  have hb := firstStepFamilySourceCombinedSeries_marked_bound_of_rooted_bound
    (firstSourceFiniteInputMap J) coefficient L T D member a c ha.le C.externalExponent_pos.le
    hab haone hc (D.external_summable member) site hinj colour root
    (3*C.ordinaryMass) u W B hgram hdet' (ENNReal.ofReal (2*(δ+H*ρ))) hroot'
  apply hb.trans_eq
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 18,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(δ+H*ρ)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  dsimp only [κ,δ]
  ring

end TiltedIsing.Impl.RG
