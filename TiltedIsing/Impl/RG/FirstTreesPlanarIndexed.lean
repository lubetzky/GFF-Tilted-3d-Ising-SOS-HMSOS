-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalSummation
public import TiltedIsing.Impl.RG.FirstParametersRadius
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # The planar rooted criterion on temperature slices at a prescribed radius

The rooted criterion `firstTreeCanonicalRooted_small_of_externalInputs`
(the proof of Proposition 5.12 [`prop:conditional-first-step`]) chooses its own cutoff radius and holds eventually in `β`
for one fixed admissible family. The torus first step compares the torus
cutoff kernels with the planar ones at the SAME cutoff (Theorem 5.15 [`thm:torus-first-step`]), and
its inputs are the temperature slices of a `TemperatureIndexedFamily`. This file proves the planar criterion in that form: for every cutoff
radius below an explicit threshold `d₀` (which depends only on the weights,
the profile and `c`), with the inputs taken from the slice at the same `β`.

The proof is the proof of the fixed-family criterion, with three changes.
The radius is an input: the ordering of the parameters
(`firstParameters_ordered_of_radiusBound`) only uses `C √d ≤ P/32`, which holds
for every `d ≤ d₀`. The thin envelope constant does not depend on the family
(`firstTreeCanonicalThinEnvelope_fixed_costs_uniform`). The final smallness of
the rooted series is that of the planar diagonal
`TemperatureIndexedFamily.planarDiagonal`, an admissible family with no tori
whose planar data at `β` are those of the slice at `β`, and whose constants are
the family's uniform constants.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The parameter ordering of `firstParameters_ordered_of_radiusBound` at a
prescribed radius `d`: only `C √d ≤ P/32` and `u² = P/16` are used. -/
theorem firstParameters_ordered_atRadius (P C : ℝ) (hP : 0 < P) (hC : 0 ≤ C)
    (A : ℝ → ℝ → ℝ) (u : ℝ) (hu₂ : u^2 = P/16) (d : ℝ) (hCd : C*Real.sqrt d ≤ P/32) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ η ε : ℝ, 0 ≤ η → η ≤ η₀ → ε ≤ ε₀ →
        firstNodeExponent P η ε u C d (A u d) ≤ -P/4 := by
  let B := 1+|Real.log (A u d)|
  have hB : 0 < B := by dsimp [B]; positivity
  let η₀ := P/(16*B)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  refine ⟨η₀,hη₀,P/16,by positivity,?_⟩
  intro η ε hη hη₁ hε
  have hlog : 1/2+Real.log (A u d) ≤ B := by
    dsimp [B]
    linarith [le_abs_self (Real.log (A u d))]
  have hηB : η*(1/2+Real.log (A u d)) ≤ P/16 := by
    calc
      _ ≤ η*B := mul_le_mul_of_nonneg_left hlog hη
      _ ≤ η₀*B := mul_le_mul_of_nonneg_right hη₁ hB.le
      _ = P/16 := by dsimp [η₀]; field_simp
  unfold firstNodeExponent
  nlinarith

/-- `firstTreePaddedThinEnvelope_fixed_costs` with the constant chosen before
the admissible family: the constant `1 + √(1+u²) + (white cost) + (black cost)
+ Cg/u` of its proof does not involve the family. -/
theorem firstTreePaddedThinEnvelope_fixed_costs_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c Cg u : ℝ) (hc : 0 ≤ c) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
    ∀ x y : Fin (rgPlanarPatternSize P) → ℤ × ℤ,
      firstTreePaddedThinEnvelope D ζ radius a c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
        (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  let we := firstNodeWhiteExternalCost D.weights ζ radius a c
  let be := firstNodeOrdinaryBlackCost D.weights ζ radius a c
  have hwe : 0 ≤ we := firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
  have hbe : 0 ≤ be := by
    unfold be firstNodeOrdinaryBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg radius)
  let K := 1+Real.sqrt (1+u^2)+we+be+Cg/u
  have hgu : 0 ≤ Cg/u := (div_pos hCg hu).le
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro F β hβ ξ hξ Q twist htwist P x y
  obtain ⟨R,hR⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
  have hcoeff := (hR D.weights twist htwist P).1
  rw [← (firstTreeSplitCertificate_planar_eq Q R P).1] at hcoeff
  apply firstNode_thin_envelope_le_of_costs _ _ _ _ K (rgFermionThinRate F β) _ hK.le
    (by unfold rgFermionThinRate; positivity)
  · intro i; exact hwe
  · intro i; positivity
  · intro i; exact hbe
  · intro i; positivity
  · intro i
    have hsqrt : 1 ≤ Real.sqrt (1+u^2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have hh := max_le hsqrt (hgram.2.1 (y i))
    dsimp [K]
    linarith
  · intro i
    have hh := hgram.2.2 (.ordinary (x i))
    change ‖B (.ordinary (x i))‖ ≤ Cg/u at hh
    have hm : max 1 ‖B (.ordinary (x i))‖ ≤ 1+Cg/u := max_le (by linarith) (by linarith)
    dsimp [K]
    linarith [Real.sqrt_nonneg (1+u^2)]
  · simpa only [rgPlanarPatternSupportFinset_card,firstTreeCanonicalInputCoefficient,
      Bool.false_eq_true,ite_false] using hcoeff
/-- `firstTreeCanonicalThinEnvelope_fixed_costs` with the constant chosen
before the admissible family. -/
theorem firstTreeCanonicalThinEnvelope_fixed_costs_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstIntegrationCutoff)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (ζ : ℝ × ℝ → ℂ) (radius a c Cg u : ℝ) (hc : 0 ≤ c) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
      firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T (P,false)).2.2
        D ζ radius a c (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) W B ≤
        (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  obtain ⟨K,hK,h⟩ := firstTreePaddedThinEnvelope_fixed_costs_uniform (Ξ := Ξ) D ζ radius a c
    Cg u hc hCg hu W B hgram
  refine ⟨K,hK,?_⟩
  intro F β hβ ξ hξ Q twist htwist P
  let S : SelectedPatchSupport (firstNodePattern P).black.card 0 :=
    selectedPatchIdentitySupport (firstNodePattern P).black (firstNodePattern P).white
      ((selectedPatchPattern_black_card _).trans (selectedPatchPattern_white_card _).symm)
  have hn : (firstNodePattern P).black.card = rgPlanarPatternSize P :=
    (selectedPatchPattern_black_card _).trans (firstNodePattern_card P)
  have hb : ∀ x y : Fin (firstNodePattern P).black.card → ℤ × ℤ,
      firstTreePaddedThinEnvelope D ζ radius a c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
        (K*rgFermionThinRate F β)^(2*(firstNodePattern P).black.card) := by
    rw [hn]
    exact h F β hβ ξ hξ Q twist htwist P
  change firstTreePaddedPatchEnvelope S D ζ radius a c _ W B ≤ _
  rw [firstTreePaddedIdentityEnvelope_eq]
  simpa only [hn] using hb (fun i => selectedPatchFourierCoord (-S.black i))
    (fun i => selectedPatchFourierCoord (-S.white i))
/-- **The planar diagonal of a temperature-indexed family.** An admissible
family with no tori whose planar data at `β` are those of the slice at `β`
(coefficients, thin/fat classes, envelopes, `ε(β)`, the fat radius and the fat
size), with inverse temperatures `{β | β ∈ (slice β).betaRange}` and with the
family's uniform constants `c₀` and `max C₀ 1`. It is a proof device: the
fixed-family smallness theorems applied to it give the indexed smallness of
the planar rooted series. -/
@[expose] noncomputable def TemperatureIndexedFamily.planarDiagonal {Ξ : Type}
    [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ) : RGAdmissible Ξ where
  parameterRange := family.parameterRange
  parameterRange_compact := by
    rw [← family.parameterRange_eq 0]
    exact (family.slice 0).parameterRange_compact
  betaRange := {β | β ∈ (family.slice β).betaRange}
  beta_positive := fun β hβ => (family.slice β).beta_positive β hβ
  tori := ∅
  shapeConstant := 1
  shapeConstant_pos := one_pos
  bounded_shape := fun T hT => absurd hT (Set.notMem_empty T)
  diagonalTori := ∅
  contains_diagonal := fun nΘ h => absurd h (Set.notMem_empty nΘ)
  planarCoefficient := fun β ξ P => (family.slice β).planarCoefficient β ξ P
  torusCoefficient := fun _ _ _ _ _ => 0
  planar_translation_invariant := by
    intro β hβ ξ hξ P Q h
    exact (family.slice β).planar_translation_invariant β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P Q h
  torus_translation_invariant := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torusWeight_positive := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  c₀ := family.c₀
  C₀ := max family.C₀ 1
  c₀_pos := family.c₀_pos
  C₀_pos := lt_max_of_lt_right one_pos
  epsilon := fun β => (family.slice β).epsilon β
  epsilon_pos := fun β hβ => (family.slice β).epsilon_pos β hβ
  epsilon_tendsto_zero := family.epsilon_tendsto_zero
  fatRadius := fun β => (family.slice β).fatRadius β
  fatRadius_pos := fun β hβ => (family.slice β).fatRadius_pos β hβ
  fatRadius_tendsto_top := family.fatRadius_tendsto_top
  fatSize := fun β => (family.slice β).fatSize β
  fatSize_lower := by
    intro β hβ
    have hβ₀ : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
    exact (mul_le_mul_of_nonneg_right (family.c₀_bound β hβ) hβ₀).trans
      ((family.slice β).fatSize_lower β hβ)
  planarThin := fun β => (family.slice β).planarThin β
  planarFat := fun β => (family.slice β).planarFat β
  planar_classified := by
    intro β hβ ξ hξ P
    exact (family.slice β).planar_classified β hβ ξ (by rw [family.parameterRange_eq]; exact hξ) P
  torusThin := fun _ _ _ _ _ => True
  torusFat := fun _ _ _ _ _ => True
  torus_classified := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  planarThinEnvelope := fun β => (family.slice β).planarThinEnvelope β
  planarFatEnvelope := fun β => (family.slice β).planarFatEnvelope β
  torusThinEnvelope := fun _ _ _ _ _ => 0
  torusFatEnvelope := fun _ _ _ _ _ => 0
  planar_fat_envelope_support := by
    intro β hβ ξ hξ P h
    exact (family.slice β).planar_fat_envelope_support β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P h
  torus_fat_envelope_support := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  planar_envelopes_nonneg := by
    intro β hβ ξ hξ P
    exact (family.slice β).planar_envelopes_nonneg β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P
  planar_coefficient_envelope := by
    intro β hβ ξ hξ P
    exact (family.slice β).planar_coefficient_envelope β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P
  planar_thin_envelope := by
    intro β hβ ξ hξ P
    refine ((family.slice β).planar_thin_envelope β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P).trans (Real.exp_le_exp.mpr ?_)
    have hβ₀ : 0 ≤ Real.rpow β (2/5) :=
      Real.rpow_nonneg ((family.slice β).beta_positive β hβ).le _
    have hm := mul_le_mul_of_nonneg_right (family.c₀_bound β hβ) hβ₀
    have hs : (0 : ℝ) ≤ (rgPlanarPatternSize P : ℝ) := Nat.cast_nonneg _
    nlinarith
  planar_fat_envelope := by
    intro β hβ ξ hξ P
    exact (family.slice β).planar_fat_envelope β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P
  planar_thin_root_count := by
    intro β hβ ξ hξ root m
    refine ((family.slice β).planar_thin_root_count β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) root m).trans ?_
    exact pow_le_pow_left₀ (family.slice β).C₀_pos.le
      ((family.C₀_bound β hβ).trans (le_max_left _ _)) m
  planar_fat_size := by
    intro β hβ ξ hξ P h
    exact (family.slice β).planar_fat_size β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P h
  planar_fat_shape := by
    intro β hβ ξ hξ P h
    exact (family.slice β).planar_fat_shape β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) P h
  planar_fat_root_count := by
    intro β hβ ξ hξ root m
    exact (family.slice β).planar_fat_root_count β hβ ξ
      (by rw [family.parameterRange_eq]; exact hξ) root m
  torus_envelopes_nonneg := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torus_coefficient_envelope := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torus_thin_envelope := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torus_fat_envelope := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torus_thin_root_count := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torus_fat_size := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torus_fat_shape := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  torus_fat_root_count := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)
  cstar := 1
  cstar_pos := one_pos
  planarLift := fun T hT => absurd hT (Set.notMem_empty T)
  planarLift_projects := fun T hT => absurd hT (Set.notMem_empty T)
  planarLift_size := fun T hT => absurd hT (Set.notMem_empty T)
  common_bulk_coefficients := by
    intro β _ ξ _ T hT
    exact absurd hT (Set.notMem_empty T)

/-- The thin activity of a slice at its own inverse temperature is at most
the thin activity of the planar diagonal (`c₀` of the slice is at least the
family's `c₀`). -/
theorem firstTreeThinPatternActivity_slice_le_planarDiagonal {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (β : ℝ) (hβ : β ∈ (family.slice β).betaRange)
    (K : ℝ) (hK : 0 ≤ K) (P : RGPlanarPattern) :
    firstTreeThinPatternActivity (family.slice β) β K P ≤
      firstTreeThinPatternActivity family.planarDiagonal β K P := by
  unfold firstTreeThinPatternActivity rgFermionThinRate
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (mul_nonneg hK (Real.exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.exp_le_exp.mpr
  have hβ₀ : 0 ≤ Real.rpow β (2/5) :=
    Real.rpow_nonneg ((family.slice β).beta_positive β hβ).le _
  have hm := mul_le_mul_of_nonneg_right (family.c₀_bound β hβ) hβ₀
  change -(family.slice β).c₀ * Real.rpow β (2/5) / 2 ≤ -family.c₀ * Real.rpow β (2/5) / 2
  linarith

/-- **The planar rooted criterion on temperature slices at a prescribed
radius** (the proof of Proposition 5.12 [`prop:conditional-first-step`], in the form used at Theorem 5.15 [`thm:torus-first-step`]). There are `u > 0`
and a radius threshold `d₀ > 0`, depending only on `w`, `ζ` and `c`, such that
for every actual cutoff `D` with weights `w`, profile `ζ` and radius at most
`d₀` the conclusion of `firstTreeCanonicalRooted_small_of_externalInputs`
holds at the radius `D.d`, with the inputs at inverse temperature `β` taken
from the slice `family.slice β`. The honeycomb-parity and free-liquid inputs are the only
literature premises. -/
theorem firstTreeCanonicalRooted_small_indexed_radius_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (family : TemperatureIndexedFamily Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d₀ : ℝ, 0 < u ∧ 0 < d₀ ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 ≤ d₀ →
      FirstParametersUsesProfile D ζ →
      ∃ b : ℝ, 0 < b ∧
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : ℝ, 0 < a ∧ 2*a ≤ b ∧ 2*a ≤ 1 ∧
      Summable (fun z => firstIntegrationSpatialWeight b z*
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z‖) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, let F := family.slice β
      ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ x : HexVertex,
      firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun D.d.1 b a c W B)
        (firstTreeFastEndpointEdges D (2*a)) x ≤ ENNReal.ofReal ε := by
  let c' := 2*Real.exp 1*c
  have hc' : 0 ≤ c' := by positivity
  obtain ⟨C,c₀,hC,hc₀,henvelope⟩ := firstTree_uniformPaddedPatchEnvelope
    w ζ.gevrey ζ.support ζ.plateau c' hc'
  obtain ⟨Ce,ce,hCe,hce,hcost⟩ := firstBalanceExternalCosts
    w ζ.gevrey ζ.support ζ.plateau
  let Cg := 3*(1+fatPatternGramConstant w)
  have hCg : 0 < Cg := by
    dsimp [Cg]
    linarith [fatPatternGramConstant_nonneg w]
  have hP : 0 < freeDimerPressure w := (fatPatternPositivePressure w).2
  let u := Real.sqrt (freeDimerPressure w/16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u^2 = freeDimerPressure w/16 := Real.sq_sqrt (by positivity)
  let r := freeDimerPressure w/(32*(C+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hangle := (liquidRootAngles_mem_Ioo w).1.1
  have hbdry := firstIntegrationBoundaryScale_pos w
  let d₀ := min (min (1/4) (min (liquidRootAngle₁ w/4) (firstIntegrationBoundaryScale w/8))) (r^2)
  have hd₀ : 0 < d₀ :=
    lt_min (lt_min (by norm_num) (lt_min (by positivity) (by positivity))) (by positivity)
  refine ⟨u, d₀, hu, hd₀, ?_⟩
  intro D hw hD hprofile
  have hd : 0 < D.d.1 := D.d.2
  have hd₁ : D.d.1 ≤ 1/2 :=
    hD.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num)))
  have hdsmall : D.d.1 ≤ min (liquidRootAngle₁ w/4) (firstIntegrationBoundaryScale w/8) :=
    hD.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsd : Real.sqrt D.d.1 ≤ r := (Real.sqrt_le_iff).mpr ⟨hr.le, hD.trans (min_le_right _ _)⟩
  have hCd : C*Real.sqrt D.d.1 ≤ freeDimerPressure w/32 := by
    calc
      C*Real.sqrt D.d.1 ≤ C*r := mul_le_mul_of_nonneg_left hsd hC
      _ ≤ (C+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = freeDimerPressure w/32 := by dsimp [r]; field_simp
  obtain ⟨η,hη,ε₀,hε₀,hmargin⟩ := firstParameters_ordered_atRadius (freeDimerPressure w) C hP hC
    (fun u d => 1+Cg/u+C/Real.sqrt d) u hu₂ D.d.1 hCd
  set d := D.d.1 with hdd
  let b := min (1/2) ((min c₀ ce)*Real.sqrt d/4)
  have hmin : 0 < min c₀ ce := lt_min hc₀ hce
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb₁ : b ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hbd : b < (min c₀ ce)*Real.sqrt d/2 := by
    have h := min_le_right (1/2 : ℝ) ((min c₀ ce)*Real.sqrt d/4)
    have hpos : 0 < (min c₀ ce)*Real.sqrt d := by positivity
    dsimp [b]
    linarith
  have hbd₀ : b < c₀*Real.sqrt d/2 := hbd.trans_le (by gcongr; exact min_le_left _ _)
  have hbde : b < ce*Real.sqrt d/2 := hbd.trans_le (by gcongr; exact min_le_right _ _)
  obtain ⟨hsum,_,_⟩ := hcost d b hd hd₁ hb.le hb₁ hbde
  obtain ⟨W,B,hgram,_⟩ := firstParameters_uniformGram D u hu
  have hgram' : CorrectGramRepresentation D Cg u W B := by
    simpa only [hw] using hgram
  obtain ⟨εg,R,L,T,hgain⟩ := firstIntegrationAnchoredFatGain_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) w η hη
  have hboundary : D.d.val < firstIntegrationBoundaryScale D.weights := by
    rw [hw]
    change d < _
    linarith [hdsmall.trans (min_le_right _ _)]
  obtain ⟨e,G,he,hG,hrow⟩ := firstTreeFastWeightedEdges_finite D hboundary
  obtain ⟨a,ha,haedge,hares,ha₁⟩ := firstTreeSpatialExponent_exists
    (min e (min b 1)) (freeDimerPressure w/4)
      (lt_min he (lt_min hb zero_lt_one)) (by positivity)
  have hae : 2*a ≤ e := haedge.trans (min_le_left _ _)
  have hab : 2*a ≤ b := haedge.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haone : 2*a ≤ 1 := haedge.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,hK,hthin⟩ := firstTreeCanonicalThinEnvelope_fixed_costs_uniform (Ξ := Ξ) D L T
    ζ.toFun d b c' Cg u hc' hCg hu W B hgram'
  refine ⟨b, hb, W, B, hgram', L, T, a, ha, hab, haone, ?_, ?_⟩
  · simpa only [hw] using hsum
  intro ε hε
  have hrow' (x : HexVertex) :
      (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal (4*G) := by
    apply (ENNReal.tsum_le_tsum (fun y => firstTreeFastEndpointEdges_mono D hae x y)).trans
    exact firstTreeFastEndpointEdges_row_le D e G hG.le hrow x
  have hP2 : 0 < freeDimerPressure w/2 := by positivity
  have heps : ∀ᶠ β in atTop, (family.slice β).epsilon β < min εg.val ε₀ :=
    (tendsto_order.1 family.epsilon_tendsto_zero).2 _ (lt_min εg.property hε₀)
  have hrad : ∀ᶠ β in atTop, 2*R.val ≤ (family.slice β).fatRadius β :=
    (tendsto_atTop.1 family.fatRadius_tendsto_top) _
  filter_upwards [heps, hrad, firstTreeAdmissiblePatternSeries_small_of_row
    family.planarDiagonal (K*Real.exp (6*a)) (freeDimerPressure w/2) hP2
    (firstTreeFastEndpointEdges D (2*a)) (4*G) (by positivity) hrow' ε hε]
    with β heps hrad hseries
  intro F hβ ξ hξ Q twist htwist
  have hfatsel (P : RGPlanarPattern) (hactive : Q.planarFatPart P ≠ 0) :
      ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
        (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) =
          firstIntegrationCanonicalData L (firstNodePattern P) T ∧
        n = rgPlanarPatternSize P ∧
        (selectedPatchMatrix S D.weights).det ≠ 0 ∧
        firstTreePaddedPatchEnvelope S D ζ.toFun d b c'
          (((Q.planarFatPart P : ℝ) : ℂ)*
            ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient D.weights twist e)
          W B ≤ Real.exp ((-freeDimerPressure w/4)*(2*n)) := by
    obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
    have hQ' := (hQ₀ D.weights twist htwist P).2
    rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hQ'
    have hfat := firstNodePattern_isFat_of_fat F β hβ ξ hξ P
      (Q.planar_fat_support P hactive) εg R (heps.le.trans (min_le_left _ _)) (by linarith)
    obtain ⟨n,t,S,heq,hn,_,_,hdet,_,hcount⟩ := hgain (firstNodePattern P) hfat
    have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
    have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) := by
      rw [← hn] at hcount
      nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    have hdet0 : (selectedPatchMatrix S D.weights).det ≠ 0 :=
      selectedPatchMatrix_det_ne_zero_of_gain S D.weights _ (by simpa only [hw] using hdet)
    refine ⟨n,t,S,heq,hsize,hdet0,?_⟩
    have hbound := henvelope D hw Cg u hCg hu W B hgram' d b hd hd₁ hb.le hb₁ hbd₀
      n t S (freeDimerPressure w) η (F.epsilon β)
      (((Q.planarFatPart P : ℝ) : ℂ)*
        ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient D.weights twist e)
      hcount' (by
        simpa only [rgPlanarPatternSupportFinset_card, ← hsize, Nat.cast_mul, Nat.cast_ofNat]
          using hQ') (by
        simpa only [hw, ← hn] using hdet)
    rw [hw] at hbound ⊢
    apply hbound.trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hmargin η (F.epsilon β) hη.le le_rfl (heps.le.trans (min_le_right _ _))
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨P,label⟩ hcoef
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]
      simp
    · have hactive : Q.planarFatPart P ≠ 0 := by
        intro he
        apply hcoef
        simp [firstTreeCanonicalInputCoefficient,he]
      obtain ⟨n,t,S,heq,hn,hdet,_⟩ := hfatsel P hactive
      let det := fun data : Σ n t, SelectedPatchSupport n t =>
        (selectedPatchMatrix data.2.2 D.weights).det
      change det ⟨n,t,S⟩ ≠ 0 at hdet
      rw [heq] at hdet
      exact hdet
  have ht (P : RGPlanarPattern) :
      firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d b a c W B (P,false) ≤
        firstTreeThinPatternActivity family.planarDiagonal β (K*Real.exp (6*a)) P :=
    (firstTreeCanonicalThinActivity_le_of_envelope Q L T D twist ζ.toFun d b a c K W B P
      (hthin F β hβ ξ hξ Q twist htwist P)).trans
      (firstTreeThinPatternActivity_slice_le_planarDiagonal family β hβ _ (by positivity) P)
  have hf (P : RGPlanarPattern) :
      firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d b a c W B (P,true) ≤
        firstTreeFatPatternActivity family.planarDiagonal β ξ (freeDimerPressure w/2) P := by
    apply firstTreeCanonicalFatActivity_le_of_envelope Q L T D twist ζ.toFun d b a c
      (freeDimerPressure w) W B hares P
    intro hactive
    exact firstTreeCanonicalFatEnvelope_of_packed_bound Q L T D twist ζ.toFun d b
      c' (freeDimerPressure w) W B P
      (by
        obtain ⟨n,t,S,heq,hn,_,hle⟩ := hfatsel P hactive
        exact ⟨n,t,S,heq,hn,hle⟩)
  have hξ' : ξ ∈ family.planarDiagonal.parameterRange := by
    change ξ ∈ family.parameterRange
    rw [← family.parameterRange_eq β]
    exact hξ
  exact (firstTreeCanonicalPatternSeries_le _ family.planarDiagonal β (K*Real.exp (6*a)) ξ
    (freeDimerPressure w/2) ht hf _ x).trans (hseries hβ ξ hξ' x)
end TiltedIsing.Impl.RG

/-! ## Statement — `firstTreeCanonicalRooted_small_indexed_radius_of_externalInputs`

* Source: the proof of Proposition 5.12 [`prop:conditional-first-step`] (the actual thin/fat rooted criterion of the first
 integration), in the form used by `thm:torus-first-step` at Theorem 5.15 [`thm:torus-first-step`], where
 the torus and planar first-step kernels are compared at one cutoff; the
 temperature slices are those (`TemperatureIndexedFamily`).
 Proof structure, not a source node.
* Lean statement: `∃ u d₀, 0 < u ∧ 0 < d₀ ∧ ∀ D, D.weights = w → D.d.1 ≤ d₀ →
 FirstParametersUsesProfile D ζ → ∃ b > 0, ∃ W B, CorrectGramRepresentation D
 (3(1+C_fat)) u W B ∧ ∃ L T a, 0 < a ∧ 2a ≤ b ∧ 2a ≤ 1 ∧ (summability at b) ∧
 ∀ ε > 0, ∀ᶠ β, ∀ hβ ξ hξ (Q: certificate of family.slice β) twist, unit twist →
 (nonzero coefficient ⇒ nonzero selected determinant) ∧ ∀ x, rooted series ≤ ε`.
* Quantifier order: `u, d₀` depend only on `w, ζ, c` (external inputs fixed); the
 cutoff `D` is arbitrary with radius `≤ d₀`; `b, W, B, L, T, a` depend on `D`;
 `ε` before `β`; the certificate and twist after `β`.
* Constants: the thin constant `K e^{6a}` is uniform over all admissible
 families (`firstTreeCanonicalThinEnvelope_fixed_costs_uniform`); the smallness
 in `β` is that of `family.planarDiagonal` (uniform `c₀`, `max C₀ 1`, and the
 diagonal `ε(β)`, fat radius).
* Premises: the free-liquid and honeycomb-parity inputs (`hexistence`, `hparity`); no other.
-/
