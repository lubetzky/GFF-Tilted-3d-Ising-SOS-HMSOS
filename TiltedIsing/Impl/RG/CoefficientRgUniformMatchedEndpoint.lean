-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
public import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalEndpoint
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.MovingFirstIntegrationCoefficientBounds
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
import Mathlib.Tactic

/-! # A compact-uniform endpoint bound for the physical first integration -/

public section

namespace TiltedIsing.Impl.RG

open Classical Dimers Filter Grassmann Lozenge
open scoped ENNReal Topology

/-- The rooted tree series has a common rate for any spatial kernel
with the same row budget. -/
theorem firstTreeAdmissiblePatternSeries_rate_uniform_of_row
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K pressure : ℝ) (hP : 0 < pressure)
    (G : ℝ) (hG : 0 < G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ξ ∈ F.parameterRange →
      ∀ k : HexVertex → HexVertex → ℝ≥0∞,
      (∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) → ∀ x : HexVertex,
        firstTreePatternSeries
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ pressure) k x ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2/5))) := by
  obtain ⟨C,c,hC,hc,hinput⟩ := firstTreeInputSupportActivity_rate F K pressure hP
  let u := pressure/16
  let δ (β : ℝ) := C * Real.exp (-c * Real.rpow β (2/5))
  have hu : 0 < u := by dsimp [u]; positivity
  have hsmall : ∀ᶠ β : ℝ in atTop, δ β < u/(8*(G+1)) :=
    (firstBulkRate_tendsto_zero C c hc).eventually
      (gt_mem_nhds (show 0 < u/(8*(G+1)) by positivity))
  refine ⟨2*C,c,by positivity,hc,?_⟩
  filter_upwards [hinput,hsmall] with β hb hβsmall
  intro hβ ξ hξ k hrow x
  let k' := fun x y => k (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  have hrow' (x : HexVertex) : (∑' y, k' x y) ≤ ENNReal.ofReal G := by
    exact (firstTreePatchVertexEquiv.tsum_eq (fun y => k (firstTreePatchVertexEquiv x) y)).le.trans
      (hrow (firstTreePatchVertexEquiv x))
  rw [firstTreePatternSeries_image, firstTreePatternSeries_eq_supportSeries,
    firstTreeInputPatternActivity_pushforward]
  have hd : 0 ≤ δ β := by dsimp [δ]; positivity
  have hδ : 4*(G*δ β/u) ≤ 1/2 := by
    have hprod := (lt_div_iff₀ (show 0 < 8*(G+1) by positivity)).mp hβsmall
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    nlinarith
  have hq : 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have he := ENNReal.ofReal_le_ofReal hδ
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hu,
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    norm_num at he ⊢
    exact he
  unfold firstTreeLabelledSupportSeries
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*
        (4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))^r :=
      ENNReal.tsum_le_tsum (fun r => firstTreeLabelledSupportOrder_bound r _ _ u hu _ _
        hrow' (hb hβ ξ hξ) (firstTreePatchVertexEquiv.symm x))
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*((2 : ℝ≥0∞)⁻¹)^r :=
      ENNReal.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (a := 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))
        (b := (2 : ℝ≥0∞)⁻¹) (by positivity) hq r) bot_le)
    _ = 2 * ENNReal.ofReal (δ β) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
    _ = _ := by
      rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [δ]
      rw [mul_assoc]

/-- A common bound on the compact moving classes controls the signed
first-step support coefficient with a rate fixed before both the
temperature and class. Pairing it with the corrected ordered lift gives
the physical endpoint estimate (Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingFirstStep_anchoredRate_uniform_of_spatialInputs
    [LinearOrder FieldOccurrence]
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ} (hc : 0 < c)
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∃ (a : {x : ℝ // 0 < x}) (Cd cd : ℝ), 0 < Cd ∧ 0 < cd ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ, ∀ i (y : α i),
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        anchoredKernelNorm (movingFirstStepSignedKernel Q (K i) L T 1 sites y) a ⟨c, hc⟩ ≤
          ENNReal.ofReal (Cd * Real.exp (-cd * Real.rpow β (2 / 5))) := by
  obtain ⟨u, a, H, hu, ha, hae, ha₁, _, L, T, _, hrow, hdom⟩ :=
    coefficientRgCanonicalDomination_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  let P := P₀ / 2
  have hP : 0 < P := half_pos h.numerical.pressure_pos
  obtain ⟨E, cd, hE, hcd, hrate⟩ :=
    firstTreeAdmissiblePatternSeries_rate_uniform_of_row F.bulkDiagonal H P hP
      (8 * max 1 R) (by positivity)
  let A : {x : ℝ // 0 < x} := ⟨a, ha⟩
  let degree : {x : ℝ // 0 < x} := ⟨c, hc⟩
  refine ⟨A, 36 * Real.exp (2 * a) * E, cd, by positivity, hcd, ?_⟩
  filter_upwards [hdom, hrate] with β hdom hrate
  intro hβ ξ hξ Q i y L' T' sites
  let D := K i
  let δ := ENNReal.ofReal (E * Real.exp (-cd * Real.rpow β (2 / 5)))
  have hbudget : 2 * (δ * (18 * ENNReal.ofReal (Real.exp (2 * a)))) =
      ENNReal.ofReal ((36 * Real.exp (2 * a) * E) * Real.exp (-cd * Real.rpow β (2 / 5))) := by
    have hδ : 0 ≤ E * Real.exp (-cd * Real.rpow β (2 / 5)) := by positivity
    calc
      _ = ENNReal.ofReal (2 * ((E * Real.exp (-cd * Real.rpow β (2 / 5))) *
            (18 * Real.exp (2 * a)))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hδ,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18)]
        norm_num only [ENNReal.ofReal_ofNat] <;> rfl
      _ = _ := congrArg ENNReal.ofReal (by ring)
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet, hthin, hfat⟩ := hdom hβ ξ hξ Q i y W B hgram (fun _ => 1) (by simp)
  have hroot (x : HexVertex) :=
    (firstTreeCanonicalPatternSeries_le
      (firstStepFamilyCanonicalNodeActivity Q L (T i) D y (fun _ => 1) a c W B)
      F.bulkDiagonal β H ξ P hthin hfat _ x).trans
      (hrate (F.bulkDiagonal_mem_betaRange hβ) ξ (F.mem_parameterRange_of_slice hξ)
        (firstStepFamilyEndpointEdges D (2 * a))
        (fun x => (hrow i x).trans
          (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right 1 R))) x)
  rw [movingFirstStepSignedKernel_packing_independent Q D L L' (T i) T' 1 sites y]
  apply movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L (T i) D y sites A degree _
    ENNReal.ofReal_ne_top
  intro n root
  let site := firstTreeWindowSite sites n
  let colour := fun j => (firstTreeWindowOutput sites n j).1
  have hinj : Function.Injective site := sites.injective.comp Fin.val_injective
  have he : (fun j => (colour j, firstTreeOutputCoordinate site j)) =
      firstTreeWindowOutput sites n := by
    funext j
    exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  rw [← he, ← hbudget]
  exact (ENNReal.tsum_le_tsum (fun j =>
    (firstStepFamilySourceSeries_markedNorm_eq Q L (T i) D y (fun _ => 1) a c site
      (fun j => (colour j, firstTreeOutputCoordinate site j)) root hdet j).le)).trans
    (firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L (T i) D y (fun _ => 1)
      A degree ha.le (C i).externalExponent_pos.le (hae.trans (h.external_exponent i)) ha₁
      hc.le (D.external_summable y) site hinj colour root (3 * (C i).ordinaryMass) u W B hgram δ hroot)

/-- The endpoint and ordinary jet bounds at the same outer scale. -/
@[expose] def CoefficientRgMovingEndpointBoundsAt (W : RenormalizedQuasiparticleInteraction)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) (ρ d : ℝ) : Prop :=
  conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤ ENNReal.ofReal d ∧
    W.toJetKernel.normAt κ.val ρ s.val ≤ ENNReal.ofReal d ∧ W.toJetKernel.FiniteAt κ.val ρ s.val

/-- Bound the endpoint of a fixed corrected lattice lift by the rate for
its original signed support coefficient. -/
theorem coefficientRgMovingEndpointBoundsAt_of_anchored
    [LinearOrder FieldOccurrence] (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (a c : {x : ℝ // 0 < x})
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) (η ρ d : ℝ)
    (hs : s.val ≤ 1) (hη : 0 < η) (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hd : anchoredKernelNorm K a c ≤ ENNReal.ofReal d) :
    CoefficientRgMovingEndpointBoundsAt W ε s κ ρ
      ((16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) * d) := by
  let B := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hle : ENNReal.ofReal B * anchoredKernelNorm K a c ≤ ENNReal.ofReal (B * d) :=
    (mul_le_mul_right hd (ENNReal.ofReal B)).trans_eq (ENNReal.ofReal_mul hB).symm
  have hE : conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤ ENNReal.ofReal (B * d) := by
    rw [movingFirstStepPhysical_endpointNorm_eq_of_reflectedLattice W K hW]
    exact (initialEndpoint_norm_le K W.fermiPoint ε s κ η a c hs hη hmargin hc).trans hle
  have hN := (W.toJetKernel.normAt_le_initialMomentNorm κ.val ρ s.val s.property.le).trans
    ((W.initialMomentNorm_le_endpointNorm ε s κ ρ hρ hρε).trans hE)
  exact ⟨hE, hN, hN.trans_lt ENNReal.ofReal_lt_top⟩

/-- On the whole compact class the corrected moving interaction is finite in
one outer-chart endpoint norm. The same spatial reserve, degree reserve
and temperature amplitude are used for every Fermi chart of the class. -/
theorem coefficientRgMovingFirstStep_endpointRate_uniform_of_spatialInputs
    [LinearOrder FieldOccurrence]
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    (s : {x : ℝ // 0 < x}) (hs : s.val ≤ 1) (ε : ConditionalRGDegreeParameter)
    {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) (4 / ε.val) P₀ d G E a₀ M R) :
    ∃ (a κ : {x : ℝ // 0 < x}) (Cd cd : ℝ), 0 < Cd ∧ 0 < cd ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ, ∀ i (y : α i),
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
        ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (K i) L T 1 sites y) a c ≠ ⊤,
        ∀ (p : Fin 2 → ℝ × ℝ) (r : {x : ℝ // 0 < x})
          (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
          (ρ : ℝ), 0 ≤ ρ → ρ ≤ ε.val⁻¹ →
          CoefficientRgMovingEndpointBoundsAt
            (movingFirstStepPhysicalInteraction Q L T (K i) y sites a c r p hp hK)
            ε s κ ρ (Cd * Real.exp (-cd * Real.rpow β (2 / 5))) := by
  let c : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
  obtain ⟨a, Cd, cd, hCd, hcd, hrate⟩ :=
    coefficientRgMovingFirstStep_anchoredRate_uniform_of_spatialInputs
      hexistence hparity K F c.property h
  obtain ⟨hκ, hη, hmargin⟩ := initialEndpoint_spatialChoices a.val s.val a.property s.property hs
  let κ : {x : ℝ // 0 < x} := ⟨a.val / 8, hκ⟩
  let η := a.val / 2
  let B := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity [s.property]
  refine ⟨a, κ, B * Cd, cd, mul_pos hB hCd, hcd, ?_⟩
  filter_upwards [hrate] with β hrate
  intro hβ ξ hξ Q i y L T sites c'
  have hsmall := hrate hβ ξ hξ Q i y L T sites
  have hK := (hsmall.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hK, ?_⟩
  intro p r hp ρ hρ hρε
  let S := movingFirstStepSignedKernel Q (K i) L T 1 sites y
  let W := movingFirstStepPhysicalInteraction Q L T (K i) y sites a c' r p hp hK
  have hm : 4 / ε.val ≤ c'.val := le_rfl
  have h := coefficientRgMovingEndpointBoundsAt_of_anchored W S (fun _ _ _ => rfl)
    a c' ε s κ η ρ _ hs hη hmargin hm hρ hρε hsmall
  exact (mul_assoc B Cd (Real.exp (-cd * Real.rpow β (2 / 5)))).symm ▸ h

end TiltedIsing.Impl.RG
