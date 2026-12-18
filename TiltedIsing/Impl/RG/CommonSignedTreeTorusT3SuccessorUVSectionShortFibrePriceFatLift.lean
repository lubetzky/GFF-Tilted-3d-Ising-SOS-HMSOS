-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRegularFatness
import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceFatEnvelope

/-! # Fatness of the kept planar lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical

/-- A kept lift of a nonzero fat torus input is fat at the planar
packing parameters. The kept neighbour chart identifies the canonical
lift up to a single period. -/
theorem uvSectionS8Short_isFat_of_keep_and_torusFatPart
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (R : RGPlanarPattern) (hk : UVSectionKeep D T 0 (.inl R))
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset R : Set HexVertex))
    (hfat : Q.torusFatPart T hT (torusFirstTrees_projectPlanarPattern T R hi) ≠ 0)
    (ε A : {x : ℝ // 0 < x}) (he : D.epsilon β ≤ ε.val) (hA : A.val ≤ D.fatRadius β / 2) :
    IsFat (coveredRegion ((firstNodePattern R).tiles : Set _)) ε A := by
  let q := torusFirstTrees_projectPlanarPattern T R hi
  have hn : (rgTorusPatternSize q : ℝ) < D.cstar * T.scale := by
    have ⟨R', hR', _, hs⟩ := hk.exists
    have hR : R' = R := (Sum.inl.inj hR').symm
    rw [torusFirstStep_projectPlanarPattern_size T R hi]
    exact hR ▸ hs
  let R₀ := D.planarLift T hT q hn
  have hedges : (rgPlanarPatternEdges R).image (rgPlanarEdgeOrbit T) =
      (rgPlanarPatternEdges R₀).image (rgPlanarEdgeOrbit T) :=
    (torusFirstTrees_canonicalLift_edges D T hT ⟨q, hn⟩).symm
  have hchart := uvSection_injOn_of_inBall T (0 : HexCoord)
    (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset R) : Set HexCoord)
    (fun x hx => hk.chart_inBall rfl x (Finset.mem_coe.mp hx))
  obtain ⟨a, ha, _⟩ := torusFirstStep_planarPeriodTranslate_of_liftChart T R R₀ hchart hedges
  have hsupport : (rgPlanarPatternSupportFinset R₀).image (translateHex a.val) =
      rgPlanarPatternSupportFinset R := by
    apply Finset.coe_injective
    rw [Finset.coe_image, rgPlanarPatternSupportFinset_coe, rgPlanarPatternSupportFinset_coe]
    ext z
    change (∃ x, x ∈ rgPlanarPatternSupport R₀.1 ∧ translateHex a.val x = z) ↔
      z ∈ rgPlanarPatternSupport R.1
    constructor
    · rintro ⟨x, ⟨e, he, hx | hx⟩, rfl⟩
      · exact ⟨rgTranslatePlanarEdge a.val e, ha.symm ▸ Set.mem_image_of_mem _ he, Or.inl (congrArg (translateHex a.val) hx)⟩
      · exact ⟨rgTranslatePlanarEdge a.val e, ha.symm ▸ Set.mem_image_of_mem _ he, Or.inr (congrArg (translateHex a.val) hx)⟩
    · rintro ⟨e, he, hz⟩
      obtain ⟨f, hf, rfl⟩ := ha ▸ he
      rcases hz with rfl | rfl
      · exact ⟨f.1, ⟨f, hf, Or.inl rfl⟩, rfl⟩
      · exact ⟨f.2, ⟨f, hf, Or.inr rfl⟩, rfl⟩
  have hf : Q.planarFatPart R₀ ≠ 0 := by
    rwa [(Q.planar_common_bulk T hT q hn).2]
  have hF := firstNodePattern_isFat_of_fat D β hβ ξ hξ R₀
    (Q.planar_fat_support R₀ hf) ε A he hA
  rw [firstNodePattern_region, rgPlanarPattern_region_eq_coverage] at hF ⊢
  rw [← hsupport, coverageRegion_of_translate]
  exact firstIntegration_isFat_image_add hF _

/-- The anchored pressure certificate of a prescribed packing. -/
structure UVSectionS8ShortAnchoredPacking (W : CoefficientRgCompactLiquidWeightSet)
    (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching) (δ : ℝ) where
  epsilon : {x : ℝ // 0 < x}
  radius : {x : ℝ // 0 < x}
  gain : ∀ (i : W.weights) (R : RGPlanarPattern),
    IsFat (coveredRegion ((firstNodePattern R).tiles : Set _)) epsilon radius →
    let patch := vacuumPlanarInputPatch L (packing i) true (.inl R)
    (Fintype.card patch.2.2.Residual : ℝ) ≤ δ * rgPlanarPatternSize R ∧
      Real.exp ((freeDimerPressure i.val - δ) * rgPlanarPatternSize R) ≤
        ‖(selectedPatchMatrix patch.2.2 i.val).det‖

/-- Choose a common packing with the requested planar pressure loss. -/
theorem uvSectionS8Short_anchoredPacking_of_externalInputs
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching),
      Nonempty (UVSectionS8ShortAnchoredPacking W L packing δ) := by
  obtain ⟨ε, A, L, hgain⟩ := firstIntegrationAnchoredFatGain_uniform_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) δ hδ
  choose packing hpacking using fun i : W.weights => hgain i.val
  refine ⟨L, packing, ⟨⟨ε, A, ?_⟩⟩⟩
  intro i R hf
  obtain ⟨n, t, S, hs, _, _, _, hdet, hslots, _⟩ := hpacking i (firstNodePattern R) hf
  rw [firstNodePattern_card] at hdet hslots
  let Price (p : Σ n t, SelectedPatchSupport n t) : Prop :=
    (Fintype.card p.2.2.Residual : ℝ) ≤ δ * rgPlanarPatternSize R ∧
      Real.exp ((freeDimerPressure i.val - δ) * rgPlanarPatternSize R) ≤
        ‖(selectedPatchMatrix p.2.2 i.val).det‖
  exact (congrArg Price hs).mp ⟨hslots, hdet⟩

/-- At low temperature the pressure certificate prices every kept
endpoint on the same packing. -/
theorem uvSectionS8Short_projectedActivityCap_eventually_of_anchoredPacking
    (F : TemperatureIndexedFamily (ℝ × ℝ)) {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    {η M p δ : ℝ} (hη : 0 < η)
    (hp : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (packing : UVSectionS8ShortAnchoredPacking W P.packingSize P.packing δ) :
    let H := 1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
    5 * η + δ * (1 + Real.log H) < p / 2 →
    ∀ᶠ β : ℝ in atTop, ∀ d : UVSectionS8PhysicalDatum (F.slice β) P β,
      d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
      UVSectionS8ShortProjectedActivityCap d η M
        (uvSectionS8ShortPressureActivity d (Real.exp (5 * η) * H) p) := by
  intro H hmargin
  have hgap : 0 < (p / 2 - (5 * η + δ * (1 + Real.log H))) / 2 := by linarith
  have he := (tendsto_order.1 F.epsilon_tendsto_zero).2 _ hgap
  have he' := (tendsto_order.1 F.epsilon_tendsto_zero).2 _ packing.epsilon.property
  have hA := (tendsto_atTop.1 F.fatRadius_tendsto_top) (2 * packing.radius.val)
  filter_upwards [he, he', hA] with β he he' hA
  intro d hy₀ hy₁ hy₂
  apply uvSectionS8Short_projectedActivityCap_of_selectedPacking d hη (hp d.i) hy₀ hy₁ hy₂
    (δ := δ)
  · intro R hi hk hf
    apply packing.gain d.i R
    apply uvSectionS8Short_isFat_of_keep_and_torusFatPart d.Q d.hT R hk hi hf
    · exact he'.le
    · linarith
  · linarith

/-- A fixed pressure floor and spectral bound determine the packing
loss and the rooted thin envelope before selecting the moving member. -/
theorem uvSectionS8Short_anchoredPacking_with_margin
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p M : ℝ} (hp : 0 < p) :
    let η := p / 32
    let H := 1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
    ∃ δ : ℝ, 0 < δ ∧ 5 * η + δ * (1 + Real.log H) < p / 2 ∧
      1 ≤ Real.exp (5 * η) * H ∧
      ∃ (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching),
        Nonempty (UVSectionS8ShortAnchoredPacking W L packing δ) := by
  intro η H
  have hη : 0 < η := by dsimp [η]; positivity
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hlog : 0 < 1 + Real.log H := add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hH)
  let δ := (p / 16) / (1 + Real.log H)
  have hδ : 0 < δ := div_pos (by positivity) hlog
  have hδlog : δ * (1 + Real.log H) = p / 16 := div_mul_cancel₀ _ hlog.ne'
  refine ⟨δ, hδ, ?_, one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hH, ?_⟩
  · rw [hδlog]
    dsimp [η]
    linarith
  · exact uvSectionS8Short_anchoredPacking_of_externalInputs W hexistence hparity hδ

end TiltedIsing.Impl.RG.Packet3
