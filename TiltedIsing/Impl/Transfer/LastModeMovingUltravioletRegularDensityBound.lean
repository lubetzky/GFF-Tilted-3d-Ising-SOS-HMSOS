-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularCarrier
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSum
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import Mathlib.Tactic

/-! # The signed ultraviolet comparison on the regular embedded density -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology

/-- The regular part of the signed moving torus vacuum at a physical
root differs from the regular embedded planar density by the winding
bound. The comparison transfers the actual signs and the logarithmic
factorial and also proves summability on the regular torus carrier
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularDensity_uniform_of_fastBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀) (hCfast : 0 ≤ Cfast) :
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching, ∃ B b a : ℝ, 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (F : DressedDispersionSourceFastFamily)
      (_ : LastModeMovingFastBounds F a₀ C₀ Cfast)
      {ι : Type*} (D : FirstStepFamilyData ι C₁)
      (_ : pressure ≤ freeDimerPressure D.weights),
      let M := matching D.weights
      ∀ {T : RGTorusShape} (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (x : HexCoord) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (c : ℝ),
    let G := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' G
    let threshold := min A.cstar (18 * A.shapeConstant)⁻¹
    let IT := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let Rooted := {p : IT // q x ∈ witnessFirstStepVacuumCells p}
    let R := {p : Rooted // ¬ torusFirstStepImageTorusLarge T threshold p.val}
    let P := {i : WitnessFirstStepEmbeddedVacuumTuple T x //
      ∀ j, (rgPlanarPatternSize (i.val.2 j).1 : ℝ) < threshold * (T.scale : ℝ)}
    let input (r : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern r)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern r) *
          torusFirstTreesInputBaseScalar A β ξ hT D.weights y r *
          torusFirstTreesInputSourceFactor (fun _ => 0) r)
    let torus (i : IT) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => input (i.2 v))) / ((i.1 + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells i).card : ℂ)
    Summable (fun p : R => ‖torus p.val.val‖) ∧
    ‖(∑' p : R, torus p.val.val) -
      ∑' i : P, lastMode_movingPlanarVacuumRootTerm Q L M D member x i.val.val‖ ≤
      B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) := by
  obtain ⟨L, matching, B, b, a, hB, hb, ha, hreg⟩ :=
    lastMode_movingVacuum_regularSum_uniform_of_fastBounds A hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ hCfast
  obtain ⟨_, _, _, _, _, _, hplanar⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor A hexistence hparity pressure hp C₁
  refine ⟨L, matching, B, b, a, hB, hb, ha, ?_⟩
  filter_upwards [hreg, hplanar] with β hreg hplanar
  intro hβ ξ hξ Q F hfast ι D hpressure M T hT cut hcut y hy₀ hy₁ hy₂ z hbare member hkernel x d out c
    G q threshold IT Rooted R P input torus
  let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
  have hs : Summable (fun i => ‖term i‖) :=
    (hplanar hβ ξ hξ Q D hpressure member x L M).1
  let embedded (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    x ∈ witnessFirstStepPlanarVacuumCells i ∧ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
  let planar (i : IT) :=
    let E := torusFirstStep_canonicalTupleFibreEquiv T i.1 i.2
    ∑' g : {g // embedded (E g).val}, term (E g.val).val
  have hp := lastMode_movingPlanarVacuum_regularDensity_eq_fibres_of_summable Q L M D member T x threshold hs
  let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)
  let tp (i : I) : IT := ⟨i.1, fun v => .inl (i.2 v).val⟩
  let Rlim (i : I) := q x ∈ witnessFirstStepVacuumCells (tp i) ∧
    ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)
  let S := {i : I // Rlim i}
  obtain ⟨e, he⟩ := lastMode_movingVacuum_regularRootedEquiv A T x
  let δ := B * Real.exp (-b * Real.rpow β (2 / 5)) *
    Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
  let diff (i : IT) := torus i - planar i
  have hbnd := hreg hβ ξ hξ Q F hfast D hpressure hT cut hcut y hy₀ hy₁ hy₂ z hbare member hkernel x out c
  change (∑' i : I, if Rlim i then ENNReal.ofReal ‖diff (tp i)‖ else 0) ≤ ENNReal.ofReal δ at hbnd
  have hR : (∑' p : R, ENNReal.ofReal ‖diff p.val.val‖) ≤ ENNReal.ofReal δ := by
    rw [← e.tsum_eq (fun p : R => ENNReal.ofReal ‖diff p.val.val‖)]
    have he' (i : S) : (e i).val.val = tp i.val := he i
    simp only [he']
    refine (tsum_subtype {i : I | Rlim i} (fun i => ENNReal.ofReal ‖diff (tp i)‖)).le.trans ?_
    simpa only [Set.indicator_apply, Set.mem_setOf_eq] using hbnd
  have hdif : Summable (fun p : R => ‖diff p.val.val‖) :=
    (torusFirstStep_summable_of_ofReal_le (fun p : R => norm_nonneg (diff p.val.val))
      (ENNReal.ofReal_ne_top (r := δ)) hR).1
  have hf : Summable (fun p : R => ‖planar p.val.val‖) := hp.1
  have htorus : Summable (fun p : R => ‖torus p.val.val‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hdif.add hf)
    have h : diff p.val.val + planar p.val.val = torus p.val.val := sub_add_cancel _ _
    rw [← h]
    exact norm_add_le _ _
  refine ⟨htorus, ?_⟩
  have heq : (∑' i : P, term i.val.val) = ∑' p : R, planar p.val.val := hp.2
  rw [heq, ← htorus.of_norm.tsum_sub hf.of_norm]
  apply (norm_tsum_le_tsum_norm hdif).trans
  change (∑' p : R, ‖diff p.val.val‖) ≤ δ
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hδ,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hdif]
  exact hR

/-- The regular density estimate at one liquid weight. -/
theorem lastMode_movingVacuum_regularDensity_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) :
    ∃ L : ℕ+, ∃ M : Dimers.PlaneHoneycombMatching, ∃ B b a : ℝ, 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {T : RGTorusShape} (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (x : HexCoord) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (c : ℝ),
    let G := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' G
    let threshold := min A.cstar (18 * A.shapeConstant)⁻¹
    let IT := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let Rooted := {p : IT // q x ∈ witnessFirstStepVacuumCells p}
    let R := {p : Rooted // ¬ torusFirstStepImageTorusLarge T threshold p.val}
    let P := {i : WitnessFirstStepEmbeddedVacuumTuple T x //
      ∀ j, (rgPlanarPatternSize (i.val.2 j).1 : ℝ) < threshold * (T.scale : ℝ)}
    let input (r : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern r)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern r) *
          torusFirstTreesInputBaseScalar A β ξ hT D.weights y r *
          torusFirstTreesInputSourceFactor (fun _ => 0) r)
    let torus (i : IT) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => input (i.2 v))) / ((i.1 + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells i).card : ℂ)
    Summable (fun p : R => ‖torus p.val.val‖) ∧
    ‖(∑' p : R, torus p.val.val) -
      ∑' i : P, lastMode_movingPlanarVacuumRootTerm Q L M D member x i.val.val‖ ≤
      B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  let pressure := freeDimerPressure D.weights
  have hp : 0 < pressure := (fatPatternPositivePressure D.weights).2
  obtain ⟨L, matching, B, b, a, hB, hb, ha, h⟩ :=
    lastMode_movingVacuum_regularDensity_uniform_of_fastBounds A hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast hfast.exponent_pos hfast.column_pos hfast.multiplier_nonneg
  refine ⟨L, matching D.weights, B, b, a, hB, hb, ha, ?_⟩
  filter_upwards [h] with β h
  intro hβ ξ hξ Q
  exact h hβ ξ hξ Q F hfast D le_rfl

end TiltedIsing.Impl.Transfer
