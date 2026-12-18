-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeF54SampledTrimSpatialReserve
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
public import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.TorusFirstStepImageMIAssembly
public import TiltedIsing.Impl.RG.WitnessMovingDiagMonoCutoff
public import TiltedIsing.Impl.RG.WitnessMovingDiagShapeAux
import Mathlib.Tactic

/-! # The physical planar chart error with spatial reserve on the diagonal slices (port of `lastMode_movingUltraviolet_physicalPlanarChartError_with_spatialReserve`; the slice threshold enters through the monotone forms of `...MonoCutoff`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Compare the full periodized planar image, expressed with the original
physical field normalization, to the regular projected bulk chart.
The image and the projection use the same quotient lifts, external
weights and leg gauges (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingUltraviolet_physicalPlanarChartError_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : {x : ℝ // 0 < x}) :
    ∃ (aB cB B rate : ℝ), 0 < aB ∧ 0 < cB ∧ 0 < B ∧ 0 < rate ∧
    aB = lastMode_planarSpatialReserve pressure C₀ / 2 ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r.val) * Real.sqrt C.scale ≤ pressure / 32 →
    ∀ (member : ι) (sites : ℕ ≃ HexCoord)
      (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
    ∀ (p₀ : Fin 2 → ℝ × ℝ)
      (cut : TorusFirstStepCutoff) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p₀ (torusFirstStepOrientationCharacter y)⁻¹
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern (F.slice β) T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      (F.slice β).planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P.val j)
    let c U := ∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r.val out sites U /
        ((m + 1).factorial : ℂ)
    let b j := (out j).2
    let pos j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff (U : Finset (Fin (2 * d))) :=
      (if (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
        then c U else 0) * ∏ i, weight (b (U.orderEmbOfFin rfl i))
    let K := lastMode_ultravioletGroupedSiteRows b pos coeff
    (∀ n (q : TorusFirstStepImageRow Γ n),
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q z‖)) →
    ∀ (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r.val → κ * Real.sqrt s ≤ aB →
    let planar := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p₀
      (movingFirstStepSignedKernel Q D L M r.val sites member)
    finiteVolumeJetRowNorm Λ (fun n α x => planar n α x -
      finiteVolumeBBFAlternatingRow Λ τ
        (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5))))) := by
  let cutoff := min F.cstar (18 * F.shapeConstant)⁻¹
  have hcut : 0 < cutoff :=
    lt_min F.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) hHpos))
  obtain ⟨aB, cB, B, rate, haB, hcB, hB, hrate, hReserve, hbulk⟩ :=
    lastMode_movingPhysicalBulkRow_regularInjectiveError_with_spatialReserve_mono_diag F hexistence hparity pressure hp C₀ r.val r.property.le cutoff hcut
  refine ⟨aB, cB, B, rate, haB, hcB, hB, hrate, hReserve, ?_⟩
  filter_upwards [hbulk] with β hbulk
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y p₀ cut d out Γ Λ τ Regular p hi c b pos
    v nsite fourier rB rW weight coeff K hsum κ ρ s hρ hs hradius ha planar
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  let cutoffβ := min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹
  let bulk n := torusFirstStepImagePhysicalBulkRow T y
    (movingFirstStepSignedKernel Q D L M r.val sites member) n
  let regular n (q : TorusFirstStepImageRow Γ n) :=
    if Function.Injective (torusFirstStepImageRowGenerator T n q) then
      ∑' j : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))),
        if torusFirstStepImageTorusLarge T cutoffβ j then 0 else
          ∑' u : (Fin (n + 1) → Γ) × {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
            ∃ hi, torusFirstStepCanonicalTupleProject T i hi = j},
          lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q (u.1, u.2.val)
    else 0
  let mass n q := ‖bulk n q - regular n q‖
  let row n α x := planar n α x - finiteVolumeBBFAlternatingRow Λ τ
    (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x
  have hτ (w : Fin 2) (z : HexCoord) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p₀ w) z *
      (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one,
      mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hzero (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → HexCoord ⧸ Λ)
      (hn : jetWordOrder α ≠ 0) : row n α x = 0 := by
    have hz := ultravioletGroupedAlternatingRow_eq_zero_of_order_ne_zero Λ τ b pos coeff n α x hn
    change planar n α x - _ = 0
    rw [hz]
    simp [planar, lastMode_ultravioletPhysicalPlanarRows, hn]
  have hrow (n : ℕ) (q : TorusFirstStepImageRow Γ n) (w : Fin (n + 2) → Fin 2) :
      ‖row n (ultravioletWordLabels id q.1 w) (fun j => -torusFirstStepModeQuotientEquiv T (q.2 j))‖ ≤
        r.val⁻¹ ^ (n + 2) * mass n q := by
    let α := ultravioletWordLabels id q.1 w
    let x j := -torusFirstStepModeQuotientEquiv T (q.2 j)
    let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (α j.succ).1 (x j)
    let gauge := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let bal := (Finset.univ.filter (fun j => q.1 j = true)).card =
      (Finset.univ.filter (fun j => q.1 j = false)).card
    have hα : jetWordOrder α = 0 := by
      simp [α, jetWordOrder, ultravioletWordLabels, JetMultiIndex.order, JetMultiIndex.zero]
    have hq : ((fun j => decide ((α j).1.val % 2 = 0)),
        fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = q := by
      apply Prod.ext
      · funext j
        have hblack (u : Fin 2) : (jetBlackLabel u).val % 2 = 0 := by simp [jetBlackLabel]
        have hwhite (u : Fin 2) : (jetWhiteLabel u).val % 2 ≠ 0 := by simp [jetWhiteLabel]
        cases h : q.1 j <;> simp [α, h, ultravioletWordLabels, hblack, hwhite]
      · funext j
        simp [x]
    have hf := lastMode_movingRegularBulk_physicalChart_eq_projectedFibre_of_summable
      Q hT L M y D member r.val sites out cut τ n q w (hsum n)
    change finiteVolumeBBFAlternatingRow Λ τ
      (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x =
        G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * regular n q at hf
    have hplanar : planar n α x =
        if bal then G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * bulk n q else 0 := by
      let normalize (q₀ : TorusFirstStepImageRow Γ n) :=
        if jetWordOrder α = 0 ∧
            (Finset.univ.filter (fun j => q₀.1 j = true)).card =
              (Finset.univ.filter (fun j => q₀.1 j = false)).card then
          G⁻¹ * (∏ j, weight (q₀.1 j)) *
            (∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q₀ j, q₀.1 j))⁻¹ *
            bulk n q₀
        else 0
      change normalize ((fun j => decide ((α j).1.val % 2 = 0)),
        fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = _
      rw [hq]
      simp only [normalize, hα, true_and, bal, gauge]
    change ‖row n α x‖ ≤ _
    by_cases hb : bal
    · unfold row
      rw [hplanar, ite_eq_left hb, hf, ← mul_sub, norm_mul]
      have hG : ‖G‖ = 1 := by simp [G, norm_prod, finiteVolumeBBFLegGauge_norm Λ τ hτ]
      have hg : ‖gauge‖ = 1 := by
        simp only [gauge, norm_prod, torusFirstStepImageVertexPhase, norm_mul,
          torusFirstStepLocalGauge_norm, mul_one]
        apply Finset.prod_eq_one
        intro j _
        unfold torusFirstStepImageColourSign
        split <;> norm_num
      rw [norm_mul, norm_mul, norm_inv, norm_inv, hG, hg, inv_one, one_mul, mul_one, norm_prod]
      have hw := physicalPlanar_weight_norm (T := T) y cut r.val q.1 hb
      change (∏ j, ‖weight (q.1 j)‖) = |r.val|⁻¹ ^ (n + 2) at hw
      rw [hw, abs_of_pos r.property]
    · have hz : regular n q = 0 := by
        have hf (u) := lastMode_movingBulkRowTerm_unbalanced Q L M D member r.val sites T y n q u hb
        unfold regular
        split_ifs
        · simp only [hf, tsum_zero, ite_self]
        · rfl
      change ‖planar n α x - _‖ ≤ _
      rw [hplanar, ite_eq_right hb, hf, hz, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr r.property.le) _) (norm_nonneg _)
  refine (lastMode_ultravioletReflectedRowNorm_le_physicalMass T row mass r.val κ ρ s aB
    r.property hρ hs hradius ha hzero hrow).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (hbulk cutoffβ (minThreshold_family_le_slice F hβ) (min_le_right _ _) L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y) bot_le

end

end TiltedIsing.Impl.RG.Weak51

