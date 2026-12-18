-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarKernelOrders
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import Mathlib.Tactic

/-! # The planar projected correction on the supplied packet member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

local instance nativeUVPlanarEndpointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Contract the literal signed outer orders of the original member, then
sum the positive-field output on its retained grid. The removed planar
quadratic is supplied by its own projected orders. -/
theorem physicalT3_nativeUVPlanarProjected_hasSum_of_sameMemberOuterBounds
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (ε : ConditionalRGDegreeParameter)
    (hw : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (κ : {x : ℝ // 0 < x}) {ρ η c₁ cΓ d x : ℝ}
    (hs : s.val ≤ 1) (hη : 0 < η) (hspace : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hd : 0 ≤ d)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ ENNReal.ofReal d)
    (hx : 0 ≤ x)
    (hBudget : 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹ * d +
      (6 * ρ ^ 2 + ρ ^ 4) * ‖y.val‖ ≤ x)
    (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hreserve : (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (control : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y)))
      κ.val (infraredScale (P.O i y).shell 0) c₁ cΓ) :
    let O := P.O i y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let radius := infraredScale D.shell 0
    let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
    let input := PhysicalT2BulkHistory.input A V 0
    let K := physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c
      (ENNReal.ofReal d) ENNReal.ofReal_ne_top hbound
    let integ := jetKernelCanonicalIntegration
      (fun _ => sourceRGShellPairing O (movingNativeCorrectionSymbol O))
    let term := untrimmedRootTerms integ 0 K 1
    let tag := physicalT3NativeUVPrimitiveOrder integ id
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let read := G.read D κ.val ρ 0
    let planeJet := bilinearForm G.modes (Matrix.diagonal
      (physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y)))
    ∃ hMass : (∑' j, (term j).normAt κ.val ρ radius) < ⊤,
    ∀ (h₀ : input.FiniteAt κ.val ρ radius) (jetOrder : ℕ → Algebra G.modes),
      HasSum (fun k => proj (jetOrder k)) (proj planeJet) →
    let plane (k : ℕ) :=
      (∑' j : {j // tag j = k}, read (G.periodize D κ.property.le hρ 0 (term j.val)
        ((ENNReal.le_tsum j.val).trans_lt hMass))) - jetOrder k
    HasSum (fun k => proj (plane k)) (proj (read (G.periodize D κ.property.le hρ 0 input h₀) - planeJet)) := by
  intro O A D radius V input K integ term tag proj read planeJet
  have hdO : O.shell.dStar = s := (P.chart i y).1
  have hsO : infraredScale O.shell 0 = s.val := by
    simp only [infraredScale, pow_zero, div_one, hdO]
  let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
  have hparts : ‖y.val.1‖ ≤ ‖y.val‖ ∧
      ‖y.val.2.1‖ ≤ ‖y.val‖ ∧ ‖y.val.2.2‖ ≤ ‖y.val‖ := by
    simp only [Prod.norm_def]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hJ : J.normAt κ.val ρ (infraredScale O.shell 0) ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ‖y.val‖) := by
    dsimp only [J]
    rw [hsO, hdO]
    apply JetKernel.localize_normAt_le_of_coefficients_le _ κ.val ρ s.val s.property _
      ‖y.val‖ (norm_nonneg _)
    · intro w
      fin_cases w <;> simpa [coefficientRgCompensatingJet] using hparts.1
    · intro w u
      fin_cases w <;> fin_cases u
      all_goals first
        | simpa [coefficientRgCompensatingJet] using hparts.2.1
        | simpa [coefficientRgCompensatingJet] using hparts.2.2
    · simp [coefficientRgCompensatingJet]
  have hOuter := physicalT3_nativeUVPlanarOuterKernelOrders_normAt_le Q P i y sites a c ε κ η ρ
    hs hη hspace hc hρ.le hρε (ENNReal.ofReal d) ENNReal.ofReal_ne_top hbound
  have hK : (∑' j, (K j).normAt κ.val ρ (infraredScale O.shell 0)) ≤ ENNReal.ofReal x :=
    hOuter.trans (calc
      _ ≤ ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ‖y.val‖) +
          ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) * ENNReal.ofReal d :=
        add_le_add_left hJ _
      _ = ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹ * d +
          (6 * ρ ^ 2 + ρ ^ 4) * ‖y.val‖) := by
        have hCost : 0 ≤ 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹ := by
          positivity
        rw [add_comm, ENNReal.ofReal_add (mul_nonneg hCost hd) (by positivity),
          ENNReal.ofReal_mul hCost]
      _ ≤ ENNReal.ofReal x := ENNReal.ofReal_le_ofReal hBudget)
  have hEndpoint : JetKernel.tsum K = physicalT2OuterInput Q P i y sites a c hw :=
    physicalT3_nativeUVPlanarOuterKernelOrders_tsum_eq Q P i y sites a c hw
      (ENNReal.ofReal d) ENNReal.ofReal_ne_top hbound
  have hRead := physicalT3_nativeUVPlanarProjected_hasSum_of_outerOrders G O K id
    (sourceFastSetup (P.fast i) y) control hρ hreserve hx hK hsmall
  dsimp only at hRead
  simp_rw [hEndpoint] at hRead
  exact hRead

/-- The pressure margin on the already selected member supplies the
absolute ordinary output bounds for every positive requested budget.
The exponent is fixed before temperature and before the weight. -/
theorem physicalT3_nativeUVPlanarOuterBounds_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {ε : ConditionalRGDegreeParameter}
    (P : VacuumPacketOneMember W support s b) (pressure : VacuumPacketOneOuterPressure P ε)
    (hW : Nonempty W.weights) :
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ aCap : {x : ℝ // 0 < x}, ∀ d > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
        (a : {x : ℝ // 0 < x}), a.val ≤ aCap.val →
      ∀ n (root : Fin (2*n)),
        (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
              (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
            (firstTreeWindowOutput sites n) a.val root) ≤ ENNReal.ofReal d := by
  intro c
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  have hOuter : VacuumPlanarMemberOuterCap P.C c.val pressure.floor := pressure.margin hW
  obtain ⟨aCap, _, _, _, _, _, _, hBounds⟩ :=
    vacuumPlanar_memberOuterBudgets_of_outerCap P.K F hexistence hparity c hc pressure.floor
      pressure.positive pressure.pressure hOuter
  refine ⟨aCap, fun d hd => ?_⟩
  filter_upwards [hBounds d hd] with β hBound
  intro D hβ ξ hξ Q i y sites a ha
  exact (hBound hβ ξ hξ Q i y P.packingSize (P.packing i) sites a ha).1

end TiltedIsing.Impl.RG.Packet3
