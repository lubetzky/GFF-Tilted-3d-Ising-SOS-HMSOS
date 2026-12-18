-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8PlanarPin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ScalarJoin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8OrderArea
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ScalarDisc

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCommonLift
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularShellRows

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach InnerProductSpace ENNReal

local instance stoppedRegularRowsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
variable {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
variable (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
  S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
    ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
variable (critical : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
variable (UV : CoefficientRgFiniteSource E → Algebra p.G.modes) (j : ℕ)
variable {κ ρ cg Λ M error bulkError c cBulk cWind Mwind R Rwind r K : ℝ}

/-- The ordinary and marked charts on the selected grid transport the
diagonal winding estimate to the actual scalar Taylor rows. -/
theorem s8Stopped_regularTaylorRows_of_balancedCharts_and_diagWinding
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg) (hΛ : 0 < Λ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt cg / ρ) ≤ 1)
    (hM : 0 ≤ M) (hError : 0 ≤ error) (hBulk : 0 ≤ bulkError) (hWind : 0 ≤ Mwind)
    (hc : 0 ≤ c) (hcBulk : c ≤ cBulk) (hcWind : c ≤ cWind)
    (hr : 0 ≤ r) (hrR : r < R) (hRwind : R ≤ Rwind) (hArea : 2 * (M + error) < Real.pi)
    (hK : 2 * Real.exp 1 * max (4 * (error + Λ * bulkError * (2 * M + error)) + Mwind) 1 / R ≤ K)
    (g : Fin 2 → ℝ × ℝ → ℂ) (response : CoefficientRgFiniteSourceFunctional E) :
    let T := p.toNativeTrajectory hm critical
    let D := T.native
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let G := p.G
    let Γ := torusFirstStepModePeriodLattice p.T
    let τ := G.flavorTwist D
    let χ := canonicalLegCharacter τ
    let s := infraredScale D.shell j
    let H := physicalT3HybridSampledShells G A u
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let V k := sourceRGSourceFreeInput D T.shells T.prescription T.compensated k
    let δ k X := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField k X
    let project := ExteriorAlgebra.map (G.projection D j)
    let wave (a : JetLeg) x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    let prep X := physicalT3NativeRegularPrepared G A u (UV X) j
    let a k X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) k)
    let N₀ := (p.T.scale : ℝ) * D.shell.dStar.val
    let rate := dyadicSourceTerm (1 / 2) c N₀ j
    let winding := dyadicSourceTerm (1 / 2) cWind N₀ j
    response.scaleTerm j = T.shellSource j →
    infraredScale D.shell 0 ≤ 1 →
    (∀ i, H.eigenvalue j i = g (G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (G.grid i))) →
    ∀ {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      (l rr : JetLeg × ((ℤ × ℤ) ⧸ Γ) → B),
    (∀ a b, J a b = ⟪l a, rr b⟫_ℂ) → (∀ a, ‖l a‖ ≤ 1) → (∀ b, ‖rr b‖ ≤ 1) →
    (∀ a b t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ a b, s ^ 2 * (∑ t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    ∀ (hV : (V j).FiniteAt κ ρ s) (Q : FiniteVolumeJetChart Γ),
    let P := G.periodize D hκ hρ j (V j) hV
    WitnessGridChartBalanced Q → project (prep 0) = project (G.read D κ ρ j Q) →
    ‖Q - P‖ ≤ bulkError * Real.exp (-cBulk * Real.sqrt ((p.T.scale : ℝ) * s)) →
    (∀ X, ‖X‖ < R → AnalyticAt ℂ UV X ∧ AnalyticAt ℂ (T.shellSource j) X ∧ GrassmannEven (UV X) ∧
      a 0 X ≠ 0 ∧ (∀ k ≤ j, Summable fun d => ‖physicalT3NativeRegularVacuumOrder G A u (UV X) k d‖)) →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < Rwind →
      ‖T.twoSlotDiag G j X - T.shellSource j X‖ ≤ Mwind * winding) →
    (∀ X, ‖X‖ < R → ∃ U Uplane : SourcedJetChart Γ,
      sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ ρ s Uplane =
        (fun n f x => (∏ i, χ (f i) (infraredTorusImageEquiv Γ (x i, 0))) *
          planarSourcedPeriodization Γ (fun _ b i => (χ (b i)).compAddMonoidHom Γ.subtype)
            (fun n => δ j X (n + 2)) n f x) ∧
      stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ ρ s U ∧
      project (prep X - prep 0) =
        project (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ s (2 * G.modes) wave U) ∧
      Λ * max ‖Q‖ ‖P‖ + Λ * s ^ 2 * max ‖U‖ ‖Uplane‖ ≤ 1 / 2 ∧
      ‖Uplane‖ ≤ (7 / 3 : ℝ) ^ j * M ∧
      ‖U - Uplane‖ ≤ (7 / 3 : ℝ) ^ j * (error * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s)))) →
    Nonempty (HmsosSampledScalarTaylorRows E r K rate
      (fun X => physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X) -
        response.scaleTerm j X)) := by
  classical
  intro T D A u G Γ τ χ s H J V δ project wave prep a N₀ rate winding hTerm hs hg B _ _ l rr
    hGram hl hrr hPoint hLine hV Q P hBalance hOrd hDiff hAnalytic hWinding hChart
  have hRate : 0 ≤ rate := by dsimp [rate, dyadicSourceTerm, dyadicWeight]; positivity
  have hRateLe : winding ≤ rate := by
    dsimp only [winding, rate, dyadicSourceTerm]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by unfold dyadicWeight; positivity)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hcWind) (Real.sqrt_nonneg _)
  let total := 4 * infraredScale D.shell 0 ^ 2 * (error + Λ * bulkError * (2 * M + error)) + Mwind
  have hTotal : 0 ≤ total := by dsimp [total]; positivity
  have hR : 0 < R := hr.trans_lt hrR
  have hScale₀ : 0 ≤ infraredScale D.shell 0 := (div_pos D.shell.dStar.property (by positivity)).le
  have hTotalLe : total ≤ 4 * (error + Λ * bulkError * (2 * M + error)) + Mwind := by
    dsimp only [total]
    have hSquare : infraredScale D.shell 0 ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hScale₀ hs 2).trans_eq (one_pow 2)
    calc
      _ ≤ (4 * 1) * (error + Λ * bulkError * (2 * M + error)) + Mwind := by gcongr
      _ = _ := by rw [mul_one]
  have hRowConstant : 2 * Real.exp 1 * max total 1 / R ≤ K := by
    refine le_trans ?_ hK
    gcongr
  rw [hTerm]
  suffices hRows : Nonempty (HmsosSampledScalarTaylorRows E r (2 * Real.exp 1 * max total 1 / R) rate
      (fun X => physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X) -
        T.shellSource j X)) by
    obtain ⟨rows⟩ := hRows
    exact ⟨hmsosSampledScalarTaylorRows_mono rows (by positivity) hRowConstant hRate⟩
  apply physicalT3_nativeRegularSourceTaylorRows_of_orderArea_and_winding G A u UV j
    (T.shellSource j) (T.shellSource_zero E j) hr hrR hTotal hRate hArea hAnalytic
  intro X hX
  obtain ⟨U, Uplane, hDecode, hSupport, hRead, hSmall, hPlanar, hErr⟩ := hChart X hX
  have hUV : Λ * (‖Q‖ + s ^ 2 * ‖U‖) ≤ 1 := by
    have hq := mul_le_mul_of_nonneg_left (le_max_left ‖Q‖ ‖P‖) hΛ.le
    have hu := mul_le_mul_of_nonneg_left (le_max_left ‖U‖ ‖Uplane‖)
      (mul_nonneg hΛ.le (sq_nonneg s))
    rw [mul_add, ← mul_assoc]
    linarith
  have hOrders := (s8Stopped_centeredOrderArea_of_balancedCharts G A u j (UV 0) (UV X) κ ρ cg Λ
    hκ hρ hcg hΛ.le hReserve E g hg l rr hGram hl hrr hPoint hLine Q U Uplane
    hs hM hError hc hPlanar hErr hBalance hSupport hOrd hRead hUV).1
  refine ⟨hOrders, ?_⟩
  have hRows := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (M + error)
  have hSum := (hRows.of_nonneg_of_le (fun _ => norm_nonneg _) hOrders).of_norm
  obtain ⟨hOdd, hPin⟩ := s8Stopped_twoSlotPin_of_gaugedDecode p hm critical X j hκ hρ Uplane hV hDecode
  have hPin₀ := T.twoSlotPin_zero_eq_projectedOrdinaryChart G E j hκ hρ hV
  let read U := sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ s (2 * G.modes) wave U
  have hIdem (Y : Algebra G.modes) : project (project Y) = project Y := by
    change (ExteriorAlgebra.map (G.projection D j)) ((ExteriorAlgebra.map (G.projection D j)) Y) =
      (ExteriorAlgebra.map (G.projection D j)) Y
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2
    exact finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)
  have hPin' :
      physicalT3HybridPreparedTwoSlot G A j (V j) (δ j X) =
        project (G.read D κ ρ j P + read Uplane) := hPin
  have hPin₀' :
      physicalT3HybridPreparedTwoSlot G A j (V j) (δ j (0 : CoefficientRgFiniteSource E)) =
        project (G.read D κ ρ j P) := hPin₀
  let U₀ (b : Bool) := if b then Q else P
  let U₁ (b : Bool) := if b then U else Uplane
  have hBal : ∀ b, WitnessGridChartBalanced (U₀ b) := by
    intro b
    cases b
    · exact Packet8NativeTrajectoryAt.periodize_balanced G D hκ hρ j (V j) hV
    · exact hBalance
  have hParity : ∀ b n (f : Fin (n+2) → JetLeg) x, ¬Even (n+2) →
      sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ ρ s (U₁ b) n f x = 0 := by
    intro b
    cases b
    · exact hOdd
    · exact hSupport.1
  have hProj : project (prep X) =
      project (G.read D κ ρ j Q +
        sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ s (2 * G.modes) wave U) := by
    rw [map_sub] at hRead
    rw [map_add, ← hOrd, ← hRead, add_comm, sub_add_cancel]
  have hSmall' : Λ * (s ^ 2 * (‖U‖ + ‖Uplane‖)) + Λ * (‖Q‖ + ‖P‖) ≤ 1 := by
    have hq := mul_le_mul_of_nonneg_left (add_le_add (le_max_left ‖Q‖ ‖P‖)
      (le_max_right ‖Q‖ ‖P‖)) hΛ.le
    have hu := mul_le_mul_of_nonneg_left (add_le_add (le_max_left ‖U‖ ‖Uplane‖)
      (le_max_right ‖U‖ ‖Uplane‖)) (mul_nonneg hΛ.le (sq_nonneg s))
    rw [← mul_assoc]
    linarith
  apply physicalT3_centeredRegularSeries_sub_le_of_carriedCharts_and_twoSlotWinding
    G A u j UV V δ X κ ρ cg Λ Λ hκ hρ hcg hΛ hΛ hReserve
    (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm g hg l rr hGram hl hrr hPoint hLine
    (stoppedSourceSites p.T E) U₀ U₁ hBal hParity
  · intro b t
    cases b <;> cases t
    · change project (physicalT3HybridPreparedTwoSlot G A j (V j) (δ j 0)) =
        project (G.read D κ ρ j P + read 0)
      rw [hPin₀', hIdem]
      simp only [read, map_zero, add_zero]
    · change project (physicalT3HybridPreparedTwoSlot G A j (V j) (δ j X)) =
        project (G.read D κ ρ j P + read Uplane)
      rw [hPin', hIdem]
    · change project (prep 0) = project (G.read D κ ρ j Q + read 0)
      simpa only [read, map_zero, add_zero] using hOrd
    · change project (prep X) = project (G.read D κ ρ j Q + read U)
      exact hProj
  · exact hSmall'
  · exact hM
  · exact hError
  · exact hBulk
  · exact hc
  · exact hcBulk
  · exact hErr
  · exact hDiff
  · exact hPlanar
  · exact hSum
  · exact (hWinding X (hX.trans_le hRwind)).trans (mul_le_mul_of_nonneg_left hRateLe hWind)

end TiltedIsing.Impl.RG.Packet3

end
