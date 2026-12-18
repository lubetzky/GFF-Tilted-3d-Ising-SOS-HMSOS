-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
public import TiltedIsing.Impl.RG.RouteBReferenceFixedPriceRowsExponent
public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import all TiltedIsing.Impl.RG.RouteBReferenceFixedPriceRowsExponent
import TiltedIsing.Impl.RG.DensityShortLagOrdinaryAdmission
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import TiltedIsing.Impl.RG.RouteBJoinedReserves
import TiltedIsing.Impl.Reference.NativeColumnCarry

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun

/-- Price the source-free pinned reference at the prescribed comparison rate,
degree and activity threshold of the finite unit certificate. -/
theorem routeBSelected_referenceUnitRows_at_prescribedPrices_of_proposition10
    (sp q iPrice gPrice : P188.Pos) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W sp.val s b)
    (hs : s.val ≤ (packet8RouteBReferenceCompactScaleCap sp hPrinted).val)
    (hsCurv : s.val ≤ (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose)
    (hs1 : s.val / 2 ≤ 1) :
    let prices := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q iPrice gPrice
    let K := Icc (s.val / (4 * (1 + b*s.val))) (1/2)
    ∀ {κ d ε : ℝ}, 0 < κ → κ ≤ prices.2.2.val → 0 < d → 0 < ε →
    ∃ δ r : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < r ∧
      ∃ V : K → RouteBReferenceOrders, ∀ i : W.weights × DressedSourceParameter s.val b,
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K, (V ⟨_, hw⟩).PinnedViaUV D ∧
          ∀ (g : ℝ), ‖g‖ < r → ∃ hfin,
            let X := routeBRestoreInitialOrdinaryQuartic A g
              (routeBOrientedTaylorRun A 1 g 0 (V ⟨_, hw⟩) hfin)
            (∀ j, 1 + routeBReferenceIncoming D g j ≠ 0) ∧
            (∀ j, X.toPrimitive.sourcePrepared j [] =
              (bulk D (selectedOrdinaryUVEndpoint P i) g j).value) ∧
            (∀ j, X.withoutSources.Admissible κ d 1 1 1 1 prices.1.val prices.2.1.val 1 δ 0 j) := by
  classical
  intro prices K κ d ε hκ hκle hd hε
  let c₁ := prices.1.val
  let cΓ := prices.2.1.val
  let κ₀ := prices.2.2.val
  let ρ : ℝ := 1
  let c : Fin 3 → Fin 2 → ℂ := 0
  have hκ₀ : 0 < κ₀ := prices.2.2.property
  have hb : (0 : ℝ) < 1 := one_pos
  have hbπ : 2 * (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hDiag := (routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10
    sp.val sp.property hPrinted).choose_spec.2 P hs
  let lo := s.val / (4 * (1 + b*s.val))
  have hlo : 0 < lo := by dsimp [lo]; positivity [P.hb, s.property]
  have hpos : K ⊆ Ioi 0 := fun _ hw => hlo.trans_le hw.1
  obtain ⟨η, hη, hshell, htf, htt, hbf, hbt, hrate⟩ := packet8RouteBEndpointRate_sampling sp
  have hMass := routeBReferenceOrders_ordinaryMass_linear_of_compactUV_of_exponent
    K isCompact_Icc hpos η hη hshell htf htt hbf hbt
  have hκrate : κ ≤ (packet8RouteBEndpointRate sp).val := hκle.trans (by
    dsimp [κ₀, prices, packet8RouteBItem5PricesAt]; exact (min_le_right ..).trans (min_le_right ..))
  obtain ⟨a, ha, D₀, hD₀, hOrdAt⟩ :=
    routeBSelected_restoredOrdinaryJoined_of_preselectionRate sp q iPrice gPrice P hlo hs1 hη
      ((le_min_iff.mp hrate).2) κ hκle d hd
  obtain ⟨γOrd, hγOrd, L₀, hL₀, hMassAt⟩ := hMass a ha
  obtain ⟨R, hR, M, hM, C, hCcap, V, hAt⟩ := hDiag κ₀ 1 hκ₀ hb hbπ
  let δ := min (ε/2) ((routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose / 2)
  let N := d^4 * M + D₀.toReal * L₀ / s.val^2
  obtain ⟨r, hr, hCold⟩ := routeB_fixedColdPrices δ M N R γOrd s.val
    (lt_min (half_pos hε) (half_pos (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1)) hM.le (by positivity) hR hγOrd s.property
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1)
  have hδε : δ ≤ ε := (min_le_left ..).trans (by linarith [hε])
  refine ⟨δ, r, hδ, hδε, hr, V, ?_⟩
  intro i A D hw
  obtain ⟨hUV, hRun⟩ := hAt i hw
  refine ⟨hUV, ?_⟩
  intro g hg
  obtain ⟨hgR, hgγ, hgδ, hgz, hgNear, hgOrd⟩ := hCold ‖g‖ (norm_nonneg _) hg
  obtain ⟨hfin, _, hRatio, hLinear, _, hPrepared, _⟩ := hRun g hgR c
  let F := V ⟨_, hw⟩
  let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A 1 g c F hfin)
  let u := (g : ℂ) / (packet7C3Parameters D).discriminant
  have hDet := packet7W4_selectedChart_discriminant_ge P i
  have hDetPos : 0 < (packet7C3Parameters D).discriminant := (pow_pos s.property _).trans_le hDet
  have hu : ‖u‖ ≤ ‖g‖ / s.val^2 := by
    rw [show ‖u‖ = ‖g‖ / (packet7C3Parameters D).discriminant by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hDetPos.le]]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos s.property _) hDet
  have huγ : ‖u‖ ≤ γOrd :=
    hu.trans ((div_le_iff₀ (pow_pos s.property _)).mpr hgγ)
  have hZ j := (hLinear j).1.trans hgNear
  have hInv : ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 (hZ 0)).trans (by norm_num)
  have hOrdGuard : wickJoinedNormAt X.ordinary κ d (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
    have h := hOrdAt i hw F 1 g c hfin ((hZ 0).trans (by norm_num)) hInv
      (fun f hf α r => (hUV f 0 hf Fin.elim0 α r).1)
      (ENNReal.ofReal (L₀ * ‖u‖)) (hMassAt D hw F hUV (norm_nonneg _)
        huγ)
    refine h.trans ?_
    rw [← ENNReal.ofReal_toReal hD₀, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hL₀.le (norm_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ d^4 * (M*‖g‖) + D₀.toReal * (L₀ * (‖g‖/s.val^2)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hLinear 0).2 (pow_nonneg hd.le _))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hL₀.le) ENNReal.toReal_nonneg)
      _ = N * ‖g‖ := by dsimp only [N]; ring
      _ ≤ _ := hgOrd
  have hδcurv : δ ≤ (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose := by
    dsimp only [δ]
    exact (min_le_right _ _).trans (by linarith [show 0 <
      (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose from
      (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1])
  have hP j : Nonempty (JetKernelTreeShellControl
      ((physicalKernelChart A true).pair (routeBReferenceCovarianceHistory D g j)) κ
        (infraredScale D.shell j) (c₁/2) (cΓ/2)) := by
    have hzcurv : ‖nativeStepRatio D g j‖ ≤
        (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose :=
      ((hLinear j).1.trans hgδ).trans hδcurv
    exact routeB_referencePairControl_at_preselectionPrices sp (packet8RouteBEndpointRate sp)
      q iPrice gPrice P hsCurv i.1 i.2 g j κ hκ.le hκle hzcurv
  have hTable := routeBRestoredInitialOrdinaryQuartic_table_of_referenceBounds A 1 g c F hfin
    (Cz := (1 : ℝ)) (Cs := (1 : ℝ)) (δ := δ) hδ.le zero_le_one zero_le_one
    (fun j => (hLinear j).2.trans hgδ)
    (fun j => by rw [one_mul]; exact (hLinear j).1.trans hgz)
    (fun j => (hZ j).trans (by norm_num)) (by simp [c]) hP
  refine ⟨hfin, hRatio, hPrepared, fun j => ?_⟩
  refine X.withoutSources_admissible_of_ordinary_table zero_le_one ?_ hOrdGuard ?_
  · change routeBReferenceIncoming D g 0 = 0
    simp [routeBReferenceIncoming]
  · intro t _
    obtain ⟨hQuartic, hRatio, hOut, _, hCtrl⟩ := hTable t
    exact ⟨hQuartic, hRatio, hOut, hCtrl⟩

end TiltedIsing.Impl.RG.Packet3
