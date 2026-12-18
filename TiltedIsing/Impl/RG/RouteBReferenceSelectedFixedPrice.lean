-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedPriceSuccessor
public import TiltedIsing.Impl.RG.RouteBReferencePreparedLatticeSeedMass
import all TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySectorMass
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferencePreparedTranslation
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.RG.RouteBReferenceBBFReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonShellPointwise
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import Mathlib.Tactic

/-! # Common lattice sector prices on the selected reference member -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem halfPrice_sampledNorm_le {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ : ℝ) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    K.normAt κ (ρ/2) σ ≤ ENNReal.ofReal (1/4) * K.normAt κ ρ σ := by
  unfold JetKernel.normAt
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h : (1/2 : ℝ)^(n+2) ≤ 1/4 := by
    rw [pow_add, show (1/2 : ℝ)^2 = 1/4 by norm_num]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hPow : (ρ/2)^(n+2) ≤ (1/4 : ℝ) * ρ^(n+2) := by
    rw [div_eq_mul_inv, mul_pow, show (2 : ℝ)⁻¹ = 1/2 by norm_num]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hρ _)).trans_eq (mul_comm ..)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hσ _)

/-- The sign-corrected prefix has finite incoming relative sectors
at every order and depth on one selected coupling disc. The ordinary
margin, pairing constants and prices work before the chart, coupling
and source word are chosen. -/
theorem packet9RouteB_selectedFixedPriceSectors_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2*band < Real.pi →
      ∃ κ ρ Ci Cg Cp x δ : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧ 0 < δ ∧
      4*(Real.sqrt Cg/ρ) ≤ 1/4 ∧ 2*(Ci/Cg)*x < 1 ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        ∀ j : ℕ, let σ := infraredScale D.shell j
          Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing (Q.paired j) σ) κ σ Ci Cg Cp) ∧
          PhysicalT2SourceCovariant D.shell.p (Q.sourcePrepared j) ∧
          (∀ {m : ℕ} (typ : Fin m → Fin 3),
            Summable (correctionSectorRow (Q.sourcePrepared j) typ κ ρ σ)) ∧
          (∑' u, correctionSectorRow (Q.sourcePrepared j) (Fin.elim0 : Fin 0 → Fin 3) κ ρ σ u) < x ∧
          ∀ m : ℕ,
            let row (e : Fin (m+1) → CoefficientRgEdge) :=
              bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e)
            (∀ e : Fin (m+1) → CoefficientRgEdge, Summable (fun u => ‖row e u‖)) ∧
            ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
              Summable (fun p : Σ e : Fin (m+1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length =>
                ‖(((m+1).factorial : ℂ) * 1 * (-1 : ℂ)^(m+1) *
                  ∏ i, packet9LatticeProfiles a k i (p.1 i)) * row p.1 p.2‖) := by
  obtain ⟨S₁,hS₁,hCompact⟩ :=
    routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂,hS₂,hHistory⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  obtain ⟨cap,hcap,hDepth⟩ := routeB_allDepthPreparedSectors_of_fixedPrice
  let I := 1 + 16*support
  have hI : 1 ≤ I := by dsimp [I]; linarith
  have hIpos := zero_lt_one.trans_le hI
  let S := min (min S₁ S₂) (Real.pi/(4*I))
  refine ⟨S,lt_min (lt_min hS₁ hS₂) (by positivity),?_⟩
  intro W b s P hs band hband hπ
  obtain ⟨dA,hdA,_,_,_,_,V,hV⟩ :=
    hCompact P (hs.trans ((min_le_left ..).trans (min_le_left ..))) 1 band one_pos hband hπ
  obtain ⟨r,M,hr,hM,hLinear⟩ := hHistory P (hs.trans ((min_le_left ..).trans (min_le_right ..)))
  obtain ⟨C,dB,hdB,_,hGram,hBulk⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P hcap hr hM.le hLinear
  obtain ⟨L,rate,hL,hRate,hPoint⟩ := s8Stopped_pairingPointwise_of_sampledShellBounds hI C.κ_pos
  let width := s.val / (4 * (1 + b*s.val))
  let K := Icc width (1/2)
  have hWidth : 0 < width := by dsimp [width]; positivity [P.hb, s.property]
  let ρ := C.ρ/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [C.rho_ge_one]
  obtain ⟨κ,hκ,hκCap,γ,hγ,hSeed⟩ :=
    packet9RouteBSelected_preparedLatticeSeed_positiveSectors_summable P K isCompact_Icc
      (fun _ hw => hWidth.trans_le hw.1) width band hWidth hband hπ
      (min cap (min C.κ rate)) ρ (lt_min hcap (lt_min C.κ_pos hRate)) hρ
  let x := (1/4)/(C.c₁/C.cΓ)
  have hq : 0 < C.c₁/C.cΓ := div_pos C.c₁_pos C.cΓ_pos
  have hx : (C.c₁/C.cΓ)*x = 1/4 := by
    dsimp only [x]
    rw [mul_comm, div_mul_cancel₀ _ hq.ne']
  have hSmall : 2*(C.c₁/C.cΓ)*x < 1 := by nlinarith only [hx]
  have hGram' : 4*(Real.sqrt C.cΓ/ρ) ≤ 1/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hρ).mpr
    dsimp [ρ]
    nlinarith [Real.sqrt_nonneg C.cΓ]
  let δ := min (min dA dB) (γ*s.val^2)
  have hδ : 0 < δ := lt_min (lt_min hdA hdB) (mul_pos hγ (pow_pos s.property _))
  refine ⟨κ,ρ,C.c₁,C.cΓ,L*C.c₁,x,δ,hκ,hρ,C.c₁_pos,C.cΓ_pos,mul_pos hL C.c₁_pos,hδ,
    hGram',hSmall,?_⟩
  intro i g hg A D F hfin c hF Z Q
  let hw : packet7InitialRadius D / 2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let F₀ := V ⟨_,hw⟩
  have hActual := hV i hw
  have hEq : F = F₀ := pinnedReferenceOrders_eq D hF hActual.1
  subst F
  obtain ⟨hfin',_,hGuard,_,_,hOrdinary,_,_,_⟩ :=
    hActual.2 g (hg.trans_le ((min_le_left ..).trans (min_le_left ..))) (-c)
  have hgB : ‖(g : ℂ)‖ < dB := by
    rw [Complex.norm_real]
    exact hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  let J := bulk D (selectedOrdinaryUVEndpoint P i) g
  have hB j := hBulk i (g : ℂ) hgB j
  have hQ : Q = (packet9RouteBReferenceAllOrderRun A band g (-c) F₀ hfin).toPrimitive :=
    congrArg Item5PrescribedExpansion.toPrimitive (packet9RouteBReferenceAllOrderRun_negatedContacts A band g c F₀ hfin)
  have hZero (j : ℕ) : Q.sourcePrepared j [] = (J j).value := by
    rw [hQ, packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two A band g (-c) F₀ hfin
      j [] (by simp)]
    exact hOrdinary j
  have hPair (j : ℕ) : Q.paired j =
      sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j) := by
    rw [hQ]
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell A band g (-c) F₀ hfin j (hGuard j)).1
  have hCov (j : ℕ) : PhysicalT2SourceCovariant D.shell.p (Q.sourcePrepared j) := by
    rw [hQ]
    exact packet9RouteBReferenceAllOrderRun_prepared_covariant A band g (-c) F₀ hfin
      (fun f m hf χ α ω => RouteBReferenceOrders.neutral_of_pinnedViaUV hF f m hf χ α ω) hGuard j
  have hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I := by
    have h := (jetAdaptedMomentumInverse_norm_le D).trans
      (mul_le_mul_of_nonneg_left (packet7C3SelectedChart_A_norm_le P i).1 (by norm_num))
    dsimp [I]
    linarith
  have hMargin (j : ℕ) : ‖jetAdaptedMomentumInverse D‖ * (4*infraredScale D.shell j) < Real.pi := by
    have hScale : infraredScale D.shell j ≤ s.val/2 := by
      have hσ := packet7W4_selectedChart_infraredScale_zero P i
      change D.shell.dStar.val / (2:ℝ)^0 = s.val/2 at hσ
      have h₀ : D.shell.dStar.val = s.val/2 := by simpa using hσ
      unfold infraredScale
      rw [h₀]
      exact div_le_self (half_pos s.property).le (one_le_pow₀ (by norm_num))
    have hsI : s.val ≤ Real.pi/(4*I) := hs.trans (min_le_right ..)
    calc
      _ ≤ I * (4*(s.val/2)) := mul_le_mul hInv
        (mul_le_mul_of_nonneg_left hScale (by norm_num))
        (mul_nonneg (by norm_num) (div_pos D.shell.dStar.property (by positivity)).le) hIpos.le
      _ ≤ I * (4*((Real.pi/(4*I))/2)) := by gcongr
      _ = Real.pi/2 := by field_simp [hIpos.ne']
      _ < Real.pi := by linarith [Real.pi_pos]
  have hκC : κ ≤ C.κ := hκCap.trans ((min_le_right ..).trans (min_le_left ..))
  have hκRate : κ ≤ rate := hκCap.trans ((min_le_right ..).trans (min_le_right ..))
  have hRows (j : ℕ) : Nonempty (SourceMergerRowBounds
      (sourceRGRescaledPairing (Q.paired j) (infraredScale D.shell j)) κ (infraredScale D.shell j)
      C.c₁ C.cΓ (L*C.c₁)) := by
    rw [hPair j]
    have hShell := (hB j).2.2.2.1
    obtain ⟨G⟩ := hShell.1.2
    exact ⟨SourceMergerRowBounds.ofRescaled (G.shrinkSpatialExponent hκ.le hκC)
      (hPoint D hInv j (hMargin j) hShell κ hκRate)⟩
  classical
  let G j := (hRows j).some
  have hOrd (j : ℕ) :
      let row := correctionSectorRow (Q.sourcePrepared j) (Fin.elim0 : Fin 0 → Fin 3) κ ρ
        (infraredScale D.shell j)
      Summable row ∧ (∑' u, row u) < x := by
    let σ := infraredScale D.shell j
    have hσ : 0 < σ := (G j).scale_pos
    have hJ := (hB j).2.2.2.2.1
    have hLe : (J j).normAt κ ρ σ ≤ ENNReal.ofReal (1/4) * (J j).normAt C.κ C.ρ σ :=
      (halfPrice_sampledNorm_le (J j) κ (by linarith [C.rho_ge_one]) hσ.le).trans
        (mul_le_mul' le_rfl ((J j).normAt_le_of_spatialWeight_le hσ.le hκC))
    have hFin : (J j).FiniteAt κ ρ σ := hLe.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ)
    obtain ⟨hS,hSum⟩ := routeB_ordinaryCorrectionSector_mass_of_finiteAt (J j) (Q.sourcePrepared j)
      (hZero j) hρ.le hσ hFin
    refine ⟨hS,?_⟩
    rw [hSum]
    apply (lt_div_iff₀ hq).mpr
    have hn := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ).ne hLe
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4)] at hn
    have hb := (hB j).2.2.2.2.2
    nlinarith only [mul_le_mul_of_nonneg_right hn hq.le, hb]
  have hgUV : ‖(g : ℂ)/(packet7C3Parameters D).discriminant‖ ≤ γ := by
    have hd := packet7W4_selectedChart_discriminant_ge P i
    have hPos : 0 < (packet7C3Parameters D).discriminant := (pow_pos s.property _).trans_le hd
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hPos.le]
    apply (div_le_iff₀ hPos).mpr
    exact (hg.trans_le (min_le_right ..)).le.trans (mul_le_mul_of_nonneg_left hd hγ.le)
  have hSectors := hDepth A Q hκ (hκCap.trans (min_le_left ..)) hρ C.c₁_pos.le C.cΓ_pos hGram' hSmall
    (fun j => show ‖nativeStepRatio D g (j+1)‖ ≤ 1/96 from
      ((hB (j+1)).1).trans (by norm_num))
    G hCov hOrd (fun {n} hm col => by
      cases n with
      | zero => omega
      | succ m =>
        exact hSeed i hw hw.1 F₀ g hfin hF hgUV ((hB 0).2.2.1.trans (by norm_num)) hGuard c m col)
  refine fun j => ⟨hRows j,hCov j,hSectors j,(hOrd j).2,?_⟩
  intro m
  have hτ : Real.sqrt C.cΓ / ρ ≤ 1/8 := by linarith only [hGram']
  exact packet9RouteBReference_bbf_and_tested_summable_of_sectorReserve A band g c F₀ hfin j m
    C.c₁_pos.le C.cΓ_pos hρ hτ hSmall (G j) (hCov j) (fun _ => hSectors j) (hOrd j).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
