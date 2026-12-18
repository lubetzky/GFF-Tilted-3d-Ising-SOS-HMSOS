-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAdmissibilityAssembly
public import TiltedIsing.Impl.RG.RouteBItem5NamedDegreeMass
public import TiltedIsing.Impl.RG.RouteBEndpointRateSampling
public import TiltedIsing.Impl.RG.RouteBOrdinaryEndpointPreselectionRate
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryFixedExponent
public import TiltedIsing.Impl.RG.RouteBReferenceCurvaturePreselection
public import TiltedIsing.Impl.RG.RouteBReferencePreselectionShellControl
public import TiltedIsing.Impl.RG.RouteBReferenceCompactScaleCap
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
public import TiltedIsing.Impl.RG.RouteBReferenceTwoSourcePreparedEnvelope
import TiltedIsing.Impl.RG.RouteBUniformItem5SelectedCost
import TiltedIsing.Impl.RG.RouteBJoinedReserves
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.Reference.NativeColumnCarry

/-! # Reference admissibility at the receiving prices -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun

private theorem routeB_fixedColdPrices (δ M N R γ s : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hR : 0 < R) (hγ : 0 < γ) (hs : 0 < s) :
    ∃ r > 0, ∀ t : ℝ, 0 ≤ t → t < r →
      t < R ∧ t ≤ γ*s^2 ∧ M*t ≤ δ ∧ M*t ≤ δ^2 ∧ M*t ≤ 1/201 ∧ N*t ≤ δ := by
  let A := 1 + M + N
  have hA : 0 < A := by positivity
  let r := min R (min (γ*s^2) (min (δ/A) (min (δ^2/A) ((1/201)/A))))
  refine ⟨r, by dsimp [r]; positivity, ?_⟩
  intro t ht ht'
  have h := ht'
  simp only [r, lt_min_iff] at h
  have hAt₁ : A*t ≤ δ := by linarith [(lt_div_iff₀ hA).mp h.2.2.1]
  have hAt₂ : A*t ≤ δ^2 := by linarith [(lt_div_iff₀ hA).mp h.2.2.2.1]
  have hAt₃ : A*t ≤ 1/201 := by linarith [(lt_div_iff₀ hA).mp h.2.2.2.2]
  have hMt : M*t ≤ A*t := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) ht
  have hNt : N*t ≤ A*t := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) ht
  exact ⟨h.1, h.2.1.le, hMt.trans hAt₁, hMt.trans hAt₂, hMt.trans hAt₃, hNt.trans hAt₁⟩

/-- The restored C.3 reference expansion meets the admissibility
prices on one compact member and one coupling interval. The positive
source rescaling can also be spent on the native endpoint. -/
theorem routeBSelected_referenceRows_withExponent_at_preselectionPrices_of_proposition10
    (sp q iPrice gPrice : P188.Pos) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W sp.val s b),
      s.val ≤ (packet8RouteBReferenceCompactScaleCap sp hPrinted).val →
      s.val ≤ (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose →
      s.val / 2 ≤ 1 → Nonempty W.weights →
      let prices := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q iPrice gPrice
      let c₁ := prices.1.val
      let cΓ := prices.2.1.val
      let κ₀ := prices.2.2.val
      let d := packet8RouteBItem5FloorAt sp (packet8RouteBEndpointRate sp) q iPrice gPrice
      let ρ : ℝ := 1
      let Cend : ℝ := 1
      let Cs : ℝ := 1
      let K := Icc (s.val / (4 * (1 + b*s.val))) (1/2)
      ∃ κ ε δ r κVac bVac : ℝ,
        0 < κ ∧ κ ≤ κ₀ ∧ 0 < κVac ∧ 8 * Real.sqrt cΓ ≤ bVac ∧
        0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧ 0 < r ∧
        ∃ V : K → RouteBReferenceOrders, ∀ i : W.weights × DressedSourceParameter s.val b,
          let A := movingNativeChart (P.O i.1 i.2)
          let D := packet7C3SelectedChart P i
          Packet8RouteBItem5CostAt (physicalKernelChart A false) c₁ cΓ κ₀ ρ Cend 1 Cs κ d ε ∧
          ∀ hw : packet7InitialRadius D / 2 ∈ K, (V ⟨_, hw⟩).PinnedViaUV D ∧
            ∀ (g : ℝ), ‖g‖ < r →
            ∀ (c : Fin 3 → Fin 2 → ℂ) (Msrc : ℝ), 0 ≤ Msrc →
            (∀ j l t, ‖c l t * packet7C3Density D g j
              (packet7C3Chirality (referenceLatticeOrientedFlavor D t))‖ ≤ Msrc) →
            ∃ hfin, ∃ E ≥ 0,
              let X := routeBRestoreInitialOrdinaryQuartic A g
                (routeBOrientedTaylorRun A 1 g c (V ⟨_, hw⟩) hfin)
              Packet8RouteBReferenceRowsAt X c₁ cΓ ρ E 1 Msrc κ d δ ∧
                ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 → ℓ * E ≤ Cend → ℓ * Msrc ≤ Cs →
                let Z := X.routeBScale ℓ
                Packet8RouteBReferenceRowsAt Z c₁ cΓ ρ Cend 1 Cs κ d δ ∧
                ∀ j, ∃ C : ℝ≥0∞, C < ⊤ ∧
                  let s := infraredScale D.shell j
                  Env (fun u (a : Item5RelativeSourceSlot 1) =>
                    let p := a.atAnchor u
                    a.weight κVac bVac s s u *
                      ‖Z.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C := by
  classical
  intro W b s P hs hsCurv hs1 hWeights prices c₁ cΓ κ₀ d ρ Cend Cs K
  have hc₁ : 0 < c₁ := prices.1.property
  have hcΓ : 0 < cΓ := prices.2.1.property
  have hκ₀ : 0 < κ₀ := prices.2.2.property
  have hρ : 0 < ρ := one_pos
  have hE : 0 < Cend := one_pos
  have hCs : 0 < Cs := one_pos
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
  obtain ⟨κ, ε, κVac, bVac, hε, hκVac, hbVac, hCost⟩ :=
    packet8RouteBItem5CostAndTwoSourceMassAt_with_namedDegree
      hc₁ hcΓ hκ₀ hρ hE zero_le_one hCs (show 0 ≤ 16*sp.val by positivity [sp.property])
  have hCostAt (i : W.weights × DressedSourceParameter s.val b) :=
    hCost (movingNativeChart (P.O i.1 i.2)) (packet8RouteB_unitJetSum_le_of_member P i.1 i.2)
  obtain ⟨i₀⟩ := hWeights
  let y₀ : DressedSourceParameter s.val b := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  obtain ⟨hκ, hκle, hd₁, _⟩ := (hCostAt (i₀, y₀)).1
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have hκrate : κ ≤ (packet8RouteBEndpointRate sp).val := hκle.trans (by
    dsimp [κ₀, prices, packet8RouteBItem5PricesAt]; exact (min_le_right ..).trans (min_le_right ..))
  obtain ⟨a, ha, D₀, hD₀, hOrdAt⟩ :=
    routeBSelected_restoredOrdinaryJoined_of_preselectionRate sp q iPrice gPrice P hlo hs1 hη
      ((le_min_iff.mp hrate).2) κ hκle d hd
  obtain ⟨γOrd, hγOrd, L₀, hL₀, hMassAt⟩ := hMass a ha
  obtain ⟨γSrc, hγSrc, B₁, B₂, hB₁, hB₂, hSrcAt⟩ :=
    routeBSelected_initialSourceMass_of_compactUV_of_scaledRate P hlo hs1 η hη hshell htf htt hbf hbt
      (packet8RouteBEndpointRate sp).val (packet8RouteBEndpointRate sp).property hrate hκ.le hκrate hd
  obtain ⟨R, hR, M, hM, C, hCcap, V, hAt⟩ := hDiag κ₀ 1 hκ₀ hb hbπ
  let δ := min (ε/2) ((routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose / 2)
  let N := d^4 * M + D₀.toReal * L₀ / s.val^2
  obtain ⟨r, hr, hCold⟩ := routeB_fixedColdPrices δ M N R (min γOrd γSrc) s.val
    (lt_min (half_pos hε) (half_pos (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1)) hM.le (by positivity) hR (lt_min hγOrd hγSrc) s.property
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1)
  have hδε : δ ≤ ε := (min_le_left ..).trans (by linarith [hε])
  refine ⟨κ, ε, δ, r, κVac, bVac, hκ, hκle, hκVac, hbVac, hε, hδ, hδε, hr, V, ?_⟩
  intro i A D
  refine ⟨(hCostAt i).1, ?_⟩
  intro hw
  obtain ⟨hUV, hRun⟩ := hAt i hw
  refine ⟨hUV, ?_⟩
  intro g hg c Msrc hMsrc hDensity
  obtain ⟨hgR, hgγ, hgδ, hgz, hgNear, hgOrd⟩ := hCold ‖g‖ (norm_nonneg _) hg
  obtain ⟨hfin, hNeutral, hRatio, hLinear, hShell, _⟩ := hRun g hgR c
  let F := V ⟨_, hw⟩
  let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A 1 g c F hfin)
  let u := (g : ℂ) / (packet7C3Parameters D).discriminant
  have hDet := packet7W4_selectedChart_discriminant_ge P i
  have hDetPos : 0 < (packet7C3Parameters D).discriminant := (pow_pos s.property _).trans_le hDet
  have hu : ‖u‖ ≤ ‖g‖ / s.val^2 := by
    rw [show ‖u‖ = ‖g‖ / (packet7C3Parameters D).discriminant by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hDetPos.le]]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos s.property _) hDet
  have huγ : ‖u‖ ≤ min γOrd γSrc :=
    hu.trans ((div_le_iff₀ (pow_pos s.property _)).mpr hgγ)
  have hZ j := (hLinear j).1.trans hgNear
  have hInv : ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 (hZ 0)).trans (by norm_num)
  have hOrdGuard : wickJoinedNormAt X.ordinary κ d (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
    have h := hOrdAt i hw F 1 g c hfin ((hZ 0).trans (by norm_num)) hInv
      (fun f hf α r => (hUV f 0 hf Fin.elim0 α r).1)
      (ENNReal.ofReal (L₀ * ‖u‖)) (hMassAt D hw F hUV (norm_nonneg _)
        (huγ.trans (min_le_left ..)))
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
  let sourceAmp (l : Fin 3) (t : Fin 2) :=
    ‖(-c) l (referenceLatticeOrientedFlavor D (if t = 0 then 0 else 1)) /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if t = 0 then 1 else -1))‖ₑ
  let amp := ∑ l : Fin 3, ∑ t : Fin 2, sourceAmp l t
  have hAmp : ∀ l (t : Bool),
      ‖(-c) l (referenceLatticeOrientedFlavor D (if t then 0 else 1)) /
        ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if t then 1 else -1))‖ₑ ≤ amp := by
    intro l t
    let p : Fin 2 := if t then 0 else 1
    have hP : (p = 0) = (t = true) := by cases t <;> decide
    have hTerm : sourceAmp l p ≤ amp := calc
      _ ≤ ∑ t : Fin 2, sourceAmp l t :=
        Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p)
      _ ≤ amp := by
        change (∑ t : Fin 2, sourceAmp l t) ≤ ∑ r : Fin 3, ∑ t : Fin 2, sourceAmp r t
        exact Finset.single_le_sum (f := fun r : Fin 3 => ∑ t : Fin 2, sourceAmp r t)
          (fun _ _ => zero_le) (Finset.mem_univ l)
    simpa only [sourceAmp, hP] using hTerm
  have hAmpFin : amp ≠ ⊤ := by
    exact (ENNReal.sum_lt_top.mpr fun l _ => ENNReal.sum_lt_top.mpr fun t _ =>
      (show sourceAmp l t < ⊤ from enorm_lt_top)).ne
  let Epos := B₁ * ENNReal.ofReal ρ * amp + B₂ * ENNReal.ofReal (ρ^2) * amp^2
  have hEpos : Epos ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hB₁ ENNReal.ofReal_ne_top) hAmpFin,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hB₂ ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top hAmpFin)⟩
  have hEndpoint := hSrcAt i hw F g (-c) hfin (huγ.trans (min_le_right ..)) hInv
    (fun f m hf χ α r => (hUV f m hf χ α r).1)
    (fun f m hf χ α r E => (hUV f m hf χ α r).2 E) amp ρ hAmp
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
    (Cz := (1 : ℝ)) (δ := δ) hδ.le zero_le_one hMsrc (fun j => (hLinear j).2.trans hgδ)
      (fun j => by rw [one_mul]; exact (hLinear j).1.trans hgz)
      (fun j => (hZ j).trans (by norm_num)) hDensity hP
  have hPerm f m hf χ α π r :=
    routeBReferenceOrders_sourcePermute_of_ViaUV D F f m hf χ α r π
      (fun χ' E => (hUV f m hf χ' α r).2 E)
  have hRows : Packet8RouteBReferenceRowsAt X c₁ cΓ ρ Epos.toReal 1 Msrc κ d δ :=
    routeBRestoredInitialOrdinaryQuartic_referenceRows_of_endpoint_and_table A 1 g c F hfin
      hNeutral hPerm hRatio (by
        rw [ENNReal.ofReal_toReal hEpos]
        change item5EndpointMass (Item5Expansion.positiveWords
          (packet8RouteBReferencePhaseZeroTaylorRun A 1 g (-c) F hfin).initial)
          κ d (infraredScale D.shell 0) ρ ≤ Epos
        exact hEndpoint) hOrdGuard hTable
  refine ⟨hfin, Epos.toReal, ENNReal.toReal_nonneg, hRows, ?_⟩
  intro ℓ hℓ hℓ₁ hℓE hℓCs Z
  have hAdmissible : Packet8RouteBReferenceRowsAt Z c₁ cΓ ρ Cend 1 Cs κ d δ :=
    fun j => X.routeBScale_admissible_of_admissible hℓ hℓ₁ hℓE hℓCs hd.le (hRows j)
  refine ⟨hAdmissible, ?_⟩
  intro j
  have hInvJ : ‖(1 + (Z.history j).2)⁻¹‖ ≤ 2 := by
    change ‖(1 + routeBReferenceIncoming D g j)⁻¹‖ ≤ 2
    cases j with
    | zero => norm_num [routeBReferenceIncoming]
    | succ j =>
      exact (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) (hZ (j+1))).trans (by norm_num)
  exact (hCostAt i).2 Z (δ := δ) hδ.le hδε (hAdmissible j) hInvJ

end TiltedIsing.Impl.RG.Packet3
