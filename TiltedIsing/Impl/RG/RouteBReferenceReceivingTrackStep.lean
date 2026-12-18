-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingColumnData
import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackMatched
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing

/-! # Advance the sampled and native marked comparison together -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open Weak51 Weak51.FiniteWindow.TwoRun

/-- The matched source marginal advances on the selected chart. The ordinary tail,
the two native columns and the incoming and outgoing sampled disc bounds concern
the same shell of the same run. -/
theorem routeBRestoredInitialOrdinaryQuartic_receivingStep_of_matchedTracks
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g bWide : ℝ) (j : ℕ)
      (e : Fin 3) (B₀ κ ρ a A : ℝ) (c : Fin 3 → Fin 2 → ℂ),
      0 < κ → κ ≤ cap → 2 ≤ ρ → 20 * Real.sqrt Γ ≤ ρ → 1 ≤ a → 0 < A →
      a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 → 2*A ≤ ρ →
      0 ≤ B₀ → θ * (B₀ * ‖(g : ℂ)‖) ≤ 1/8 →
    let Bchart := movingNativeChart (P.O i.1 i.2)
    let D := packet7C3SelectedChart P i
    let z := nativeStepRatio D g
    let σ := infraredScale D.shell j
    let R := ((2 : ℝ)^j)⁻¹
    let d := nativeDivisor D g (j+1)
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    ∀ C, 1 ≤ C → planeSlotConst D * (2*σ) ≤ C * (R/2) → C^2 ≤ a →
    ∀ (F : RouteBReferenceOrders) (hfin),
    let X := (routeBRestoreInitialOrdinaryQuartic Bchart g
      (routeBOrientedTaylorRun Bchart bWide g c F hfin)).toPrimitive
    (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, F f m hf χ α r = 0) →
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) → (∀ t, X.sourceCarry 0 (0,e) t t = c e t) →
    (∀ w k, Tendsto (fun T => nativeFiniteDensity D g w T k) atTop (𝓝 (packet7C3ComplexDensity D g k w))) →
    (∀ w k, Tendsto (fun T => nativeOutgoingProbe D g w T k
      (nativePositionTorusTrackTarget D g (-w) 0 k T 1)) atTop (𝓝 0)) →
    ∀ (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
      (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
      routeB_nativeOrdinaryTrackAt D g κ ρ B₀ ordT V j →
      (∀ w k, routeB_nativeRestoredTrackAt D g w κ ρ V k) →
      (∀ w : ℤˣ, packet7C3ComplexOutgoingDensity D g 0 w ≠ 0) → d ≠ 0 →
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let Ord := nativePositionPlaneTrack base D g 1 0 V j 0
    let M (w : ℤˣ) (k : ℕ) := (routeB_nativeRestoredTrackLabels D w k).2
    let Q (w : ℤˣ) (k : ℕ) := routeB_nativeRestoredPlaneTrack D g w V k
    (∀ l, PlaneFlavourNeutral D (O.colors 0 l) ∨ Ord l = 0) →
    (∀ w k l, PlaneFlavourNeutral D ((M w k).colors 1 l) ∨ Q w k 1 l = 0) →
    ∀ {η r c₁ cΓ : ℝ}, JetKernelTreeShellControl G η σ c₁ cΓ →
      σ ≤ 1 → 0 < η → 0 < r → 50 * Real.sqrt cΓ ≤ r → ‖d⁻¹‖ ≤ 17/16 →
    ∀ B : JetKernel D.shell.p,
      X.sourcePrepared j [] = B.value → B.FiniteAt η r σ →
      (c₁ / cΓ) * (B.normAt η r σ).toReal ≤ 1/2 →
      B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) → B.ReferenceFlavorNeutral →
      PlaneLeafSymbolInv D (O.degree 0) (O.colors 0) (O.directions 0) Ord j
        (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) B →
      (∀ k, Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight η r (infraredScale D.shell k) 0 z *
          ‖X.sourcePrepared k [(0,e)] z.1 z.2.1 z.2.2‖) →
      RouteBRestoredMarkedMarginalAt Bchart X g η r (c e) e V j →
      (∀ t, X.bilinearRead j (0,e) t t = c e t * (d *
        packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D t)))) ∧
      RouteBRestoredMarkedMarginalAt Bchart X g η r (c e) e V (j+1) := by
  obtain ⟨θD, ΓD, capD, hθD, hcapD, hDiag⟩ :=
    routeBRestoredInitialOrdinaryQuartic_diagonal_at_of_comparedTracks P
  obtain ⟨θM, ΓM, capM, hθM, hΓM, hcapM, hMass⟩ := routeB_receivingColumnData_of_trackMass P
  obtain ⟨capW, hcapW, hWick⟩ := routeB_receivingWeightedSymbol_of_matchedTracks P
  obtain ⟨capR, hcapR, hRead⟩ := routeB_nativeRestoredTrack_joined_successor_of_rawSymbol P
  refine ⟨max θD θM, max ΓD ΓM, min (min capD capM) (min capW capR),
    hθD.trans_le (le_max_left ..), hΓM.trans (le_max_right ..),
    lt_min (lt_min hcapD hcapM) (lt_min hcapW hcapR), ?_⟩
  intro i g bWide j e B₀ κ ρ a A c hκ hc hρ hΓ ha hA haA haA' hΓA hAρ hB₀ hAct
    Bchart D z σ R d G C hC hPrice hCdeg F hfin X hF hRatio hCarry hDen hOpp ordT V hOrd hMark hq hd
    base O Ord M Q hON hMN η r c₁ cΓ S hs hη hr hGram hDiv B hOrdRead hB hSmall hBS hBN hBInv hDisc hJm
  simp only [le_min_iff] at hc
  have hActD : θD * (B₀ * ‖(g : ℂ)‖) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans hAct
  have hActM : ENNReal.ofReal θM * ENNReal.ofReal (B₀ * ‖(g : ℂ)‖) ≤ 1/2 := by
    rw [← ENNReal.ofReal_mul hθM.le]
    calc
      _ ≤ ENNReal.ofReal (1/2 : ℝ) := ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans
          (hAct.trans (by norm_num)))
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]; norm_num
  have hΓDρ : 20 * Real.sqrt ΓD ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ..)) (by norm_num)).trans hΓ
  have hFrac : Real.sqrt cΓ / r ≤ 1/50 := (div_le_iff₀ hr).mpr (by linarith)
  have hRoot : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / r) ≤ 1 := by linarith
  have heq : (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) = Real.sqrt (1/2 : ℝ) := by
    rw [norm_one, mul_one, Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
      one_div, Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]
  have hSharp : (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / r) ≤ 1 := by
    rwa [heq]
  have hz : ‖z j‖ ≤ 1/201 := hOrd.1
  have hHalf : ‖z j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hPair : X.paired j = G :=
    (routeBOrientedTaylorRun_paired_eq_nativeShell Bchart bWide g c F hfin j (hRatio j)).1
  obtain ⟨J, hJ, hJN, hJS, hJRead, hJInv⟩ := hJm
  obtain ⟨hSizeJ, hSizeB, hNeuJ, hDirs, hWin⟩ :=
    routeB_receivingProbeData_of_comparedTracks D g j κ ρ B₀ (c e) hκ.le hρ hq ordT V hOrd
      (fun w => hMark w j) (fun w l => hMN w j l)
  have hDiagonal (t : Fin 2) := hDiag i g bWide j e t B₀ κ ρ c hκ hc.1.1 (by linarith) hΓDρ hActD
    F hfin hF hRatio (hCarry t) (hDen _) (hOpp _) ordT V hOrd (fun w => hMark w j) hq hd
    (hPair.symm ▸ S) hs hη hr hReserve J B hOrdRead hJ hB hSmall hJS hBS hJN hBN hJInv hBInv
    hSizeJ hSizeB hNeuJ hON hDirs hWin (hDisc j) hJRead
  refine ⟨hDiagonal, ?_⟩
  have hNextDisc := hDisc (j+1)
  rw [infraredScale_succ] at hNextDisc
  have hContact := routeBRestoredInitialOrdinaryQuartic_receivingNativeContacts_of_discMass
    Bchart bWide g c F hfin j e hF hRatio hDiagonal (hHalf.trans_lt (by norm_num)) hs S hη hr
    hGram hDiv B J hOrdRead hB hJ hSmall hBS hJS (hDisc j) hNextDisc hJRead
  let weight (w : ℤˣ) := -c e (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1))
  let A₀ := nativePositionSumWordLabels (M (-1) j) (M 1 j)
  let L₀ := nativeColumnLabels O A₀
  let U₀ := nativeColumnWords O A₀ Ord (nativePositionSumWords (Q (-1) j) (Q 1 j) 1)
  let U₁ := nativeColumnWords O A₀ Ord
    (nativePositionSumWords (weight (-1) • Q (-1) j) (weight 1 • Q 1 j) 1)
  have hDirs₁ (w : ℤˣ) : ∀ l k, ((M w j).directions 1 l k).length ≤ 2 := by
    obtain ⟨_, h, _⟩ := hMark w j
    exact h
  have hData {I : Fin 2 → Type} (L : NativePositionWordLabels I) (U : NativePositionWords L) :=
    hMass i (g : ℂ) j hz κ hκ.le hc.1.2 L U
  have hBudget {I : Fin 2 → Type} (L : NativePositionWordLabels I) (U : NativePositionWords L) (hL : ∀ m l k, (L.directions m l k).length ≤ 2)
      (hN : PlaneRowsNeutral D L U)
      (hOrd : nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (U 0) ≤
        ENNReal.ofReal (B₀ * ‖(g : ℂ)‖))
      (hMarked : nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (U 1) < ⊤) :=
    hData L U hL hN a A ρ B₀ ha hA
      ((add_le_add (le_refl a) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ΓD ΓM))
        (by norm_num : (0 : ℝ) ≤ 4))).trans haA) haA' ((le_max_right ΓD ΓM).trans hΓA) hAρ hActM hOrd hMarked
  have hDir (m : Fin 2) (l : _) (k : Fin (L₀.degree m l)) : (L₀.directions m l k).length ≤ 2 := hDirs m l k
  have hNeuWith (f : ℤˣ → ℂ) (k : ℕ)
      (l : (routeB_nativeRestoredTrackLabels D (-1) k).1 1 ⊕ (routeB_nativeRestoredTrackLabels D 1 k).1 1) :
      let N := nativePositionSumWordLabels (M (-1) k) (M 1 k)
      PlaneFlavourNeutral D (N.colors 1 l) ∨ nativePositionSumWords
        (f (-1) • Q (-1) k) (f 1 • Q 1 k) 1 l = 0 := by
    intro N
    rcases l with l | l
    · exact (hMN (-1) k l).imp id (fun h => by change f (-1) • Q (-1) k 1 l = 0; rw [h, smul_zero])
    · exact (hMN 1 k l).imp id (fun h => by change f 1 • Q 1 k 1 l = 0; rw [h, smul_zero])
  have hN₁ : PlaneRowsNeutral D L₀ U₁ := by
    intro m
    fin_cases m
    · exact hON
    · exact hNeuWith weight j
  have hN₀ : PlaneRowsNeutral D L₀ U₀ := by
    intro m
    fin_cases m
    · exact hON
    · have h := hNeuWith (fun _ => 1) j
      simp only [one_smul] at h
      exact h
  obtain ⟨hWin₁, hOrdA, hRawN, _, hRawM⟩ := hBudget L₀ U₁ hDir hN₁ hOrd.2.1
    (routeB_receivingTrack_columnPair_mass_of_tracks D g j κ ρ weight V (fun w => hMark w j))
  have hUnscaled := routeB_receivingTrack_columnPair_mass_of_tracks
    D g j κ ρ (fun _ => 1) V (fun w => hMark w j)
  have hUnscaled' :
      nativeJetPlaneFamilyMass (L₀.degree 1) κ ρ R R (L₀.directions 1) (U₀ 1) < ⊤ := by
    simp only [one_smul] at hUnscaled
    exact hUnscaled
  obtain ⟨hWin₀, _, _, _, _⟩ := hBudget L₀ U₀ hDir hN₀ hOrd.2.1 hUnscaled'
  have hRaw := hWick i g j hHalf κ a hκ.le hc.2.1 ha V (c e) hDir hWin₁ hN₁ hRawN
    hOrdA hRawM hη hr S hSharp B J hB hJ (hSmall.trans (by norm_num)) hBS hJS hBN hJN hBInv hJInv
  have hSingle (w : ℤˣ) :
      let Lw := nativeColumnLabels O (M w j)
      let Uw := nativeColumnWords O (M w j) Ord (Q w j 1)
      let μ := nativePositionMarkedUntrimmedRows Lw D g j Uw
      let dirs := nativePositionMarkedUntrimmedDirections Lw
      (∀ l, PlaneFlavourNeutral D (nativePositionMarkedUntrimmedColors Lw l) ∨ μ l = 0) ∧
      (∀ l k, (dirs l k).length ≤ 2) ∧
      nativeJetPlaneFamilyMass (nativePositionMarkedUntrimmedDegree Lw) κ a R R dirs μ < ⊤ := by
    intro Lw Uw μ dirs
    have hNw : PlaneRowsNeutral D Lw Uw := by
      intro m
      fin_cases m
      · exact hON
      · exact hMN w j
    have hDw m : ∀ l k, (Lw.directions m l k).length ≤ 2 := by
      fin_cases m
      · exact nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
      · exact hDirs₁ w
    obtain ⟨_, _, hw, _, _⟩ := hMark w j
    exact (hBudget Lw Uw hDw hNw hOrd.2.1 hw).2.2
  let K := J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D (criticalComplexShells D z true)) j B J))
  have hRestored := hRead i g j hHalf V weight K κ ρ a C hκ hc.2.2
    (by linarith) (zero_lt_one.trans_le ha) hC hPrice hCdeg hDir hWin₀ (fun w => hMark w (j+1))
    hSingle hRaw hContact
  refine routeBRestoredInitialOrdinaryQuartic_receivingSuccessor_of_trackRead Bchart bWide g c F hfin j e V
    hF hRatio hDiagonal (hHalf.trans_lt (by norm_num)) hs S hη hr hGram hDiv B J hOrdRead hB hJ hSmall
    hBS hJS (hDisc j) hNextDisc hJRead hBN hJN ?_ hRestored
  intro l
  exact (hNeuWith weight (j+1) l).imp id (fun h => by
    let N := nativePositionSumWordLabels (M (-1) (j+1)) (M 1 (j+1))
    change (nativePositionSumWords (weight (-1) • Q (-1) (j+1))
      (weight 1 • Q 1 (j+1)) 1 l).map (fermionRestrict (N.degree 1 l) 1) = 0
    rw [h, VectorMeasure.map_zero])

end TiltedIsing.Impl.RG.Packet3
