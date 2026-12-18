-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackRestore
public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackIteration
import TiltedIsing.Impl.RG.RouteBReferenceReceivingCenteredTrack
import TiltedIsing.Impl.RG.RouteBReferenceReceivingCenteredSymbol
import TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeSymbol

/-! # The signed centered comparison on the actual restored columns -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem centeredTrack_hasSum_rawAndTrimmed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (j n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (hcons : ∑ k, infraredPhysicalMomenta D.shell.p β p k = 0)
    {κ ρ a C T : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) (ha : 0 < a) (hC : 1 ≤ C)
    (hPrice : planeSlotConst D * T ≤ C * (((2 : ℝ)^j)⁻¹/2)) (hDegree : C^2 ≤ a)
    (hT : 0 ≤ T) (hp : ∀ k, momentumNorm (D.A (p k)) ≤ T) :
    let O := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
    let L := nativeColumnLabels O (routeB_nativeRestoredTrackLabels D w j).2
    let U := nativeColumnWords O (routeB_nativeRestoredTrackLabels D w j).2
      (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 V j 0)
      (routeB_nativeRestoredPlaneTrack D g w V j 1)
    let A := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let Y := nativePositionShellRowsP L nativePositionLocalWordLabels D g j U (fun _ _ => 0)
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    let R := ((2 : ℝ)^j)⁻¹
    routeB_nativeRestoredTrackAt D g w κ ρ V (j+1) →
    ((∀ l, PlaneFlavourNeutral D (col l) ∨ M l = 0) ∧
      (∀ l k, (dirs l k).length ≤ 2) ∧ nativeJetPlaneFamilyMass deg κ a R R dirs M < ⊤) →
    ∃ x, HasSum (fun l => planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
      (markedPush (A.degree 1) (Y 1)) (n+2) l β p) x ∧
      HasSum (routeBTestMarkedRows L U D g j (routeBMarkedWickCenteredTest D n β p)) x := by
  intro O L U A Y deg col dirs M R hOut hData
  obtain ⟨_, hDirs, hMass, _, _⟩ := hOut
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hR' : 0 < ((2 : ℝ)^(j+1))⁻¹ := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSum := routeB_nativeRestoredTrack_centered_summable_of_mass D g w V j (n+2) β p
    hκ.le hρ hR' hT hp hDirs hMass
  let _ (m : Fin 2) : Countable (nativeColumnSectorIndex
      ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).1 0)
      ((routeB_nativeRestoredTrackLabels D w j).1 1) m) := by
    fin_cases m
    · exact nativePositionOrdinaryTrackLabels_countable j 0
    · exact routeB_nativeRestoredTrackLabels_countable D w j 1
  exact ⟨_, hSum.hasSum, (routeB_centeredShell_hasSum_iff_centeredRows_of_mass L U D g j n β p _
    hcons hκ ha hR hC hPrice hDegree hT hp hData.1 hData.2.1 hData.2.2).mp hSum.hasSum⟩

/-- On a conserving receiving test, the two actual restored successors
recover the complete untrimmed symbol of the joined weighted input. -/
theorem routeB_nativeRestoredTrack_joined_successor_of_rawSymbol
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := 2 * infraredScale D.shell j
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (a : ℤˣ → ℂ)
        (K : JetKernel D.shell.p) (κ ρ h C : ℝ),
      0 < κ → κ ≤ cap → 1 ≤ ρ → 0 < h → 1 ≤ C → planeSlotConst D * T ≤ C * (R/2) → C^2 ≤ h →
      let base := nativePositionOrdinaryTrackSeedLabels
      let O := (nativePositionTrackLabels base j).2
      let V₀ := nativePositionPlaneTrack base D g 1 0 V j 0
      let B (w : ℤˣ) := (routeB_nativeRestoredTrackLabels D w j).2
      let P₁ (w : ℤˣ) := routeB_nativeRestoredPlaneTrack D g w V j
      let L (w : ℤˣ) := nativeColumnLabels O (B w)
      let U (w : ℤˣ) := nativeColumnWords O (B w) V₀ (P₁ w 1)
      let S := nativePositionSumWordLabels (B (-1)) (B 1)
      let F := nativeColumnWords O S V₀ (nativePositionSumWords (P₁ (-1)) (P₁ 1) 1)
      let F' := nativeColumnWords O S V₀
        (nativePositionSumWords (a (-1) • P₁ (-1)) (a 1 • P₁ 1) 1)
      let A := nativeColumnLabels O S
      let deg := nativePositionMarkedUntrimmedDegree A
      let c (N : ℕ) := (packet7C3SeedPhysicalFactor D N : ℂ)
      (∀ m l k, (A.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(F m l).variation) < ⊤) →
      (∀ w, routeB_nativeRestoredTrackAt D g w κ ρ V (j+1)) →
      (∀ w, let μ := nativePositionMarkedUntrimmedRows (L w) D g j (U w)
        let dirs := nativePositionMarkedUntrimmedDirections (L w)
        (∀ l, PlaneFlavourNeutral D (nativePositionMarkedUntrimmedColors (L w) l) ∨ μ l = 0) ∧
        (∀ l k, (dirs l k).length ≤ 2) ∧
        nativeJetPlaneFamilyMass (nativePositionMarkedUntrimmedDegree (L w)) κ h R R dirs μ < ⊤) →
      PlaneLeafSymbolInv D deg (nativePositionMarkedUntrimmedColors A)
        (nativePositionMarkedUntrimmedDirections A)
        (markedPush deg (nativePositionMarkedUntrimmedRows A D g j F')) j c K →
      (∀ w, K.symbol 1 (fun l : Fin 2 => packet7C3SeedJetLabel D w (decide (l = 1))) 0 =
        a w * (nativeDivisor D g (j+1) * packet7C3ComplexDensity D g (j+1) w)) →
      ∀ (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ),
      (∀ k, momentumNorm (D.A (p k)) < T) →
      (∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) →
      (n = 0 → ∑ k, referenceFlavorCharge (β k) = 0) →
      let next := nativePositionSumWordLabels (routeB_nativeRestoredTrackLabels D (-1) (j+1)).2
        (routeB_nativeRestoredTrackLabels D 1 (j+1)).2
      let Y (w : ℤˣ) := a w • routeB_nativeRestoredPlaneTrack D g w V (j+1)
      HasSum (fun l => c (n+2) * planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
        (markedPush (next.degree 1) (nativePositionSumWords (Y (-1)) (Y 1) 1)) (n+2) l β p)
        (K.symbol (n+1) β p) := by
  classical
  obtain ⟨cap, hcap, hJoin⟩ := routeB_centeredRows_hasSum_of_weightedColumns P
  refine ⟨cap, hcap, ?_⟩
  intro i g j D R T hz V a K κ ρ h C hκ hκcap hρ hh hC hPrice hDegree base O V₀ B P₁ L U S F F' A deg c
    hDirs hWin hOut hData hInv hDiag n β p hp hcons hβ next Y
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hT : 0 ≤ T := mul_nonneg (by norm_num) hs.le
  have H (w : ℤˣ) := centeredTrack_hasSum_rawAndTrimmed D g w V j n β p hcons
    hκ hρ hh hC hPrice hDegree hT (fun k => (hp k).le) (hOut w) (hData w)
  let x (w : ℤˣ) := (H w).choose
  have hJ := hJoin i g j hz κ hκ.le hκcap O (B (-1)) (B 1) V₀ (P₁ (-1)) (P₁ 1)
    (a (-1)) (a 1) hDirs hWin n β p (H (-1)).choose_spec.2 (H 1).choose_spec.2
  have hCenter := routeB_centeredRows_hasSum_of_symbolInvariant A F' D g j c K
    n β p hp hcons hβ hInv
  have hCenter' : HasSum (fun l => c (n+2) * routeBTestMarkedRows A F' D g j
      (routeBMarkedWickCenteredTest D n β p) l)
      (c (n+2) * (a (-1) * x (-1) + a 1 * x 1)) := hJ.mul_left _
  have hValue := hCenter'.unique hCenter
  exact routeB_nativeRestoredTrack_joined_successor_of_centered D g a
    (fun w => c (n+2) * x w) V K j n β p hβ (fun w => (H w).choose_spec.1.mul_left _)
    (by calc
      _ = c (n+2) * (a (-1) * x (-1) + a 1 * x 1) := by ring
      _ = _ := hValue) hDiag

end TiltedIsing.Impl.Reference.Packet7R1
