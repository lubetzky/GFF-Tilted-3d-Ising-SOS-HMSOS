-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUntrimmedSymbol
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContactForcing
import TiltedIsing.Impl.Reference.PlaneCanonicalQuartic
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import TiltedIsing.Impl.Reference.PlaneCanonicalKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCausalDefect

/-! # Grouped quartic read in unrescaled and receiving units -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1

/-- The pure grouped cuts read the unrescaled reference quartic from
their conserving symbol, including the reanchored carry. -/
theorem finiteWindowGroupedPlaneQuartic_hasSum_of_untrimmedSymbol
    (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ) (U : SelectedPlaneWords) :
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let row (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (z j)) U p.2
    (∀ p, IsFiniteMeasure (row p).variation) →
    PlaneLeafSymbolInv D (fun p => (K p).degree) (fun p => (K p).colors)
      (fun p => (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2))
      row j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
      (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
        (JetKernel.zero D.shell.p) z true j) →
    HasSum (fun p => ((packet7C3Parameters D).sqrtDisc : ℂ)^2 *
      finiteWindowGroupedPlaneOrdinaryContact D (z j) 1 j U (.inr nativePositionLocalQuarticColors) p)
      (criticalComplexPrescribedQuartic D q z j) := by
  intro I K row hFin hInv
  let _ := hFin
  rw [criticalComplexPrescribedQuartic, sourceRGAction_localPart_mk]
  exact planeQuarticContact_hasSum_of_symbolInv D (fun p => (K p).degree) (fun p => (K p).colors)
    (fun p => (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)) row
    (fun p => (K p).trim (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
      (nativePositionSourceDegree_le 0)) _ j (infraredScale D.shell (j+1)) hInv

/-- The prescribed quartic bootstrap divides the signed undivided grouped
read by the outgoing divisor squared. The kinetic atom has zero quartic
coordinate. -/
theorem finiteWindowStagedGroupedQuartic_eq_undivided_divisor
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 *
      ((∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab p) -
        finiteWindowKineticContacts z' 0 lab) =
    (((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 *
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j U lab p) / (1+z')^2 := by
  intro z z' lab
  have hKinetic : finiteWindowKineticContacts z' 0 lab = 0 := rfl
  have hDegree : nativePositionLocalWordLabels.degree 0 lab / 2 = 2 := by
    dsimp only [lab]
    decide
  have hScale (p : Σ r, FiniteWindowGroupedCutIndex r) :
      finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab p =
        (1+z')⁻¹^2 * finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j U lab p := by
    unfold finiteWindowGroupedPlaneOrdinaryContact
    rw [nativePositionContactAmplitude_eq_rescale, hDegree]
  rw [hKinetic, sub_zero]
  simp_rw [hScale]
  rw [tsum_mul_left, div_eq_mul_inv, ← inv_pow]
  ring

/-- The canonical kinetic contact on the pure grouped table reads the
prescribed prefix scalar at output divisor one. -/
theorem finiteWindowGroupedPlaneKinetic_hasSum_prefixScalar_of_untrimmedSymbol
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q z : Fin (j+1) → ℂ) (U : SelectedPlaneWords)
    {κm ρm sm rm R κ ρ : ℝ} (hκm : 0 < κm) (hρm : 0 < ρm) (hsm : 0 < sm) (hrm : 0 < rm)
    (hR : 0 ≤ R) (hp : momentumNorm (D.A ((packet7C3Parameters D).chart (0, 1))) ≤ R)
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let cut (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let deg (p : I) := (cut p).degree
    let col (p : I) := (cut p).colors
    let dirs (p : I) := (cut p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let zj := z ⟨j,Nat.lt_succ_self j⟩
    let row (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j zj) U p.2
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    (∀ p, PlaneFlavourNeutral D (col p) ∨ row p = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κm ρm sm rm dirs row < ⊤ →
    PlaneLabelSizeData D deg dirs row R →
    PlaneLeafSymbolInv D deg col dirs row j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) K →
    K.FiniteAt κ ρ (infraredScale D.shell (j+1)) →
    K.ReferenceSymbolPhaseAt .quarterTurn D j → K.ReferenceSymbolPhaseAt .reflection D j →
    HasSum (finiteWindowGroupedPlaneOrdinaryContact D zj 1 j U (nativePositionKineticLabel true 1))
      (Complex.I * criticalComplexPrefixScalar D j (q, z)) := by
  intro I cut deg col dirs zj row K hNeutral hMass hSize hInv hFinite hRot hRef
  exact planeKineticContact_hasSum_prefixScalar_of_symbolInv D j q z deg col dirs row
    (fun p => (cut p).trim (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
      (nativePositionSourceDegree_le 0)) (fun p => (cut p).degree_pos) hNeutral
    hκm hρm hsm hrm hR hp hMass hSize hInv hκ hρ hFinite hRot hRef

/-- The actual auxiliary kinetic limit reads the outgoing ratio before
the field division. The same signed grouped contact is used in the
pure comparison. -/
theorem finiteWindowStagedRatio_eq_undividedGroupedContact_of_kineticLimit
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (hLimit : Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop
      (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D (zAt w g j) j U p))) :
    zAt w g (j+1) = -(Complex.I * ∑' p,
      finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) 1 j U (nativePositionKineticLabel true 1) p) := by
  have h := finiteWindow_zAt_succ_eq_of_tendsto_kinetic w g j hLimit
  let Δ : ℂ := (packet7C3Parameters w.D).sqrtDisc
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr (packet7C3Parameters w.D).sqrtDisc_pos.ne'
  change zAt w g (j+1) = -(∑' p, Δ * (Complex.I *
    finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) 1 j U (nativePositionKineticLabel true 1) p)) / Δ at h
  simp only [tsum_mul_left] at h
  apply mul_right_cancel₀ hΔ
  rw [(eq_div_iff hΔ).mp h]
  ring

/-- The two signed grouped contact differences supply the guarded
prescribed beta defect in the canonical normalization. -/
theorem selectedStagedQuartic_defect_of_groupedContactDifferences
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (L : ℝ) (hL : 0 < L) (M : ℕ)
      (g : ℝ) (j : ℕ) (q : ℕ → ℂ) (U V : SelectedPlaneWords) (E F : ℝ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let z := zAt w g
      let p : Fin (j+1) → ℂ := fun k => q k
      let u : Fin (j+1) → ℂ := fun k => z k
      let Δ : ℂ := (packet7C3Parameters D).sqrtDisc
      let lq : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
      let lz := nativePositionKineticLabel true 1
      let cut (Y : SelectedPlaneWords) (lab : NativePositionLocalLabel 0) :=
        finiteWindowGroupedPlaneOrdinaryContact D (z j) 1 j Y lab
      let t (Y : SelectedPlaneWords) (lab : NativePositionLocalLabel 0) := ∑' p, cut Y lab p
      (∀ k ≤ j, ‖q k‖ ≤ r) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
      q (j+1) = Δ^2 * ((∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j U lq p)
        - finiteWindowKineticContacts (z (j+1)) 0 lq) →
      Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius D) B (ordinary w g (j+1) B))
        atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead D (z j) j U p)) →
      HasSum (fun k => Δ^2 * cut V lq k)
        (criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix p) (criticalExtendComplexPrefix u) j) →
      HasSum (cut V lz) (Complex.I * criticalComplexPrefixScalar D j (p,u)) →
      ‖t U lq - t V lq‖ ≤ E → ‖t U lz - t V lz‖ ≤ F →
      ‖z (j+1) - criticalComplexPrefixScalar D j (p,u)‖ ≤ F ∧
      ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j (p,u)‖ ≤
        (201/200)^2 * (‖Δ^2‖ * E) + 12 * C * F := by
  obtain ⟨r,C,hr,hC,H⟩ := selectedPrescribedQuartic_defect_le_of_undividedReadout P
  refine ⟨r,C,hr,hC,?_⟩
  intro i L hL M g j q U V E F D w z p u Δ lq lz cut t hq hz hNext hKinetic hPureQ hPureZ hDiffQ hDiffZ
  have hNormQ : q (j+1) = Δ^2 * t U lq / (1+z (j+1))^2 :=
    hNext.trans (finiteWindowStagedGroupedQuartic_eq_undivided_divisor w g j U)
  have hRefQ : Δ^2 * t V lq =
      criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix p) (criticalExtendComplexPrefix u) j := by
    simpa only [t, tsum_mul_left] using hPureQ.tsum_eq
  have hK : z (j+1) = -(Complex.I * t U lz) :=
    finiteWindowStagedRatio_eq_undividedGroupedContact_of_kineticLimit w g j U hKinetic
  have hZ : ‖z (j+1) - criticalComplexPrefixScalar D j (p,u)‖ ≤ F := by
    have hEq : z (j+1) - criticalComplexPrefixScalar D j (p,u) =
        -Complex.I * (t U lz - t V lz) := by
      rw [hK, show t V lz = _ from hPureZ.tsum_eq]
      linear_combination -criticalComplexPrefixScalar D j (p,u) * Complex.I_sq
    simpa only [hEq, norm_mul, norm_neg, Complex.norm_I, one_mul] using hDiffZ
  refine ⟨hZ,H i q z j (Δ^2 * t U lq) (‖Δ^2‖ * E) F hq hz hNormQ ?_ hZ⟩
  rw [← hRefQ, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left hDiffQ (norm_nonneg _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
