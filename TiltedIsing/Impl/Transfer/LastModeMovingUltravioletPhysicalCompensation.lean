-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalSignedNorm
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatedNorm
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGridReadout
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Compensated input error from the original physical row comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge
open scoped Classical ENNReal ComplexConjugate FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The physical row estimate controls the signed-dual compensated
input at the bare annulus on the same character grid. The sign and relative gauge
are common to both ultraviolet terms, and the localized affine
compensation cancels exactly (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatedOuterChartNorm_eq_physicalError_of_seed
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (p : Fin 2 → ℝ × ℝ)
    (a c radius : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
      momentumTorusDistance (p ω) (p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≠ ⊤)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (hT : T ∈ A.tori)
    (cut : TorusFirstStepCutoff) (r : {x : ℝ // 0 < x}) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let x' j := -x j
    let b j := (out j).2
    let b' j := !b j
    let log := S.ultravioletSiteLog β ξ hT cut r.val out
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) →
    let actual U := (monomialBasis d).coord U (∑' j, log j)
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (v : Bool) := if v then volume * (f * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let physical (U : Finset (Fin (2 * d))) :=
      actual U * ∏ j, weight (b (U.orderEmbOfFin rfl j))
    let reflected (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b' j then (1 : ℂ) else -torusFirstStepModeGauge y) *
        ((r.val : ℂ)⁻¹ ^ U.card * actual U)
    let rows (u : Fin (2 * d) → Bool) (pos : Fin (2 * d) → HexCoord ⧸ Γ)
        (k : Finset (Fin (2 * d)) → ℂ) :=
      lastModeUltravioletRelativeRows Γ τ
        (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows u pos k))
    let P := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p
      (movingFirstStepSignedKernel Q D L packing r.val sites member)
    let V := (movingFirstStepPhysicalInteraction Q L packing D member sites a c radius p hp hK).toJetKernel
    let setup := sourceFastSetup S.family S.member
    let seed := coefficientRgCompensatedInitialInteraction V setup.s0.val setup.y
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      ((if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1)) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ v z, ‖τ v z‖ = 1) (hphase : ∀ n α j z, ‖phase n α j z‖ = 1)
      (hV : V.FiniteAt κ ρ s) (hBulk : seed.FiniteAt κ ρ s),
    let U := S.ultravioletSignedSameGridChart β ξ hT cut r.val out p κ ρ s hρ hs
    let X := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (U + lastMode_compensatingChart Γ τ κ ρ s setup)
    let bulk := seed.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk
    ENNReal.ofReal ‖X - bulk‖ = finiteVolumeJetRowNorm Γ (fun n α z =>
      P n α z - finiteVolumeBBFAlternatingRow Γ τ (rows b x physical n) α z) κ ρ s := by
  intro Γ θ τ x x' b b' log hlog actual volume nsite f rB rW weight physical reflected rows
    P V setup seed phase hτ hphase hV hBulk U X bulk
  have hactual (I : Finset (Fin (2 * d)))
      (hI : (I.filter (fun j => (out j).2 = true)).card ≠
        (I.filter (fun j => (out j).2 = false)).card) : actual I = 0 := by
    let read := ((monomialBasis d).coord I).toContinuousLinearMap
    change read (∑' j, log j) = 0
    rw [read.map_tsum (firstSourceExternal_norm_summable_of_coordinates log hlog).of_norm]
    have hz (j : ℕ) : read (log j) = 0 := by
      by_contra h
      exact hI (S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r.val out j I h)
    simp only [hz, tsum_zero]
  have hphys := lastMode_ultravioletPhysicalError_norm_eq_sameGrid Q L packing D member sites
    a c radius p hp hK T y cut r out actual hactual κ ρ s
  have hcancel := lastMode_compensatedOuterChartNorm_of_ultravioletError
    setup p Γ θ κ ρ s hκ hρ hs b' x' reflected V hV hτ hphase hBulk
  dsimp only at hcancel hphys
  simp only [x', x, neg_neg] at hcancel hphys
  exact hcancel.trans hphys.symm

set_option backward.isDefEq.respectTransparency false in
/-- The physical row estimate controls the signed-dual compensated
input at the bare annulus on the same character grid. The sign and relative gauge
are common to both ultraviolet terms, and the localized affine
compensation cancels exactly (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatedOuterChartNorm_eq_physicalError_of_matchedEndpoint
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (a c radius : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
      momentumTorusDistance (M.infrared.shell.p ω) (M.infrared.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≠ ⊤)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (hT : T ∈ A.tori)
    (cut : TorusFirstStepCutoff) (r : {x : ℝ // 0 < x}) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let x' j := -x j
    let b j := (out j).2
    let b' j := !b j
    let log := S.ultravioletSiteLog β ξ hT cut r.val out
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) →
    let actual U := (monomialBasis d).coord U (∑' j, log j)
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (v : Bool) := if v then volume * (f * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let physical (U : Finset (Fin (2 * d))) :=
      actual U * ∏ j, weight (b (U.orderEmbOfFin rfl j))
    let reflected (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b' j then (1 : ℂ) else -torusFirstStepModeGauge y) *
        ((r.val : ℂ)⁻¹ ^ U.card * actual U)
    let rows (u : Fin (2 * d) → Bool) (pos : Fin (2 * d) → HexCoord ⧸ Γ)
        (k : Finset (Fin (2 * d)) → ℂ) :=
      lastModeUltravioletRelativeRows Γ τ
        (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows u pos k))
    let P := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p
      (movingFirstStepSignedKernel Q D L packing r.val sites member)
    let V := (movingFirstStepPhysicalInteraction Q L packing D member sites a c radius p hp hK).toJetKernel
    let coeff : JetLocalCoefficients :=
      { nu := fun ω => if ω = 0 then M.physical.y.1 else star M.physical.y.1
        slope := fun ω a =>
          let v := if a = 0 then M.physical.y.2.1 else M.physical.y.2.2
          if ω = 0 then v else -star v
        quartic := 0 }
    M.bulk.initialInteraction = V.add (JetKernel.localize p s coeff) →
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      ((if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1)) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ v z, ‖τ v z‖ = 1) (hphase : ∀ n α j z, ‖phase n α j z‖ = 1)
      (hV : V.FiniteAt κ ρ s) (hBulk : M.bulk.initialInteraction.FiniteAt κ ρ s),
    let U := finiteVolumeJetChartEncode Γ κ ρ s hρ hs (rows b' x' reflected)
      (lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b' x' reflected)
    let X := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (U + lastMode_compensatingChart Γ τ κ ρ s M.physical)
    let bulk := M.bulk.initialInteraction.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk
    ENNReal.ofReal ‖X - bulk‖ = finiteVolumeJetRowNorm Γ (fun n α z =>
      P n α z - finiteVolumeBBFAlternatingRow Γ τ (rows b x physical n) α z) κ ρ s := by
  intro Γ p s hs θ τ x x' b b' log hlog actual volume nsite f rB rW weight physical reflected rows
    P V coeff hEndpoint phase hτ hphase hV hBulk U X bulk
  have hactual (I : Finset (Fin (2 * d)))
      (hI : (I.filter (fun j => (out j).2 = true)).card ≠
        (I.filter (fun j => (out j).2 = false)).card) : actual I = 0 := by
    let read := ((monomialBasis d).coord I).toContinuousLinearMap
    change read (∑' j, log j) = 0
    rw [read.map_tsum (firstSourceExternal_norm_summable_of_coordinates log hlog).of_norm]
    have hz (j : ℕ) : read (log j) = 0 := by
      by_contra h
      exact hI (S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r.val out j I h)
    simp only [hz, tsum_zero]
  have hphys := lastMode_ultravioletPhysicalError_norm_eq_sameGrid Q L packing D member sites
    a c radius p hp hK T y cut r out actual hactual κ ρ s
  exact (M.compensatedOuterChartNorm_of_ultravioletError Γ θ κ ρ hκ hρ b' x' reflected V
    hEndpoint hτ hphase hV hBulk).trans hphys.symm

end TiltedIsing.Impl.Transfer
