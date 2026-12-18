-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingOnsiteChartMatch
public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkCorrection
import Mathlib.Tactic

/-! # The full compensating chart in the planar periodization gauge -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The actual torus compensating chart is the twisted periodization
of the six planar quadratic words after exterior projection. This
allows the common local correction to cancel when measuring the
initial chart discrepancy (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_alternatingCompensatingChart_eq_periodized
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (p : Fin 2 → ℝ × ℝ) (P : PhysicalDispersionSetup) :
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (χ (a i.succ)).compAddMonoidHom Γ.subtype
    let K (i : Fin 2 × Option (Fin 2)) :=
      jetLocalQuadratic p i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
        (lastMode_compensatingJetCoefficient P i.1 i.2)
    let V := JetKernel.finSum K
    ∀ (hphase : ∀ n a i γ, ‖phase n a i γ‖ = 1)
      (hK : ∀ i, (K i).FiniteAt κ ρ s) (hV : V.FiniteAt κ ρ s),
    witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs (lastMode_compensatingChart Γ τ κ ρ s P) =
      V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV := by
  intro χ phase K V hphase hK hV
  let A := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
  let U (i : Fin 2 × Option (Fin 2)) :=
    lastMode_onsiteJetChart Γ τ κ ρ s i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
      (lastMode_compensatingJetCoefficient P i.1 i.2)
  have hproj (i : Fin 2 × Option (Fin 2)) :
      A (U i) = (K i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hK i) :=
    lastMode_alternatingOnsiteJetChart_eq_periodized Γ τ hτ κ ρ s hκ hρ hs
      p i.1 _ _ hphase (hK i)
  change A (lastMode_compensatingChart Γ τ κ ρ s P) = _
  rw [show lastMode_compensatingChart Γ τ κ ρ s P = ∑ i, U i from
    (Fintype.sum_prod_type U).symm, map_sum]
  simp_rw [hproj]
  apply lp.ext
  funext i
  obtain ⟨n, a, x⟩ := i
  let W : ℂ := finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩
  rw [lp.coeFn_sum, Finset.sum_apply]
  change (∑ j, W * (K j).periodizedRelativeRow Γ (n + 1) a (phase n a) x) =
    W * V.periodizedRelativeRow Γ (n + 1) a (phase n a) x
  rw [← Finset.mul_sum]
  apply congrArg (W * ·)
  let Q := (ℤ × ℤ) ⧸ Γ
  let e := finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))
  let f (j : Fin 2 × Option (Fin 2)) (γ : Fin (n + 1) → Γ) :=
    (∏ k, phase n a k (γ k)) * (K j).value (n + 2) a (Fin.cons 0 (e (x, γ)))
  have hsum (j : Fin 2 × Option (Fin 2)) : Summable (f j) :=
    ((K j).periodizedRelativeRow_summable Γ n a (phase n a) (hphase n a)
      (x : Fin (n + 1) → Q) hκ hρ hs (hK j)).of_norm
  change (∑ j, ∑' γ, f j γ) = _
  rw [← Summable.tsum_finsetSum (fun j _ => hsum j)]
  apply tsum_congr
  intro γ
  change (∑ j, f j γ) = (∏ k, phase n a k (γ k)) *
    V.value (n + 2) a (Fin.cons 0 (e (x, γ)))
  exact (Finset.mul_sum _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The incoming torus chart and the matched planar endpoint carry the
same compensating jet. Their discrepancy equals the discrepancy of the
uncompensated ultraviolet charts when the bulk endpoint has its
compensated form (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.compensatedOuterError_eq_of_bulkEndpoint
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (torusUV : FiniteVolumeJetChart Γ) (bulkUV : JetKernel M.infrared.shell.p) :
    let p := M.infrared.shell.p
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (χ (a i.succ)).compAddMonoidHom Γ.subtype
    let K (i : Fin 2 × Option (Fin 2)) :=
      jetLocalQuadratic p i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
        (lastMode_compensatingJetCoefficient M.physical i.1 i.2)
    let B := JetKernel.finSum K
    ∀ (hτ : ∀ v x, ‖τ v x‖ = 1) (hphase : ∀ n a i γ, ‖phase n a i γ‖ = 1)
      (hK : ∀ i, (K i).FiniteAt κ ρ s) (hB : B.FiniteAt κ ρ s)
      (hUV : bulkUV.FiniteAt κ ρ s) (hBulk : M.bulk.initialInteraction.FiniteAt κ ρ s),
    M.bulk.initialInteraction = bulkUV.add B →
    let A := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
    A (torusUV + lastMode_compensatingChart Γ τ κ ρ s M.physical) -
      M.bulk.initialInteraction.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk =
    A torusUV - bulkUV.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hUV := by
  intro p s hs τ χ phase K B hτ hphase hK hB hUV hBulk hExact A
  have hp := lastMode_alternatingCompensatingChart_eq_periodized Γ τ hτ κ ρ s hκ hρ hs
    p M.physical hphase hK hB
  have hSum : (bulkUV.add B).FiniteAt κ ρ s := hExact ▸ hBulk
  have hAdd := witnessLastMode_periodizedChart_add bulkUV B Γ phase hphase κ ρ s hκ hρ hs
    hUV hB hSum
  have ht : M.bulk.initialInteraction.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk =
      (bulkUV.add B).periodizedChart Γ phase hphase κ ρ s hκ hρ hs hSum := by
    congr
  rw [show A (torusUV + lastMode_compensatingChart Γ τ κ ρ s M.physical) =
      A torusUV + A (lastMode_compensatingChart Γ τ κ ρ s M.physical) from map_add A _ _,
    show A (lastMode_compensatingChart Γ τ κ ρ s M.physical) =
      B.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hB from hp, ht, hAdd]
  abel

end TiltedIsing.Impl.Transfer
