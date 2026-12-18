-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonOutgoing
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYMultiReceiving
import Mathlib.Tactic

/-! # Transport from normalized ordered fields to the prepared Y masses -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- Physical preparation uses the one-source trim for a singleton and
the normalized ordered field at multi-source orders. The native endpoint
shares the exact normalized field whenever the signed recurrence holds. -/
theorem p8YPrepared_succ_discMass_of_untrimmed :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) {κ ρ : ℝ},
    0 < κ → κ ≤ cap → 0 < ρ →
    ∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge),
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let l := List.ofFn e
    let ζ := T.prescription.normalization j
    let K := sourceRGRawNormalize ζ (orderedField (B.paired j) (B.sourcePrepared j) l)
    let N : SourceWord → Raw := fun v n α x => T.signedLatticeReadout j n α x v.get
    let L := sourceRGRawNormalize ζ (orderedField (B.paired j) N l)
    let W : Raw := fun n α x => T.signedLatticeReadout (j+1) n α x e
    let t := infraredScale T.native.shell (j+1)
    let mass (U : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ t 0 z * ‖U z.1 z.2.1 z.2.2‖
    (∀ u, l = [u] → sourceBilinearMass κ (infraredScale T.native.shell j) (bilinear u K) < ⊤) →
    mass K → SourceRGRawExteriorField K → mass L → SourceRGRawExteriorField L → W = L →
    mass (B.sourcePrepared (j+1) l) ∧ mass W ∧
      SourceRGRawExteriorField (B.sourcePrepared (j+1) l) ∧ SourceRGRawExteriorField W := by
  obtain ⟨cap, hcap, hSingle⟩ := p8YPhysical_singleton_succ_discMass_of_untrimmed T
  refine ⟨cap, hcap, ?_⟩
  intro hT j κ ρ hκ hcap hρ m hm e B l ζ K N L W t mass hBil hK hKE hL hLE hW
  have hl : 0 < l.length := by simpa only [l, List.length_ofFn] using hm
  have hPhysical : mass (B.sourcePrepared (j+1) l) ∧ SourceRGRawExteriorField (B.sourcePrepared (j+1) l) := by
    rcases he : l with _ | ⟨u, _ | ⟨v, fs⟩⟩
    · simp only [he, List.length_nil, Nat.lt_irrefl] at hl
    · have hc := hSingle hT j u hκ hcap hρ
      have h : K = sourceRGRawNormalize ζ (orderedField (B.paired j) (B.sourcePrepared j) [u]) := by
        simp only [K, he]
      exact hc (h ▸ hKE) (h ▸ hBil u he) (h ▸ hK)
    · have hP := p8YPhysicalPrepared_succ_multi_of_isMatched T hT j u v fs
      change B.sourcePrepared (j+1) (u :: v :: fs) = _ at hP
      have hK' : B.sourcePrepared (j+1) (u :: v :: fs) = K := by simpa only [K, he] using hP
      exact hK'.symm ▸ ⟨hK,hKE⟩
  exact ⟨hPhysical.1, hW.symm ▸ hL, hPhysical.2, hW.symm ▸ hLE⟩

end TiltedIsing.Impl.RG
