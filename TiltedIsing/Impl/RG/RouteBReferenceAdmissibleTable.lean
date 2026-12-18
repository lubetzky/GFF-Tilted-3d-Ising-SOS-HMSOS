-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsPhysicalMember
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives

/-! # Price the reference table in the prescribed expansion's old units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- The reference chart's finite history picks the same rational
multiplier as the native full history at its last coordinate. -/
theorem routeB_referencePairControl_of_nativeShellBounds
    (A : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {κ c₁ cΓ : ℝ} :
    let G := physicalNativeShellChart A
    SourceRGShellBounds G j κ c₁ cΓ (criticalComplexShells G (nativeStepRatio G g) true j) →
    Nonempty (JetKernelTreeShellControl
      ((physicalKernelChart A true).pair (routeBReferenceCovarianceHistory G g j))
      κ (infraredScale G.shell j) c₁ cΓ) := by
  intro G h
  let H := routeBReferenceCovarianceHistory G g j
  have hZ : physicalShellRatio H j = nativeStepRatio G g j := physicalShellRatio_at_last H
  have hMult : criticalComplexShells G (physicalShellRatio H) true j =
      criticalComplexShells G (nativeStepRatio G g) true j := by
    funext w q
    simp only [criticalComplexShells_reference_eq, hZ]
  have hPair : (physicalKernelChart A true).pair H =
      sourceRGShellPairing G (criticalComplexShells G (nativeStepRatio G g) true j) := by
    simp only [KernelChart.pair, sourceRGShellPairing]
    change jetKernelOneStepShellPairingData G.shell.p (jetShellMultiplierJets
      (fun w => jetShellInverseDensity 1 (criticalComplexShells G (physicalShellRatio H) true j w))) = _
    rw [hMult]
  rw [show routeBReferenceCovarianceHistory G g j = H from rfl, hPair]
  exact h.1.2

/-- Reference quartics, ratios, amplitudes and linear shell bounds price
the actual restored expansion table. The first paired shell has its own
UV ratio, while later shells use the old field units. -/
theorem routeBRestoredInitialOrdinaryQuartic_table_of_referenceBounds
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) {κ c₁ cΓ Cz Cs δ : ℝ} (hδ : 0 ≤ δ) (hz : 0 ≤ Cz)
    (hCs : 0 ≤ Cs) :
    let D := physicalKernelChart A false
    let G := physicalNativeShellChart A
    let R := physicalKernelChart A true
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    (∀ j, ‖packet7C3Quartic G g j‖ ≤ δ) →
    (∀ j, ‖nativeStepRatio G g j‖ ≤ Cz * δ ^ 2) →
    (∀ j, ‖nativeStepRatio G g j‖ ≤ 1 / 96) →
    (∀ j e t, ‖c e t * packet7C3Density G g j
      (packet7C3Chirality (referenceLatticeOrientedFlavor G t))‖ ≤ Cs) →
    (∀ j, Nonempty (JetKernelTreeShellControl (R.pair (routeBReferenceCovarianceHistory G g j))
      κ (infraredScale G.shell j) (c₁/2) (cΓ/2))) →
    ∀ j, ‖(X.history j).1‖ ≤ δ ∧ ‖(X.history j).2‖ ≤ Cz * δ^2 ∧
      ‖X.outgoing j‖ ≤ Cz * δ^2 ∧ (∀ e v u, ‖X.source j e v u‖ ≤ Cs) ∧
      D.item5ShellControl j (X.oldPair j) κ c₁ cΓ 1 := by
  intro D G R X hQuartic hRatio hNear hDensity hPair j
  have hQ : ‖(X.history j).1‖ ≤ δ := by
    change ‖((0, 0, packet7C3Quartic G g j) : JetFlowLocalVector)‖ ≤ δ
    simpa only [Prod.norm_def, norm_zero, max_self, max_le_iff] using
      And.intro hδ (And.intro hδ (hQuartic j))
  have hZ : ‖(X.history j).2‖ ≤ Cz * δ^2 := by
    change ‖routeBReferenceIncoming G g j‖ ≤ Cz * δ^2
    cases j with
    | zero => simpa only [routeBReferenceIncoming, norm_zero] using mul_nonneg hz (sq_nonneg δ)
    | succ j => exact hRatio (j+1)
  refine ⟨hQ, hZ, hRatio (j+1), ?_, ?_⟩
  · intro e v u
    change ‖(if v = u then c e.2 v * packet7C3Density G g j
      (packet7C3Chirality (referenceLatticeOrientedFlavor G v)) else 0)‖ ≤ Cs
    split_ifs
    · exact hDensity j e.2 v
    · simpa only [norm_zero] using hCs
  · obtain ⟨S⟩ := hPair j
    cases j with
    | zero =>
      change Nonempty (JetKernelTreeShellControl (R.pair (routeBReferenceCovarianceHistory G g 0))
        κ (infraredScale G.shell 0) c₁ cΓ)
      exact ⟨S.monoConst (by linarith [S.line_pos]) (by linarith [S.gram_pos])⟩
    | succ j =>
      let H := routeBReferenceCovarianceHistory G g (j+1)
      have hZeta : ‖KernelChart.z H‖ ≤ 1/96 := hNear (j+1)
      have h := R.oldUnitPair_shellControl H S hZeta
      change Nonempty (JetKernelTreeShellControl (R.oldUnitPair H)
        κ (infraredScale G.shell (j+1)) c₁ cΓ)
      rw [show 2 * (c₁/2) = c₁ by ring, show 2 * (cΓ/2) = cΓ by ring] at h
      exact ⟨h⟩

end TiltedIsing.Impl.RG.Packet3
