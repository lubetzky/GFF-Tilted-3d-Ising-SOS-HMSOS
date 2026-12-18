-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalJointBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalRootProfile
import Mathlib.Tactic

/-! # Joint chart budget from the principal BBF prices and weighted receiver -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

/-- Sum the actual chart rows over both connected orders and emitted degrees
from the selected-line and patch prices, and the rooted activity at that price. -/
theorem uvFieldLongPrincipal_jointBudget_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) {T : RGTorusShape}
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (w : LiquidHoneycombWeights)
    (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle) (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (V : Finset (UVNativeFieldEndpoint T)) (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    {η M v s sMax a u ρ A cap : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hv : 0 < v)
    (hs : 0 < s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hu : 0 < u) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hcap : 0 < cap) (hAcap : A ≤ cap) (δ L budget : ℝ≥0∞)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) :
    let t := ρ * Real.sqrt s * cap
    let K := 4 * Real.exp 4
    let recv e (z : JetLeg × S) := ‖receive e z‖ * s ^ z.1.2.order *
      Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) e z.2.val))
    let pin e := ∑ α : JetLeg, recv e (α, ⟨0, hRoot⟩)
    (∀ k P (h : UVNativeTupleHistory (k := k) P),
      ⟨h.assign (n := 1) (fun _ => 0), rfl⟩ ∈ uvFieldLongPrincipalHistories k V →
      uvPrincipalAllocatedPatchPrice C chart w G.twist η M (h.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T (a * Real.sqrt s) C x y)) ≤ L) →
    (∀ x, (∑' p : TorusFirstTreesInput T J[T], if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((t*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (ENNReal.ofReal (Real.exp (a^2*sMax/(2*u)) * Real.exp (u * vacuumTorusInputSize p)) *
          ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    (∀ e, ∑ z, recv e z ≤ A) →
    ((δ / (1-4*(L*δ/ENNReal.ofReal v))) * ENNReal.ofReal (∑ e, pin e *
        Real.exp (a * Real.sqrt (s * (uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) e 0 + 1)))) ≤ budget) →
    ∃ B : ℕ → ℕ → ℝ≥0∞,
      (∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α, q⟩ *
          (match k with
          | 0 => 0
          | k+1 => if Even (n+2) then
              uvFieldLongPrincipalImageMass D β ξ hT cut G.twist C (k := k) V ⟨n, α, q⟩ S hRoot
                receive (uvSectionFieldLength D hT 0)
            else 0))) ≤ B k n) ∧
      (∑' k, ∑' n, B k n) ≤
        ENNReal.ofReal (Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) *
          (s⁻¹ ^ 2 * cap⁻¹)) * budget := by
  intro t K recv pin hpatch hline hsite hRecv hProfile
  have hpin e : 0 ≤ pin e := Finset.sum_nonneg fun α _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hs.le _)) (Real.exp_nonneg _)
  apply uvFieldLongPrincipal_jointBudget_of_rootProfile β ξ hT cut G.twist C V S hRoot
    receive ha hs hρ hA hcap hAcap budget hRecv
  intro slot
  exact (uvFieldLongPrincipal_rootProfile_of_patchPrices Q hT cut w d hd hangle hcut G C chart V
    pin hpin hη hM (show 0 ≤ t by dsimp [t]; positivity) hv hs.le hMax ha hu δ L hdet
    hpatch hline hsite slot).trans hProfile

end TiltedIsing.Impl.RG.Packet3
