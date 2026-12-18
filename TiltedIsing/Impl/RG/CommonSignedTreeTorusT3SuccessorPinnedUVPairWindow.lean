-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPinnedUVOutgoing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorFirstShellReceivingSquares
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import Mathlib.Tactic

/-! # A pinned UV quartic with a window on the contracted pair -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The contracted pair on the original ordered black and white slots of a lifted
UV quartic. The window can depend on the whole lifted outgoing tuple. -/
@[expose] noncomputable def physicalT3PinnedUVInternalPair
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p) (b w : Pt)
    (W : Fin 2 → Fin 2 → Finset (Q[T] × Q[T])) : ℂ :=
  ∑ f, ∑ g, ∑ u ∈ W f g,
    physicalT3UVReceivingCoefficient G S O 0 1 (torusFirstStepModeCoordinates.symm b) (jetBlackLabel f) u.1 *
    quotientShellPairing G (movingNativeChart O) V 0
      ((jetBlackLabel f, JetMultiIndex.zero), u.1) ((jetWhiteLabel g, JetMultiIndex.zero), u.2) *
    physicalT3UVReceivingCoefficient G S O 0 0 (torusFirstStepModeCoordinates.symm w) (jetWhiteLabel g) u.2

/-- The two internal receiving slots cost only a paired shell bound.
It applies to the signed window and to its signed complement, with the
same charge for both. -/
theorem physicalT3_pinnedUVInternalPair_norm_le_of_shellBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p) (b w : Pt)
    (W : Fin 2 → Fin 2 → Finset (Q[T] × Q[T]))
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁)
    (hd : ∀ i, ‖physicalTorusUVJetFactor G S O 0 i - 1‖ ≤ 1/2)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart (movingNativeChart O)) 0 < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart (movingNativeChart O)) 0 κ c₁ cΓ
      (PhysicalT2BulkHistory.shells (movingNativeChart O) V 0)) :
    ‖physicalT3PinnedUVInternalPair G S O V b w W‖ ≤
      16 * (c₁ / infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0) := by
  unfold physicalT3PinnedUVInternalPair
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _f : Fin 2, ∑ _g : Fin 2,
        4 * (c₁ / infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0) := by
      refine Finset.sum_le_sum fun f _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      exact physicalT3_uvMaskedPair_mass_le_of_shellBounds G S O V
        (torusFirstStepModeCoordinates.symm b) (torusFirstStepModeCoordinates.symm w)
        f g (W f g) hκ hc₁ hd hm hg
    _ = _ := by simp; ring

/-- With one exterior site pinned, the short changed UV factor times the
four original zero-image outgoing lines and a restricted internal pair
has summable spatial mass. The exterior test, if bounded by `L`, acts
on the same ordered surviving positions for either internal window.
The estimate extracts the lower comparison mark before the spatial sum. -/
theorem physicalT3_pinnedUVPairWindow_mass_le_of_patchBound
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p) (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁)
    (hd : ∀ i, ‖physicalTorusUVJetFactor G S O 0 i - 1‖ ≤ 1/2)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart (movingNativeChart O)) 0 < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart (movingNativeChart O)) 0 κ c₁ cΓ
      (PhysicalT2BulkHistory.shells (movingNativeChart O) V 0))
    (p : Fin 4 → Pt) (W : (Fin 4 → Pt) → Fin 2 → Fin 2 → Finset (Q[T] × Q[T]))
    (test : Pt → ℂ) (B B₀ sign : ℂ) (η : ℝ) {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (htest : ∀ x, ‖test x‖ ≤ L)
    (hB : ‖B - B₀‖ ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) * M) :
    let s := infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0
    let a := κ * Real.sqrt s
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (z : Pt) := firstIntegrationSpatialWeight a z * ‖f z‖
    Summable g →
    let c : Fin 4 → Fin 2 := ![1,0,1,0]
    let z (x : Fin 4 → Pt) : Fin 4 → Pt := ![0,x 1,x 2,x 3]
    let row (x : Fin 4 → Pt) :=
      (sign * (Nat.factorial 4 : ℂ) * (B - B₀) *
        physicalT3PinnedUVInternalPair G S O V (x 2) (x 3) (W x) * test (x 1)) *
      ∏ i, physicalT3OuterSiteLine (T := T) cut G.twist r (c i)
        (torusFirstStepModeCoordinates.symm (x 0 + p i)) (torusFirstStepModeCoordinates.symm (z x i)) 0
    let mass x := jetPositionWeight κ s ![0,x 1] * ‖row x‖
    Summable mass ∧ (∑' x, mass x) ≤
      Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        (‖sign‖ * (Nat.factorial 4 : ℝ) * M * (16 * (c₁ / s)) * L *
          (firstIntegrationSpatialWeight a (p 1 - p 0) * (∑' z, g z) ^ 4)) := by
  intro s a f g hsum c z row mass
  let δ := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4))
  let H := 16 * (c₁ / s)
  let C := ‖sign‖ * (Nat.factorial 4 : ℝ) * (δ * M) * H * L
  let amp (x : Fin 4 → Pt) := sign * (Nat.factorial 4 : ℂ) * (B - B₀) *
    physicalT3PinnedUVInternalPair G S O V (x 2) (x 3) (W x) * test (x 1)
  have hs : 0 ≤ s := div_nonneg (physicalNativeShellChart (movingNativeChart O)).shell.dStar.property.le
    (by positivity)
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (div_nonneg hc₁ hs)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
      (mul_nonneg (Real.exp_nonneg _) hM)) hH) hL
  have hamp (x : Fin 4 → Pt) : ‖amp x‖ ≤ C := by
    have hp : ‖physicalT3PinnedUVInternalPair G S O V (x 2) (x 3) (W x)‖ ≤ H :=
      physicalT3_pinnedUVInternalPair_norm_le_of_shellBounds G S O V _ _ _ hκ hc₁ hd hm hg
    simp only [amp, C, norm_mul, Complex.norm_natCast]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hp (norm_nonneg _)
        (by dsimp only [δ]; positivity))
      (htest _) (norm_nonneg _) (mul_nonneg (by dsimp only [δ]; positivity) hH)
  obtain ⟨hS, hmass⟩ := physicalT3_uvPinnedZeroImageRow_mass_le_of_factorBound T cut G.twist r hr
    κ s hκ hs p amp hC hamp hsum
  refine ⟨hS, hmass.trans_eq ?_⟩
  dsimp only [C, H, δ]
  ring

end TiltedIsing.Impl.RG.Packet3
