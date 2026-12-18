-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionAllInputSizeProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeTuplePin
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerDistance
import Mathlib.Tactic

/-! # The all-input tuple pin budget from the tagged estimate -/

public section

open Classical
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

/-- The tagged tuple estimate supplies the all-input pin cap. `hSpec` and `hStencil` are the
full-disc outputs of `uvTaggedNativeFastSample_masses_uniform_on_disc`; `hdet` and `hActivity` are
the chart outputs of `uvUnaryTorusPatchActivity_siteCap_eventually` and
`uvNativeTuple_rootedActivity_le_of_incidentCap`; `hLine` is the selected-support row estimate.
The weighted pinned-leg input `hBw` is the 
`uvPinnedLegNorm_weighted_tsum_le_of_packetMember_caps_and_floorRate`. -/
theorem uvSectionNativeHistory_allInputTuplePin_of_taggedEstimate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (chart : ∀ p : TorusFirstTreesInput T J[T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M scale v : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M) (hscale : 0 < scale) (hv : 0 < v)
    (Gline δ : ℝ≥0∞) (B : ℕ → ℝ) (Bw a s' : ℝ) (ha : 0 ≤ a)
    (hSpec : (Fintype.card X[T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[T]) ℂ,
        ‖uvTaggedNativeFastSample G S O z χ‖) ≤ M)
    (hStencil : (Fintype.card X[T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[T]) ℂ,
        ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
          uvTaggedNativeFastSample G S O z χ - 1‖) ≤ A₀)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0)
    (hLine : ∀ x, (∑' y,
      ENNReal.ofReal (4 * Real.exp 4) *
        (2 * vacuumTorusSelectedSupportLine T 0
          (uvTaggedSiteCovariance G S O cut r G.sites z) x y)) ≤ Gline)
    (hActivity : ∀ x, (∑' p : TorusFirstTreesInput T J[T],
      if x ∈ torusFirstTreesInputSupport p then
        (if p.isLeft then
          ENNReal.ofReal (Real.exp ((scale * (4 * Real.exp 4)) *
            (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
            (ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize p)) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))
        else 0) *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
            (torusFirstTreesInputSupport p)
      else 0) ≤ δ)
    (hBw : (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt ((s' / 2) *
          (uvSectionOwnerDist T 0 x.1 + 1))))) ≤ ENNReal.ofReal Bw)
    (hPinBudget : ∀ n, (δ / (1 - 4 * (Gline * δ / ENNReal.ofReal v))) *
      ENNReal.ofReal Bw ≤ ENNReal.ofReal (scale * B n)) :
    ∀ n (slot : ∀ (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T]),
      (h : {h : UVNativeTupleHistory P // 0 < h.degree}) → Fin h.val.degree),
      (∑' k : ℕ, ∑' P : Fin (k+1) → TorusFirstTreesInput T J[T],
        ∑' h : {h : UVNativeTupleHistory P // 0 < h.degree},
          ((∏ l : Fin (k+1), ENNReal.ofReal
              (Real.exp (η * vacuumTorusInputSize (P l)))) *
            ENNReal.ofReal (scale^h.val.degree)) *
            ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                (uvTaggedSiteCovariance G S O cut r G.sites z)
                (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                (h.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
            ENNReal.ofReal
              (uvPinnedLegNorm G S O ix cut r
                (h.val.emitter (slot k P h)).2)) ≤ ENNReal.ofReal (scale * B n) := by
  classical
  let extra (p : TorusFirstTreesInput T J[T]) :=
    ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize p))
  let leg (x : QuotientHexVertex (rgPeriodLattice T.basis)) :=
    ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x)
  have hLeg : (∑' x : QuotientHexVertex (rgPeriodLattice T.basis), leg x) ≤
      ENNReal.ofReal Bw := by
    calc
      _ ≤ ∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
          leg x * ENNReal.ofReal (Real.exp (a * Real.sqrt ((s' / 2) *
            (uvSectionOwnerDist T 0 x.1 + 1)))) := by
        apply ENNReal.tsum_le_tsum
        intro x
        have hweight : 1 ≤ ENNReal.ofReal (Real.exp (a * Real.sqrt ((s' / 2) *
            (uvSectionOwnerDist T 0 x.1 + 1)))) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))
        calc
          leg x = leg x * 1 := by simp
          _ ≤ _ := mul_le_mul' le_rfl hweight
      _ ≤ ENNReal.ofReal Bw := by simpa [leg] using hBw
  let extraTag (p : TorusFirstTreesInput T J[T]) := extra p
  let tagActivity (p : TorusFirstTreesInput T J[T]) :=
    if p.isLeft then
      ENNReal.ofReal (Real.exp ((scale * (4 * Real.exp 4)) *
        (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (extraTag p * ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))
    else 0
  have hTagged := uvTaggedNativeTuple_pinnedHistoryMass_le_of_spectralMass
    Q hT G cut S O w hw r hr hsep z hslow
    (∅ : Finset CoefficientRgEdge) chart hy₀ hy₁ hy₂ hη hA₀ hA₀η hM
    (t := scale) (α := 0) (v := v) (le_of_lt hscale) hv Gline δ extraTag leg
    hSpec hStencil hdet hLine (by
      simpa [tagActivity, extraTag, extra] using hActivity)
  have hReserveZero {k : ℕ} {P : Fin (k+1) → TorusFirstTreesInput T J[T]}
      (h : UVNativeTupleHistory P) : h.selectedReserve 0 = 1 := by
    rw [UVNativeTupleHistory.selectedReserve]
    dsimp only [physicalFieldCoordinateLineWeight]
    simp only [firstIntegrationSpatialWeight, zero_mul, Real.exp_zero, Finset.prod_const_one]
  intro n slot
  have hTaggedSlot := hTagged slot
  calc
    _ ≤ (δ / (1 - 4 * (Gline * δ / ENNReal.ofReal v))) *
        (∑' x : QuotientHexVertex (rgPeriodLattice T.basis), leg x) := by
      simpa only [extraTag, extra, leg, hReserveZero, ENNReal.ofReal_one, mul_one] using hTaggedSlot
    _ ≤ (δ / (1 - 4 * (Gline * δ / ENNReal.ofReal v))) * ENNReal.ofReal Bw :=
      mul_le_mul' le_rfl hLeg
    _ ≤ ENNReal.ofReal (scale * B n) := by
      exact hPinBudget n

end TiltedIsing.Impl.RG.Packet3
