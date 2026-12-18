-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleRootProfileGeneral
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedSelectedSupport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleActivity
import Mathlib.Tactic

/-! # The tagged native profile at a raw outgoing pin, all positive degrees -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The original regular root profile of every positive degree on a tagged covariance, with one
raw outgoing site fixed. The weight of a history is `t^degree` times the exponential of its regular
length. The endpoint pressure and the quotient line mass pay the full regular lower length before
any receiving factor; `t` enters only the activity reserve `η + 2 t (4e⁴) + 2 v ≤ rate`. -/
theorem uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (E : Finset CoefficientRgEdge)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M s t sMax a v rate Lfast : ℝ}
    (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsMax : s ≤ sMax) (ha : 0 ≤ a) (hv : 0 < v)
    (hreserve : η + 2*(t*(4 * Real.exp 4)) + 2*v ≤ rate)
    (g : Pt → ℝ) (hg : ∀ z, 0 ≤ g z) (hgs : Summable g)
    (root : X[T]) (δ₀ : ℝ≥0∞) :
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    let symbol := uvTaggedNativeFastSample G S O z
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    let δ := ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η))) * δ₀
    let L := ENNReal.ofReal (32 * Real.exp 4 * Lfast)
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol χ - 1‖) ≤ A₀ →
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    (let f (q : HexCoord ⧸ Γ[T]) := (Fintype.card X[T] : ℂ)⁻¹ *
        ∑ χ : χs, symbol χ * χ (-q)
     firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt s) f ≤ Lfast) →
    (∀ x, (∑' p : TorusFirstTreesInput T J[T,E], if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
      ENNReal.ofReal (Real.exp (rate * vacuumTorusInputSize p)) *
        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
      else 0) ≤ δ₀) →
    let P (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (P k q) // 0 < h.degree}
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, ((ENNReal.ofReal (t^j.2.2.val.degree) * ENNReal.ofReal
        (Real.exp (a * Real.sqrt (s * j.2.2.val.regularLength D hT j.2.1)))) *
        ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
          (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
        ENNReal.ofReal (vacuumShortQuotientLine T g (j.2.2.val.emitter (slot j)).2.1 root)) ≤
        (δ / (1-4*(L*δ/ENNReal.ofReal v))) * ENNReal.ofReal (4 * ∑' z, g z) := by
  intro C symbol χs δ L hspec hstencil hdet hfast hsite P A slot
  let leg := vacuumShortSupportLine T g (root,false)
  let extra (p : TorusFirstTreesInput T J[T,E]) :=
    ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * vacuumTorusInputSize p))
  let activity (p : TorusFirstTreesInput T J[T,E]) :=
    ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
  have hactivity := uvNativeTuple_rootedActivity_le_of_incidentCap activity hv.le hreserve δ₀ hsite
    (C := a^2 * sMax / (2*η))
  have hline (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' y, ENNReal.ofReal (4 * Real.exp 4) *
        (2 * vacuumTorusSelectedSupportLine T (a * Real.sqrt s) C x y)) ≤ L := by
    simp only [ENNReal.tsum_mul_left]
    rw [uvTaggedSelectedSupportLine_row_le_of_quotientMass G S O cut r hr hsep z hslow]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hfast (by norm_num))))).trans_eq ?_
    dsimp only [L]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.exp 4)]
    congr 1
    ring
  have hpin := uvTaggedNativeTuple_pinnedHistoryMass_le_of_spectralMass Q hT G cut S O w hw
    r hr hsep z hslow E chart hy₀ hy₁ hy₂ hη hA₀ hA₀η hM ht hv
    L δ extra leg hspec hstencil hdet hline hactivity
  apply uvNativeTuple_rootProfile_le_of_reservedMass_allDegrees D β ξ hT cut G.twist C E
    hs hsMax ha hη g hg root _ _ slot
  intro mark
  exact (hpin mark).trans (mul_le_mul' le_rfl (vacuumShortSupportLine_row_le T g hg hgs (root,false)))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
