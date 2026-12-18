-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVModeAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterReceivingCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteImageFibre
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic

/-! # The outgoing image split on the ordinary UV quartic receiving fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The actual receiving coefficient of a single original outgoing site,
after the two physical projectors and the inverse UV jet factor. -/
@[expose] noncomputable def physicalT3UVReceivingCoefficient
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (colour : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) : ℂ :=
  let M := (G.projection (physicalNativeShellChart (movingNativeChart O)) (if j = 0 then 0 else 1)).comp
    (physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹)
  physicalT3AssignedSiteReadout G (M (physicalT3OuterProjectedSite G O colour q)) α x

/-- Split the actual native UV child's four outgoing image sums at their
all-zero array. The absorbing BBF multiplier is held fixed. Each
intermediate assignment keeps its actual receiving coefficient. -/
theorem physicalT3_ordinaryUVQuartic_outgoingImageSplit
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin 4 → Fin (Fintype.card X[T]) × Fin 2)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (α : Fin 4 → Fin 4) (x : Fin 4 → Q[T]) (b : ℂ) :
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let A i := physicalT3AssignedSiteReadout G (L (physicalTorusOuterWordVector (p i))) (α i) (x i)
    let line i (q : X[T]) (γ : Γ[T]) :=
      physicalT3OuterSiteLine cut G.twist r (p i).2 (o (rgBerezinCoordinateIndex T (p i).1))
        (o q) γ * physicalT3UVReceivingCoefficient G S O 0 (p i).2 q (α i) (x i)
    let row (q : Fin 4 → X[T]) (γ : Fin 4 → Γ[T]) :=
      (Nat.factorial 4 : ℂ) * b * ∏ i, line i (q i) (γ i)
    (∀ q, Summable (fun γ => ‖row q γ‖)) ∧
      (Nat.factorial 4 : ℂ) * (b * ∏ i, A i) =
        (∑ q, row q 0) + ∑ q, ∑' γ : {γ : Fin 4 → Γ[T] // γ ≠ 0}, row q γ.val := by
  intro L A line row
  have hA (i : Fin 4) : A i = ∑ q : X[T], ∑' γ : Γ[T], line i q γ := by
    have he := physicalT3_outerRetainedAssignedSiteReadout_eq_siteSum G S O cut r out 0
      (p i) o ho (α i) (x i)
    dsimp only [A, L, line, physicalT3UVReceivingCoefficient]
    simp_rw [tsum_mul_right]
    exact he
  have hline (i : Fin 4) (q : X[T]) : Summable (fun γ => ‖line i q γ‖) := by
    simpa only [line, norm_mul] using
      (physicalT3_outerSiteLine_summable_norm G cut r out (p i) q o ho).mul_right
        ‖physicalT3UVReceivingCoefficient G S O 0 (p i).2 q (α i) (x i)‖
  have habs (q : Fin 4 → X[T]) : Summable (fun γ => ‖row q γ‖) := by
    have hs := (Interface.interfaceGas_tsum_finPi_prod 4 (fun _ => Γ[T])
      (fun i γ => ‖line i (q i) γ‖)
      (fun i => by simpa only [norm_norm] using hline i (q i))).1
    simp only [norm_prod, norm_norm] at hs
    simpa only [row, norm_mul, norm_prod] using hs.mul_left ‖(Nat.factorial 4 : ℂ) * b‖
  refine ⟨habs, ?_⟩
  simp only [hA, Fintype.prod_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have htotal : (∑' γ, row q γ) = (Nat.factorial 4 : ℂ) * b *
      ∏ i, ∑' γ, line i (q i) γ := by
    dsimp only [row]
    rw [tsum_mul_left, tsum_product_images _ (fun i => hline i (q i))]
  rw [← htotal]
  let Z : Set (Fin 4 → Γ[T]) := {γ | γ ≠ 0}
  have hind (γ : Fin 4 → Γ[T]) :
      Z.indicator (row q) γ = if γ = 0 then 0 else row q γ := by
    by_cases h : γ = 0 <;> simp [Z, h]
  change (∑' γ, row q γ) = row q 0 + ∑' γ : Z, row q γ.val
  rw [tsum_subtype Z, tsum_congr hind]
  exact (habs q).of_norm.tsum_eq_add_tsum_ite 0

end TiltedIsing.Impl.RG.Packet3
