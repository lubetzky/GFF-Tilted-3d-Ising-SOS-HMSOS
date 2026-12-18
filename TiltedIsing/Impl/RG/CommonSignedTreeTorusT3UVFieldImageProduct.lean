-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVOutgoingSplit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteImageFibre
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct

/-! # Signed native outgoing images at an ordered UV receiving word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A signed native outgoing image at an arbitrary receiving slot. The
original UV line is evaluated at its intermediate site and image. The
receiving factor carries the retained projectors and inverse jet factor. -/
@[expose] noncomputable def physicalT3UVReceivingImage
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (p : Fin (Fintype.card X[T]) × Fin 2) (α : Fin 4) (x : Q[T])
    (q : X[T]) (γ : Γ[T]) : ℂ :=
  physicalT3OuterSiteLine cut G.twist r p.2 (o (rgBerezinCoordinateIndex T p.1)) (o q) γ *
    physicalT3UVReceivingCoefficient G S O 0 p.2 q α x

/-- At any fixed receiving word, the complete signed native image sum
equals the product of the retained slot coefficients. The original BBF
factor is held fixed, and no modulus is taken before identifying the sum. -/
theorem physicalT3_uvFieldImageProduct
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d e : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin e → Fin (Fintype.card X[T]) × Fin 2)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (α : Fin e → Fin 4) (x : Fin e → Q[T]) (b : ℂ) :
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let line i := physicalT3UVReceivingImage G S O cut r o (p i) (α i) (x i)
    let row (q : Fin e → X[T]) (γ : Fin e → Γ[T]) := b * ∏ i, line i (q i) (γ i)
    (∀ q, Summable (fun γ => ‖row q γ‖)) ∧
      (∑ q, ∑' γ, row q γ) = b * ∏ i,
        physicalT3AssignedSiteReadout G (L (physicalTorusOuterWordVector (p i))) (α i) (x i) := by
  intro L line row
  have hread (i : Fin e) :
      physicalT3AssignedSiteReadout G (L (physicalTorusOuterWordVector (p i))) (α i) (x i) =
        ∑ q, ∑' γ, line i q γ := by
    have h := physicalT3_outerRetainedAssignedSiteReadout_eq_siteSum G S O cut r out 0
      (p i) o ho (α i) (x i)
    dsimp only [L, line, physicalT3UVReceivingImage, physicalT3UVReceivingCoefficient]
    simp_rw [tsum_mul_right]
    exact h
  have hline (i : Fin e) (q : X[T]) : Summable (fun γ => ‖line i q γ‖) := by
    simpa only [line, physicalT3UVReceivingImage, norm_mul] using
      (physicalT3_outerSiteLine_summable_norm G cut r out (p i) q o ho).mul_right
        ‖physicalT3UVReceivingCoefficient G S O 0 (p i).2 q (α i) (x i)‖
  refine ⟨fun q => ?_, ?_⟩
  · have hs := (Interface.interfaceGas_tsum_finPi_prod e (fun _ => Γ[T])
        (fun i γ => ‖line i (q i) γ‖)
        (fun i => by simpa only [norm_norm] using hline i (q i))).1
    simp only [norm_prod, norm_norm] at hs
    simpa only [row, norm_mul, norm_prod] using hs.mul_left ‖b‖
  · simp only [hread, Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [row]
    rw [tsum_mul_left, tsum_product_images _ (fun i => hline i (q i))]

end TiltedIsing.Impl.RG.Packet3
