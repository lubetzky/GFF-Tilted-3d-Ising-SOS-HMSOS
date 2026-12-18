-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteImageFibre

/-! # Exterior readout of native UV outgoing image coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The ordered inverse Fourier coefficients reconstruct any native grid
generator in the zero-jet quotient site basis. -/
theorem physicalT3_uvAssignedSiteReadout_reconstruct
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (v : GeneratorSpace G.modes) :
    (∑ a : Fin 4, ∑ x : Q[T], physicalT3AssignedSiteReadout G v a x •
      physicalT3SiteGenerator G D ((a, JetMultiIndex.zero), x)) = v := by
  let f (j : Fin (2 * G.modes)) (x : Q[T]) := physicalT3AssignedSlotSiteCoefficient G j x
  let site (a : Fin 4) (x : Q[T]) := physicalT3SiteGenerator G D ((a, JetMultiIndex.zero), x)
  let lab := physicalT3AssignedSlotLabel G
  have h (x : Q[T]) :
      (∑ a : Fin 4, physicalT3AssignedSiteReadout G v a x • site a x) =
        ∑ j, (v j * f j x) • site (lab j) x := by
    simp only [physicalT3AssignedSiteReadout, Finset.sum_smul, lab, f]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (physicalT3AssignedSlotLabel G j)]
    · simp only [ite_true]
    · intro a _ ha
      simp only [ite_eq_right (Ne.symm ha), zero_smul]
    · simp
  change (∑ a, ∑ x, physicalT3AssignedSiteReadout G v a x • site a x) = v
  rw [Finset.sum_comm]
  simp only [h]
  rw [Finset.sum_comm]
  simp_rw [mul_smul, ← Finset.smul_sum]
  dsimp only [f, site, lab]
  simp_rw [← physicalT3AssignedSlot_eq_siteSum G D]
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin (2 * G.modes))).sum_repr v

/-- The ordered word of an original UV history, multiplied by its signed
BBF factor, reads the outgoing-image coefficient at every receiving word
on the actual grid. All receiving sites are still absolute in this identity. -/
theorem physicalT3_uvFieldImageWord_readout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {e : ℕ}
    (p : Fin e → Fin (Fintype.card X[T]) × Fin 2)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q) (b : ℂ) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    b • ExteriorAlgebra.ιMulti ℂ e (fun i => L (physicalTorusOuterWordVector (p i))) =
      ∑ α : Fin e → Fin 4, ∑ x : Fin e → Q[T],
        (∑ q : Fin e → X[T], ∑' γ : Fin e → Γ[T], b *
          ∏ i, physicalT3UVReceivingImage G S O cut r o (p i) (α i) (x i) (q i) (γ i)) •
        ExteriorAlgebra.ιMulti ℂ e (fun i =>
          physicalT3SiteGenerator G D ((α i, JetMultiIndex.zero), x i)) := by
  intro D L
  let W := (ExteriorAlgebra.ιMulti ℂ e (M := GeneratorSpace G.modes)).toMultilinearMap
  let u (i : Fin e) := L (physicalTorusOuterWordVector (p i))
  let a i (z : Fin 4 × Q[T]) := physicalT3AssignedSiteReadout G (u i) z.1 z.2
  let v (z : Fin 4 × Q[T]) := physicalT3SiteGenerator G D ((z.1, JetMultiIndex.zero), z.2)
  let equiv := Equiv.arrowProdEquivProdArrow (Fin e) (fun _ => Fin 4) (fun _ => Q[T])
  have hu (i : Fin e) : u i = ∑ z, a i z • v z := by
    rw [Fintype.sum_prod_type]
    exact (physicalT3_uvAssignedSiteReadout_reconstruct G D (u i)).symm
  change b • W u = _
  rw [funext hu, W.map_sum, Finset.smul_sum]
  simp_rw [W.map_smul_univ, smul_smul]
  rw [← equiv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ => ?_
  have himage := (physicalT3_uvFieldImageProduct G S O cut r G.sites p o ho α x b).2
  dsimp only at himage
  change (b * ∏ i, physicalT3AssignedSiteReadout G (u i) (α i) (x i)) •
    W (fun i => v (α i, x i)) = _
  rw [himage]
  rfl

end TiltedIsing.Impl.RG.Packet3
