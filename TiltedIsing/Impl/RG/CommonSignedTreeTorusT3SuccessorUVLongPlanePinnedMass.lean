-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlanePin
import Mathlib.Tactic

/-! # Pointwise mass of an original plane address in pinned coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- The same independent signed plane row used in the length split is
bounded by its full patch and residual mass times the four pinned line
norms. The upper ordered test may depend on the whole address. -/
theorem physicalT3_planeUnaryUVOrder_pinnedRowMass_le_of_test
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    {n d : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput) (U : Finset (Fin (2*d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : ↥inputs) (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P.val) d)
    (test : ℂ) {M : ℝ} (htest : ‖test‖ ≤ M) :
    let label := firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P.val))
    let role := firstTreeChoiceRole (fun i => !(label i).2) h.1.val
    ∀ e : Fin 4 ≃ Fin (firstTreeRoleCount role .external),
      let src i := label (firstTreeRoleExternalSlot role h.1.property (e i))
      let dst i := firstTreeWindowOutput sites d (h.2.2.2 (e i))
      let p i := torusFirstStepModeCoordinates (src i).1
      let x i := torusFirstStepModeCoordinates (dst i).2
      let dh : firstTreeRoleCount role .external = 4 := by
        simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
      let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
      let f := K.externalKernel S.member
      let emit := uvUnaryPlaneWindowEmit site sites (Real.sqrt C.scale : ℂ) f
      let R := physicalT3PlaneOuterOrderRows D β ξ K.weights
        (fun a b => fast (site a - site b)) loc emit inputs 0 [] U
      (∀ i, (src i).2 = (![false,true,false,true] : Fin 4 → Bool) i) →
      x 0 = 0 →
      ENNReal.ofReal ‖test * R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩‖ ≤
        ENNReal.ofReal M *
          (uvUnaryPlaneQuarticMass D β ξ K.weights fast P.val (uvUnaryPlaneQuarticForgetOutput h dh) *
            ENNReal.ofReal (∏ i, ‖f ((![p 0, x 1-p 1, p 2-x 2, x 3-p 3] : Fin 4 → Pt) i)‖)) := by
  intro label role e src dst p x dh fast f emit R hcolour hpin
  let u : ℂ := Real.sqrt C.scale
  let a (i : Fin (firstTreeRoleCount role .external)) :=
    label (firstTreeRoleExternalSlot role h.1.property i)
  let b (i : Fin (firstTreeRoleCount role .external)) :=
    firstTreeWindowOutput sites d (h.2.2.2 i)
  let balance i := if (a i).2 then ‖u⁻¹‖ else ‖u‖
  let δ i := torusFirstStepModeCoordinates (if (a i).2 then (b i).2 - (a i).1 else (a i).1 - (b i).2)
  let v : Fin 4 → Pt := ![p 0, x 1-p 1, p 2-x 2, x 3-p 3]
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr C.scale_pos).ne'
  have hbalance : (∏ i, balance i) = 1 :=
    uvUnaryPlaneWindow_balance_prod e (fun i => (a i).2) hcolour hu
  have hv (i : Fin 4) : δ (e i) = v i :=
    uvUnaryPlaneWindow_displacement_eq_pinned src dst hcolour hpin i
  have hprod : (∏ i, balance i * ‖f (δ i)‖) = ∏ i, ‖f (v i)‖ := by
    rw [Finset.prod_mul_distrib, hbalance, one_mul, ← e.prod_comp (fun i => ‖f (δ i)‖)]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun z => ‖f z‖) (hv i)
  rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg test)]
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal htest)
  have hrow := physicalT3_planeUnaryUVOrder_windowMass_le D β ξ S O K site loc sites inputs U hsite P h dh
  change ENNReal.ofReal ‖R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩‖ ≤
    uvUnaryPlaneQuarticMass D β ξ K.weights fast P.val (uvUnaryPlaneQuarticForgetOutput h dh) *
      ENNReal.ofReal (∏ i, balance i * ‖f (δ i)‖) at hrow
  rwa [hprod] at hrow

end TiltedIsing.Impl.RG.Packet3
