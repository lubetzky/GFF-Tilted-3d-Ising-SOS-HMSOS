-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Preparation
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Tactic

/-! # A nonzero incoming ratio and kinetic-parallel residual -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The actual next-input operation on the physical chart divides this
nonzero residual slope once. The synthetic local history uses an
incoming ratio inside the complex-history ball. -/
theorem physicalT2_parallelSlope_regression (A : AdaptedInfraredCutoffData) :
    let C := physicalKernelChart A false
    let z : ℂ := 1/192
    let h : Hist 1 := Fin.snoc (fun _ : Fin 1 => ((0, 0, 0), 0)) ((0, C.unitJet, 0), z)
    let s := infraredScale C.shell 1
    let U := C.unitJet 0 0
    let y := ((C.input h (C.oldLocal h)).localReadout s).slope 0 0
    y = U/(1+z) ∧ y ≠ U/(1+z)^2
    := by
  intro C z h s U y
  let L := JetKernel.localize C.p s ⟨0, C.unitJet, 0⟩
  have hEnd : h (Fin.last 1) = ((0, C.unitJet, 0), z) := Fin.snoc_last _ _
  have hRatio : KernelChart.z h = z := congrArg Prod.snd hEnd
  have hEq : C.input h (C.oldLocal h) = L.normalize (1+z) := by
    unfold KernelChart.input KernelChart.oldLocal
    rw [hEnd, hRatio]
    apply JetKernel.ext_value
    funext n a x
    simp only [Nat.one_ne_zero, ite_false, KernelChart.embed, show C.loc = Loc.taylor from rfl,
      JetKernel.add, JetKernel.smul, JetKernel.normalize]
    have hzero : (jetLocalQuartic C.p 0).value n a x = 0 := by
      simp [jetLocalQuartic, JetKernel.onsite]
    rw [hzero]
    change (1+z)⁻¹^(n/2) * (L.value n a x + (C.kin 1 z).value n a x +
      (-1) * (C.kin 1 z).value n a x) + 0 = _
    ring
  have hRead : y = U/(1+z) := by
    have hy := congrArg (fun K : JetKernel C.p => (K.localReadout s).slope 0 0) hEq
    change y = ((L.normalize (1+z)).localReadout s).slope 0 0 at hy
    rw [hy]
    change (deriv (fun t : ℝ => (L.normalize (1+z)).symbol 1 (jetQuadraticLabels 0)
      (fun _ => t • jetMomentumBasis 0)) 0) = _
    simp_rw [JetKernel.symbol_normalize]
    rw [deriv_const_mul_field, show (1 + 1) / 2 = (1 : ℕ) by decide, pow_one]
    change (1+z)⁻¹ * (L.localReadout s).slope 0 0 = _
    have hs : 0 < s := div_pos C.shell.dStar.property (by positivity)
    rw [show L.localReadout s = ⟨0, C.unitJet, 0⟩ from
      JetKernel.localReadout_localize C.p s hs.ne' _]
    exact mul_comm _ _ |>.trans (div_eq_mul_inv _ _).symm
  refine ⟨hRead, ?_⟩
  rw [hRead]
  simpa only [one_mul] using
    physicalT2_parallelSlope_ne_double 1 U z one_ne_zero C.unit_ne
      (by norm_num [z]) (by norm_num [z])

end TiltedIsing.Impl.RG.Packet3
