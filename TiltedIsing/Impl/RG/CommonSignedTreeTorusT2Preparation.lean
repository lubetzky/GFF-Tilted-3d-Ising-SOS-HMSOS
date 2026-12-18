-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # Preparation in incoming and outgoing field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem physicalT2_localize_quadratic_normalize {p : Fin 2 → ℝ × ℝ}
    (s : ℝ) (ν : Fin 2 → ℂ) (H : Fin 2 → Fin 2 → ℂ) (l ζ : ℂ) (R : JetKernel p) :
    (((JetKernel.localize p s ⟨ν, H, 0⟩).add R).normalize ζ).add (jetLocalQuartic p l) =
      (JetKernel.localize p s ⟨fun w => ν w / ζ, fun w a => H w a / ζ, l⟩).add
        (R.normalize ζ) := by
  apply JetKernel.ext_value
  funext n a x
  have h4 : (jetLocalQuartic p 0).value n a x = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite]
  by_cases h2 : n = 2
  · subst n
    have hq (l' : ℂ) : (jetLocalQuartic p l').value 2 a x = 0 := by
      simp [jetLocalQuartic, JetKernel.onsite]
    simp only [JetKernel.add, JetKernel.normalize, JetKernel.localize, hq, add_zero,
      show 2 / 2 = (1 : ℕ) by decide, pow_one, JetKernel.finSum]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intro w _
      all_goals
        simp only [jetLocalQuadratic, JetKernel.onsite]
        split_ifs <;> simp only [mul_zero, div_eq_mul_inv] <;> ring
  · have hq (w : Fin 2) (m : JetMultiIndex) (c : ℂ) :
        (jetLocalQuadratic p w m c).value n a x = 0 := by
      simp [jetLocalQuadratic, JetKernel.onsite, h2]
    simp only [JetKernel.add, JetKernel.normalize, JetKernel.localize, h4, JetKernel.finSum, hq,
      Finset.sum_const_zero, add_zero, zero_add]
    ring

/-- The reference successor subtracts its kinetic jet before normalizing
the carried kernel. The normalized quartic enters at the new shell once. -/
theorem physicalT2_preparedSuccessor (A : AdaptedInfraredCutoffData) {j : ℕ}
    (u : KernelState (physicalKernelChart A false) j) :
    let C := physicalKernelChart A false
    let B := C.step u.1 u.2
    let u' := C.referenceAdvance (physicalT2ReferenceScalar A) u
    let z := KernelChart.z u'.1
    let s := infraredScale C.shell (j + 1)
    let l := B.localReadout s
    let L : JetLocalCoefficients := ⟨fun w => l.nu w / (1 + z),
      fun w a => (l.slope w a - z * C.unitJet w a) / (1 + z),
      l.quartic / (1 + z)^2⟩
    C.input u'.1 u'.2 =
      (JetKernel.localize C.p s L).add ((C.rem (j + 1) B).normalize (1 + z))
    := by
  intro C B u' z s l L
  let p := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
  let v := C.readAtRatio (j := j) B p
  have hu : u'.1 = Fin.snoc u.1 (v,p) := rfl
  have hs : u'.1 (Fin.last (j + 1)) = (v,p) := by
    rw [hu, Fin.snoc_last]
  have hZ : z = p := congrArg Prod.snd hs
  let R := C.rem (j + 1) B
  have hOld : u'.2 = (C.oldLocal u'.1).add R := rfl
  apply JetKernel.ext_value
  have he := physicalT2_localize_quadratic_normalize s v.1 v.2.1 v.2.2 (1 + p) R
  have hL : L = ⟨fun w => v.1 w / (1+p), fun w a => v.2.1 w a / (1+p), v.2.2⟩ := by
    rw [show L = ⟨fun w => l.nu w / (1+z),
      fun w a => (l.slope w a - z * C.unitJet w a) / (1+z), l.quartic / (1+z)^2⟩ from rfl, hZ]
    rfl
  rw [hL, hZ, ← he]
  rw [hOld]
  funext n a x
  simp only [KernelChart.input, KernelChart.oldLocal, KernelChart.z, hs, KernelChart.embed,
    show C.loc = Loc.taylor from rfl, Nat.succ_ne_zero, ite_false, JetKernel.add, JetKernel.smul,
    JetKernel.normalize]
  ring

/-- The generated quartic increment uses the reference ratio and the
incoming quartic from the same history. -/
theorem physicalT2_beta (A : AdaptedInfraredCutoffData) {j : ℕ}
    (u : KernelState (physicalKernelChart A false) j) :
    let C := physicalKernelChart A false
    let B := C.step u.1 u.2
    let u' := C.referenceAdvance (physicalT2ReferenceScalar A) u
    let z := KernelChart.z u'.1
    let l := (B.localReadout (infraredScale C.shell (j + 1))).quartic
    (u'.1 (Fin.last (j + 1))).1.2.2 - (u.1 (Fin.last j)).1.2.2 =
      l / (1 + z)^2 - (u.1 (Fin.last j)).1.2.2
    := by
  intro C B u' z l
  let p := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
  have hZ : z = p := KernelChart.referenceAdvance_ratio C _ u
  have hu : u'.1 = Fin.snoc u.1 (C.readAtRatio (j := j) B p, p) := rfl
  have hs : u'.1 (Fin.last (j + 1)) = (C.readAtRatio (j := j) B p, p) := by
    rw [hu, Fin.snoc_last]
  rw [hs, hZ]
  rfl

/-- A nonzero kinetic-parallel residual distinguishes one division from two
when the incoming ratio is nonzero. -/
theorem physicalT2_parallelSlope_ne_double
    (t U z : ℂ) (ht : t ≠ 0) (hU : U ≠ 0) (hz : z ≠ 0) (hζ : 1 + z ≠ 0) :
    t * U / (1 + z) ≠ t * U / (1 + z)^2 := by
  intro h
  have h' := (div_eq_div_iff hζ (pow_ne_zero 2 hζ)).mp h
  have h₀ : (t * U * (1 + z)) * z = 0 := by linear_combination h'
  exact hz ((mul_eq_zero.mp h₀).resolve_left (mul_ne_zero (mul_ne_zero ht hU) hζ))

end TiltedIsing.Impl.RG.Packet3
