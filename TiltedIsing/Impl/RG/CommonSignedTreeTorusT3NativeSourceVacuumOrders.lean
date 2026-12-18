-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders

/-! # Source increments from the signed native vacuum orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem log_exp_of_norm_lt_pi {v : ℂ} (hv : ‖v‖ < Real.pi) :
    Complex.log (Complex.exp v) = v := by
  have him := Complex.abs_im_le_norm v
  have h := abs_lt.mp (him.trans_lt hv)
  exact Complex.log_exp h.1 h.2.le

private theorem scalarIncrement_eq_sub_of_exp_steps
    {a₀ a₁ b₀ b₁ s₀ s₁ : ℂ}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hb₀ : b₀ = a₀ * Complex.exp s₀) (hb₁ : b₁ = a₁ * Complex.exp s₁)
    (hs : ‖s₁ - s₀‖ < Real.pi) :
    physicalT3NativeSourceScalarIncrement a₀ a₁ b₀ b₁ = s₁ - s₀ := by
  rw [physicalT3NativeSourceScalarIncrement, hb₀, hb₁,
    mul_div_cancel_left₀ _ ha₀, mul_div_cancel_left₀ _ ha₁, ← Complex.exp_sub]
  exact log_exp_of_norm_lt_pi hs

/-- The signed vacuum orders give the UV, regular, and terminal
positive-source scalar increments on the very same stopped polynomials.
Absolute order summability gives nonzero augmentations. The branch
condition is on each relative increment, independently of the extensive
zero-source scalar. This is the vacuum readout used in Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalT3_nativeSourceScalarIncrements_of_summableVacuumOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (X : CoefficientRgFiniteSource E) (v : CoefficientRgFiniteSource E → ℂ)
    (hEven : ∀ Y, GrassmannEven (UV Y)) :
    let a j Y := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV Y) j)
    let b Y := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected (UV Y))
    let order j Y := physicalT3NativeRegularVacuumOrder G A u (UV Y) j
    let last Y := physicalT3NativeTerminalVacuumOrder G A u J selected (UV Y)
    let s j Y := ∑' k, order j Y k
    let t Y := ∑' k, last Y k
    (a 0 0 = Complex.exp (v 0)) → (a 0 X = Complex.exp (v X)) →
    (∀ j < J, Summable (fun k => ‖order j 0 k‖) ∧ Summable (fun k => ‖order j X k‖)) →
    Summable (fun k => ‖last 0 k‖) → Summable (fun k => ‖last X k‖) →
    ‖v X - v 0‖ < Real.pi →
    (∀ j < J, ‖s j X - s j 0‖ < Real.pi) → ‖t X - t 0‖ < Real.pi →
    (∀ j ≤ J, a j 0 ≠ 0 ∧ a j X ≠ 0) ∧ b 0 ≠ 0 ∧ b X ≠ 0 ∧
    Complex.log (a 0 X / a 0 0) = v X - v 0 ∧
    (∀ j < J,
      physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X) =
        s j X - s j 0) ∧
    physicalT3NativeSourceScalarIncrement (a J 0) (a J X) (b 0) (b X) = t X - t 0 := by
  intro a b order last s t hv₀ hvX hReg hLast₀ hLastX hUv hSmall hTerm
  have h₀ := physicalT3_nativeRegularVacuum_of_summableOrders G A u (UV 0) (hEven 0) J (v 0)
    hv₀ (fun j hj => (hReg j hj).1)
  have hX := physicalT3_nativeRegularVacuum_of_summableOrders G A u (UV X) (hEven X) J (v X)
    hvX (fun j hj => (hReg j hj).2)
  have hb₀ : b 0 = a J 0 * Complex.exp (t 0) :=
    physicalT3_nativeTerminalVacuum_of_summableOrders G A u J selected (UV 0)
      (hEven 0) (h₀ J le_rfl).2 hLast₀
  have hbX : b X = a J X * Complex.exp (t X) :=
    physicalT3_nativeTerminalVacuum_of_summableOrders G A u J selected (UV X)
      (hEven X) (hX J le_rfl).2 hLastX
  have hStep (j : ℕ) {Y : CoefficientRgFiniteSource E}
      (h1 : a j Y = Complex.exp (v Y + ∑ k ∈ Finset.range j, s k Y))
      (h2 : a (j+1) Y = Complex.exp (v Y + ∑ k ∈ Finset.range (j+1), s k Y)) :
      a (j+1) Y = a j Y * Complex.exp (s j Y) := by
    rw [h1, h2, Finset.sum_range_succ, ← add_assoc, Complex.exp_add]
  refine ⟨fun j hj => ⟨(h₀ j hj).2, (hX j hj).2⟩,
    hb₀.symm ▸ mul_ne_zero (h₀ J le_rfl).2 (Complex.exp_ne_zero _),
    hbX.symm ▸ mul_ne_zero (hX J le_rfl).2 (Complex.exp_ne_zero _), ?_, ?_,
    scalarIncrement_eq_sub_of_exp_steps (h₀ J le_rfl).2 (hX J le_rfl).2 hb₀ hbX hTerm⟩
  · rw [hvX, hv₀, ← Complex.exp_sub, log_exp_of_norm_lt_pi hUv]
  · intro j hj
    have hj' := Nat.succ_le_of_lt hj
    exact scalarIncrement_eq_sub_of_exp_steps (h₀ j hj.le).2 (hX j hj.le).2
      (hStep j (h₀ j hj.le).1 (h₀ (j+1) hj').1)
      (hStep j (hX j hj.le).1 (hX (j+1) hj').1) (hSmall j hj)

end TiltedIsing.Impl.RG.Packet3
