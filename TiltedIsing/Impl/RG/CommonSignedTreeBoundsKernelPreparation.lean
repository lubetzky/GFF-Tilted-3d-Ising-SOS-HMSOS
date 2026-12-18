-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly

import Mathlib.Tactic

/-! # Recursive input roots before field normalization -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The exact incoming family in the previous field units. At positive
depth the inserted quartic is first returned to those units. -/
@[expose] noncomputable def KernelChart.oldUnitRootInput (D : KernelChart) {j : ℕ}
    (h : Hist j) (r : KernelRoots D.p) : KernelRoots D.p :=
  let ζ := 1 + KernelChart.z h
  let t := r.insert ((D.kin j (KernelChart.z h)).smul (-1))
  if j = 0 then t else
    t.insert ((jetLocalQuartic D.p (h (Fin.last j)).1.2.2).normalize ζ⁻¹)

private theorem normalize_inverse_then {p} (K : JetKernel p) (ζ : ℂ) (hζ : ζ ≠ 0) :
    (K.normalize ζ⁻¹).normalize ζ = K := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.normalize, inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ,
    one_pow, one_mul]

private theorem map_insert {p} (r : KernelRoots p) (K : JetKernel p)
    (f : JetKernel p → JetKernel p) :
    (r.insert K).map f = (r.map f).insert (f K) := by
  have ht : (f ∘ Sum.elim (fun _ : Unit => K) r.term) =
      Sum.elim (fun _ : Unit => f K) (f ∘ r.term) := by
    funext i
    cases i <;> rfl
  let tags := Sum.elim (fun _ : Unit => false) r.initialR
  change KernelRoots.mk (Unit ⊕ r.Ix) (f ∘ Sum.elim (fun _ : Unit => K) r.term) tags =
    KernelRoots.mk (Unit ⊕ r.Ix) (Sum.elim (fun _ : Unit => f K) (f ∘ r.term)) tags
  rw [ht]

/-- Preparation normalizes the old-unit family term by term and inserts
the prescribed quartic in its required new units exactly once. -/
theorem KernelChart.rootInput_eq_oldUnitMap (D : KernelChart) {j : ℕ}
    (h : Hist j) (r : KernelRoots D.p) (hne : 1 + KernelChart.z h ≠ 0) :
    D.rootInput h r = (D.oldUnitRootInput h r).map
      (JetKernel.normalize (1 + KernelChart.z h)) := by
  unfold KernelChart.rootInput KernelChart.oldUnitRootInput
  by_cases hj : j = 0
  · simp only [ite_eq_left hj]
  · simp only [ite_eq_right hj, map_insert, normalize_inverse_then _ _ hne]

/-- The covariance in the chart's previous field units. Its multiplication
by the incoming ratio recovers the prepared covariance. -/
@[expose] noncomputable def KernelChart.oldUnitPair (D : KernelChart) {j : ℕ} (h : Hist j) :
    JetKernelOneStepPairingData D.p :=
  rescalePairing (D.pair h) (1 + KernelChart.z h)⁻¹

private theorem pairing_ext {p} {g g' : JetKernelOneStepPairingData p}
    (h : g.value = g'.value) : g = g' := by
  cases g
  cases g'
  cases h
  rfl

theorem KernelChart.rescale_oldUnitPair (D : KernelChart) {j : ℕ} (h : Hist j)
    (hne : 1 + KernelChart.z h ≠ 0) :
    rescalePairing (D.oldUnitPair h) (1 + KernelChart.z h) = D.pair h := by
  apply pairing_ext
  funext l m
  simp only [KernelChart.oldUnitPair, rescalePairing, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Every propagated spatial remainder is irrelevant, including the
sine chart's subtraction followed by the fixed sampling trim. -/
theorem KernelChart.rem_isIrrelevant (D : KernelChart) (j : ℕ) (K : JetKernel D.p) :
    (D.rem j K).IsIrrelevant := by
  letI sampler : JetSamplingKernel := D.sampler
  unfold KernelChart.rem
  cases D.loc <;> apply JetKernel.trim_isIrrelevant

/-- Absolute mass over the actual addresses that meet the initial remainder. -/
@[expose] noncomputable def KernelRoots.initialMass {p} (r : KernelRoots p)
    (κ b s : ℝ) : ENNReal :=
  ∑' i : {i : r.Ix // r.initialR i = true}, (r.term i.val).normAt κ b s

/-- Inserting a prescribed local term does not create a new address that
meets the initial remainder. -/
theorem KernelRoots.insert_initialMass {p} (r : KernelRoots p) (K : JetKernel p)
    (κ b s : ℝ) :
    (r.insert K).initialMass κ b s = r.initialMass κ b s := by
  let E : {i : r.Ix // r.initialR i = true} ≃
      {i : (r.insert K).Ix // (r.insert K).initialR i = true} :=
    { toFun := fun i => ⟨Sum.inr i.val, i.property⟩
      invFun := fun i => match i with
        | ⟨.inl _, h⟩ => nomatch h
        | ⟨.inr a, h⟩ => ⟨a, h⟩
      left_inv := fun _ => rfl
      right_inv := fun i => by
        rcases i with ⟨i | i, hi⟩
        · exact (Bool.noConfusion hi)
        · rfl }
  exact (E.tsum_eq (fun i => ((r.insert K).term i.val).normAt κ b s)).symm

/-- Old-unit preparation keeps exactly the same initial-remainder mass. -/
theorem KernelChart.oldUnitRootInput_initialMass (D : KernelChart) {j : ℕ}
    (h : Hist j) (r : KernelRoots D.p) (κ b s : ℝ) :
    (D.oldUnitRootInput h r).initialMass κ b s = r.initialMass κ b s := by
  unfold KernelChart.oldUnitRootInput
  by_cases hj : j = 0 <;> simp only [hj, ite_true, ite_false, KernelRoots.insert_initialMass]

end TiltedIsing.Impl.RG.Packet3
