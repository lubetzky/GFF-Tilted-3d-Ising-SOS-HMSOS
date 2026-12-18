-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedShellSum

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Partitioning the successor marks by the shell where they are born -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private def item4FinOneFiber (M : Fin 1 → Type) : ((i : Fin 1) × M i) ≃ M 0 where
  toFun x := cast (congrArg M (Fin.eq_zero x.1)) x.2
  invFun x := ⟨0, x⟩
  left_inv x := by
    rcases x with ⟨i, a⟩
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  right_inv _ := rfl

/-- The mark at the next observation shell either inherits one distinguished
child through the current contraction or is born at that shell. In the
first case the birth label and the distinguished ordered slot are retained.
Each of the three new birth channels keeps its literal seed index. -/
noncomputable def item4MarkedSuccessorEquiv (D : KernelChart) (J : ℕ) :
    Item4MarkedIx D (J + 1) ≃
      SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J) ⊕
        ((c : Item4BirthChannel) × Item4SeedIx D.loc (J + 1) c) := by
  let I (k : Fin (J + 2)) (c : Item4BirthChannel) :=
    Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J + 1 - k.val)
  let E (k : Fin (J + 2)) := (c : Item4BirthChannel) × I k c
  let U (k : Fin (J + 1)) (c : Item4BirthChannel) :=
    Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val)
  let f : Fin (J + 1) ⊕ Fin 1 ≃ Fin (J + 2) := finSumFinEquiv
  let e₀ : Item4MarkedIx D (J + 1) ≃ ((k : Fin (J + 1)) × E (f (.inl k))) ⊕
      ((k : Fin 1) × E (f (.inr k))) :=
    (Equiv.sigmaCongrLeft (β := E) f).symm.trans (Equiv.sumSigmaDistrib (E ∘ f))
  let e₁ : ((k : Fin (J + 1)) × E (f (.inl k))) ≃
      ((k : Fin (J + 1)) × (c : Item4BirthChannel) × SingleMarkStepIx (Item4RootIx J) (U k c)) :=
    Equiv.sigmaCongrRight fun k => Equiv.sigmaCongrRight fun c => Equiv.cast (by
      change Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J + 1 - k.val) = _
      have hk : k.val ≤ J := Nat.lt_succ_iff.mp k.isLt
      have hd : J + 1 - k.val = (J - k.val) + 1 := by omega
      rw [hd]
      have hi : k.val + (J - k.val) = J := Nat.add_sub_of_le hk
      change SingleMarkStepIx (Item4RootIx (k.val + (J - k.val))) (U k c) = _
      rw [hi])
  let e₂ : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J) ≃
      ((k : Fin (J + 1)) × (c : Item4BirthChannel) × SingleMarkStepIx (Item4RootIx J) (U k c)) :=
    (SingleMarkStepIx.splitBirth _ _).trans
      (Equiv.sigmaCongrRight fun k => SingleMarkStepIx.splitBirth _ (U k))
  let e₃ : ((k : Fin 1) × E (f (.inr k))) ≃ ((c : Item4BirthChannel) × Item4SeedIx D.loc (J + 1) c) :=
    (item4FinOneFiber fun k => E (f (.inr k))).trans (Equiv.sigmaCongrRight fun c => Equiv.cast (by
      change Item4SuffixIx (J + 1) (Item4SeedIx D.loc (J + 1) c) (J + 1 - (J + 1)) = _
      rw [Nat.sub_self]
      rfl))
  exact e₀.trans (Equiv.sumCongr (e₁.trans e₂.symm) e₃)

/-- Sum one actual inherited birth family through a successor. The
distinguished direction entering the shell is the signed sum of the
fixed trims at the previous shell, converted to the same field units
as the siblings. Each branch still carries its ordered slot and factorial. -/
theorem KernelChart.item4Propagate_succ_tsum_of_finiteMass
    (D : KernelChart) (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (k n : ℕ)
    {I : Type} (K : I → JetKernel D.p)
    {κ b s t ρ c₁ cΓ : ℝ} (hb : 0 < b) (ht : 0 < t) (hρ : 0 < ρ) :
    let j := k + n + 1
    let H : Hist j := fun i => u i.val
    let R := (D.item4AddressedOut V u g (k + n)).map (D.rem j)
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let B (i : Item4SuffixIx k I n) := D.rem j (D.item4Propagate V u g k K n i)
    let ζ := 1 + KernelChart.z H
    (S : JetKernelTreeShellControl (g j) κ s c₁ cΓ) →
    (∑' i, (U.term i).normAt κ b s) < ⊤ →
    (∑' i, ((B i).normalize ζ).normAt κ b s) < ⊤ →
    (∑' i, (D.item4Propagate V u g k K (n + 1) i).normAt κ ρ t) < ⊤ →
    JetKernel.tsum (D.item4Propagate V u g k K (n + 1)) =
      canonicalChildVariation (g j) (JetKernel.tsum U.term) ((JetKernel.tsum B).normalize ζ) := by
  intro j H R U B ζ S hU hB hOut
  have h := U.endpointMarkedContract_tsum_of_finiteMass S hb ht hρ
    (fun i => (B i).normalize ζ) hU hB hOut
  rw [← JetKernel.normalize_tsum] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
