-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedWordDatumSum
import Mathlib.Logic.Equiv.Basic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
public import TiltedIsing.Impl.Transfer.WitnessGridChartSelfIndex

/-! # The noncarry root index in the conserved datum comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The noncarry part of the ordered-field root index. -/
abbrev RouteBContractedRoot :=
  JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k : ℕ, JetKernelOneStepColorDatum (k+2))

/-- Every contracted root carries its actual arity and colour datum.
At arity one the datum has a fast pair, since the carry was removed. -/
@[expose] noncomputable def routeBContractedRootDatumEquiv :
    RouteBContractedRoot ≃ Σ r : ℕ, {L : JetKernelOneStepColorDatum (r+1) // r = 0 → 0 < L.pairs} := by
  let A (r : ℕ) := {L : JetKernelOneStepColorDatum (r+1) // r = 0 → 0 < L.pairs}
  let unary : JetKernelOneStepCanonicalSelfIndex ≃ A 0 :=
    TiltedIsing.Impl.Transfer.witnessGridCanonicalSelfEquiv.trans
      (Equiv.subtypeEquivRight (fun _ => ⟨fun h _ => h, fun h => h rfl⟩))
  let branch (k : ℕ) : JetKernelOneStepColorDatum (k+2) ≃ A (k+1) :=
    ⟨fun L => ⟨L, fun h => (Nat.succ_ne_zero k h).elim⟩, Subtype.val,
      fun _ => rfl, fun _ => rfl⟩
  exact (Equiv.sumCongr unary (Equiv.sigmaCongrRight branch)).trans (Equiv.sigmaNatSucc A).symm

/-- A unary root maps to its canonical datum. -/
theorem routeBContractedRootDatumEquiv_self (a : JetKernelOneStepCanonicalSelfIndex) :
    routeBContractedRootDatumEquiv (.inl a) = ⟨0, a.datum, fun _ => a.pairs_pos⟩ := by
  change (⟨0, (TiltedIsing.Impl.Transfer.witnessGridCanonicalSelfEquiv a).val, _⟩ :
    Σ r : ℕ, {L : JetKernelOneStepColorDatum (r+1) // r = 0 → 0 < L.pairs}) = _
  exact congrArg (Sigma.mk 0)
    (Subtype.ext (TiltedIsing.Impl.Transfer.witnessGridCanonicalSelfEquiv_apply a))

/-- A branching root keeps the datum from its original root address. -/
theorem routeBContractedRootDatumEquiv_branch {k : ℕ} (a : JetKernelOneStepColorDatum (k+2)) :
    routeBContractedRootDatumEquiv (.inr ⟨k,a⟩) = ⟨k+1, a, fun h => (Nat.succ_ne_zero k h).elim⟩ :=
  rfl

/-- The arity and even child-degree index of the contracted degree fibres. -/
abbrev RouteBContractedDegreeKey :=
  Σ r : ℕ, {d : Fin (r+1) → ℕ // ∀ v, Even (d v+2)}

/-- Group contracted data of a fixed exterior degree by their actual arity
and incoming degree vector. -/
@[expose] def routeBContractedDatumDegreeEquiv (f : ℕ) :
    (Σ r : ℕ, {L : JetKernelOneStepColorDatum (r+1) //
      L.external = f ∧ (r = 0 → 0 < L.pairs)}) ≃
      Σ k : RouteBContractedDegreeKey, RouteBFixedDegreeDatum k.2.val f :=
  ⟨fun a => ⟨⟨a.1,a.2.val.degree,a.2.val.even⟩,a.2.val,rfl,a.2.property⟩,
    fun a => ⟨a.1.1,a.2.val,a.2.property.2⟩,
    fun a => by rcases a with ⟨r,L,hL⟩; rfl,
    fun a => by
      rcases a with ⟨⟨r,d,hEven⟩,L,hDegree,hL⟩
      dsimp only at L hDegree hL ⊢
      cases hDegree
      rfl⟩

/-- Restrict the actual noncarry roots to the externally tested degree,
then group them by the arity and incoming degrees of the same datum. -/
@[expose] noncomputable def routeBContractedRootDegreeEquiv (f : ℕ) :
    {a : RouteBContractedRoot // (routeBContractedRootDatumEquiv a).2.val.external = f} ≃
      Σ k : RouteBContractedDegreeKey, RouteBFixedDegreeDatum k.2.val f := by
  let E := routeBContractedRootDatumEquiv.subtypeEquiv
    (q := fun a => a.2.val.external = f) (fun _ => Iff.rfl)
  let reorder : {a : Σ r : ℕ, {L : JetKernelOneStepColorDatum (r+1) // r = 0 → 0 < L.pairs} //
        a.2.val.external = f} ≃
      Σ r : ℕ, {L : JetKernelOneStepColorDatum (r+1) // L.external = f ∧ (r = 0 → 0 < L.pairs)} :=
    ⟨fun a => ⟨a.val.1,a.val.2.val,a.property,a.val.2.property⟩,
      fun a => ⟨⟨a.1,a.2.val,a.2.property.2⟩,a.2.property.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact E.trans (reorder.trans (routeBContractedDatumDegreeEquiv f))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
