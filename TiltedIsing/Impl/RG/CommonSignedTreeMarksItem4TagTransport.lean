-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveAddressEnvelope

/-! # The initial tag on the canonical ordinary prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_prepared_successor_tag
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p) {I : Type} (hR : R.Ix = I)
    (i : ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I)) :
    let S := (D.rootInput H (R.insert (D.oldLocal H))).contract g
    let hS : S.Ix = ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I) :=
      congrArg (fun T => ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ T)) hR
    let Q : KernelRoots D.p :=
      ⟨I, R.term ∘ (Equiv.cast hR).symm, R.initialR ∘ (Equiv.cast hR).symm⟩
    S.initialR ((Equiv.cast hS).symm i) =
      ((D.rootInput H (Q.insert (D.oldLocal H))).contract g).initialR i := by
  obtain ⟨A, F, tag⟩ := R
  change A = I at hR
  subst I
  intro S hS Q
  have hcast : (Equiv.cast hS).symm i = i := rfl
  rw [hcast]
  rfl

/-- At a positive shell the canonical address keeps the initial tag
of the child on a carry or unary row, and the union of the tags on an
ordered branching row. The inserted local entries are untagged. -/
theorem KernelChart.item4AddressedOut_succ_initialR
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) (i : Item4RootIx (j + 1)) :
    let H : Hist (j + 1) := fun l => h l.val
    let R := (D.item4AddressedOut V h g j).map (D.rem (j + 1))
    (D.item4AddressedOut V h g (j + 1)).initialR i =
      ((D.rootInput H (R.insert (D.oldLocal H))).contract (g (j + 1))).initialR i := by
  intro H R
  let P := D.pairedRootOut V h g j
  let Q := P.map (D.rem (j + 1))
  have hQ : Q.Ix = Item4RootIx j := D.pairedRootOut_ix V h g j
  let S := (D.rootInput H (Q.insert (D.oldLocal H))).contract (g (j + 1))
  have hS : S.Ix = Item4RootIx (j + 1) :=
    congrArg (fun I => ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I)) hQ
  have hp : D.pairedRootOut V h g (j + 1) = S := D.pairedRootOut_succ V h g j
  let G (K : KernelRoots D.p) (e : K.Ix = Item4RootIx (j + 1)) :=
    K.initialR ((Equiv.cast e).symm i)
  have hG {S' T : KernelRoots D.p} (hST : S' = T) (hs : S'.Ix = Item4RootIx (j + 1))
      (ht : T.Ix = Item4RootIx (j + 1)) : G S' hs = G T ht := by
    cases hST
    rfl
  exact (hG hp _ hS).trans
    (item4_prepared_successor_tag D H Q (g (j + 1)) hQ i)

/-- Reindex the restricted ordinary mass on the actual successor. The
equivalence preserves the tag and the fixed-trim weight at each address. -/
theorem KernelChart.item4AddressedOut_succ_taggedTrimMass
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) (κ b : ℝ) :
    let H : Hist (j + 1) := fun l => h l.val
    let R := (D.item4AddressedOut V h g j).map (D.rem (j + 1))
    let P := D.item4AddressedOut V h g (j + 1)
    let O := (D.rootInput H (R.insert (D.oldLocal H))).contract (g (j + 1))
    let F (K : JetKernel D.p) :=
      wickJoinedNormAt (D.rem (j + 2) K) κ b (infraredScale D.shell (j + 2))
    (∑' i : {i : P.Ix // P.initialR i = true}, F (P.term i.val)) =
      (∑' i : {i : O.Ix // O.initialR i = true}, F (O.term i.val)) := by
  intro H R P O F
  let e : {i : P.Ix // P.initialR i = true} ≃ {i : O.Ix // O.initialR i = true} :=
    { toFun := fun i => ⟨i.val, (D.item4AddressedOut_succ_initialR V h g j i.val).symm.trans i.property⟩
      invFun := fun i => ⟨i.val, (D.item4AddressedOut_succ_initialR V h g j i.val).trans i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' i : {i : P.Ix // P.initialR i = true}, F (O.term (e i).val) := by
      apply tsum_congr
      intro i
      exact congrArg F (D.item4AddressedOut_succ_term V h g j R.initialR i.val)
    _ = _ := e.tsum_eq (fun i : {i : O.Ix // O.initialR i = true} => F (O.term i.val))

end TiltedIsing.Impl.RG.Packet3
