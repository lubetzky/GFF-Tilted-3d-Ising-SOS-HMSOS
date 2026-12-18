-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Coordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBirthAddress

/-! # Fixed ordinary and distinguished addresses on the primitive pencil -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The ordinary output address at each shell, including the ordered child tuple. -/
abbrev Item4RootIx (k : ℕ) := ContractIx (ReadyIx k (FullIx k))

/-- The positive-shell prepared address has three prescribed local entries
followed by the previous output addresses. -/
abbrev Item4PositiveInputIx (k : ℕ) := Unit ⊕ Unit ⊕ Unit ⊕ Item4RootIx k

/-- Use the recursively determined address identification throughout the pencil.
It preserves both the signed kernel and the initial-remainder tag. -/
noncomputable def KernelChart.item4AddressedOut (D : KernelChart) (V : JetKernel D.p)
    (u : ℕ → JetFlowLocalVector × ℂ) (g : ℕ → JetKernelOneStepPairingData D.p)
    (k : ℕ) : KernelRoots D.p :=
  let O := D.pairedRootOut V u g k
  let e := (Equiv.cast (D.pairedRootOut_ix V u g k)).symm
  ⟨Item4RootIx k, O.term ∘ e, O.initialR ∘ e⟩

/-- A marked address retains the insertion slot through each subsequent contraction. -/
def Item4SuffixIx (k : ℕ) (I : Type) : ℕ → Type
  | 0 => I
  | n + 1 => SingleMarkStepIx (Item4RootIx (k + n)) (Item4SuffixIx k I n)

/-- The recursively distinguished child is traced back to its birth occurrence. -/
def item4BirthOccurrence {k : ℕ} {I : Type} :
    (n : ℕ) → Item4SuffixIx k I n → I
  | 0, i => i
  | n + 1, .inl i => item4BirthOccurrence n i
  | n + 1, .inr (.inl (_, i)) => item4BirthOccurrence n i
  | n + 1, .inr (.inr ⟨_, _, _, i, _⟩) => item4BirthOccurrence n i

/-- Propagate a birth on the perturbed pencil. At each successor the marked
child is the fixed trim of the previous term, and the siblings and contractions
are evaluated at the same base point. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
noncomputable def KernelChart.item4Propagate (D : KernelChart)
    (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (k : ℕ) {I : Type}
    (K : I → JetKernel D.p) : (n : ℕ) → Item4SuffixIx k I n → JetKernel D.p
  | 0 => K
  | n + 1 =>
    let L := k + n + 1
    let H : Hist L := fun i => u i.val
    let R := (D.item4AddressedOut V u g (k + n)).map (D.rem L)
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let dW (a : Item4SuffixIx k I n) :=
      (D.rem L (D.item4Propagate V u g k K n a)).normalize (1 + KernelChart.z H)
    U.endpointMarkedContract (g L) dW

/-- The three derivative summands at a birth shell retain their own indices.
The endpoint channel includes positive-shell local and normalization births. -/
inductive Item4BirthChannel where
  | endpoint | unary | branch

/-- Address before propagation. The sine branch index keeps each signed
component and distinguished line or cofactor entry. -/
noncomputable def Item4SeedIx (loc : Loc) : ℕ → Item4BirthChannel → Type
  | 0, .endpoint => EndpointMarkStepIx (Unit ⊕ Bool) Bool
  | 0, .unary => FreshSelfMarkIndex (Unit ⊕ Bool)
  | 0, .branch => PlainBranchMarkIndex (Unit ⊕ Bool)
  | k + 1, .endpoint => EndpointMarkStepIx (Item4PositiveInputIx k) Bool ⊕ Item4RootIx (k + 1)
  | k + 1, .unary => FreshSelfMarkIndex (Item4PositiveInputIx k)
  | k + 1, .branch =>
    match loc with
    | .taylor => PlainBranchMarkIndex (Item4PositiveInputIx k)
    | .sine => FreshBranchMarkIndex (Item4RootIx k)

/-- The seed value and its occurrence tags. The initial-remainder tag
identifies the distinguished initial direction or an ordinary child
carrying the initial remainder at the birth shell. -/
structure Item4Seed (p : Fin 2 → ℝ × ℝ) (I : Type) where
  term : I → JetKernel p
  initialR : I → Bool
  treeLine : I → Bool

/-- The direction is a full endpoint kernel and independent affine scalar coordinates. -/
noncomputable def KernelChart.item4Seed (D : KernelChart)
    (V dV : JetKernel D.p) (u du : ℕ → JetFlowLocalVector × ℂ)
    (g dg : ℕ → JetKernelOneStepPairingData D.p) :
    (k : ℕ) → (c : Item4BirthChannel) → Item4Seed D.p (Item4SeedIx D.loc k c)
  | 0, .endpoint =>
    let H : Hist 0 := fun i => u i.val
    let U := D.rootInput H (D.initialRoots V)
    ⟨U.endpointMarkedContract (g 0) (D.initialRoots dV).term,
      Sum.elim id (Sum.elim (fun a => a.2) (fun a => a.2.2.2.1)), fun _ => false⟩
  | 0, .unary =>
    let H : Hist 0 := fun i => u i.val
    let U := D.rootInput H (D.initialRoots V)
    ⟨wickFreshSelfRoot (g 0) (dg 0) (infraredScale D.shell 0) 1 U.term,
      fun a => U.initialR a.2.1, fun a => a.2.2.2.2.isLeft⟩
  | 0, .branch =>
    let H : Hist 0 := fun i => u i.val
    let U := D.rootInput H (D.initialRoots V)
    ⟨fun a => wickMarkedRoot (g 0) (dg 0) (infraredScale D.shell 0) 1
      a.1.2.1.family a.1.2.1.mask (fun i => U.term (a.1.2.2 i)) a.2,
      fun a => decide (∃ i, U.initialR (a.1.2.2 i) = true), fun a => a.2.2.2.isLeft⟩
  | k + 1, .endpoint =>
    let H : Hist (k + 1) := fun i => u i.val
    let ζ := 1 + KernelChart.z H
    let q := (u (k + 1)).1.2.2
    let v := du (k + 1)
    let R := (D.item4AddressedOut V u g k).map (D.rem (k + 1))
    let U := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    let perturb (i : Bool) :=
      if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
      else D.embed (k + 1) ⟨v.1.1, v.1.2.1, 0⟩
    let replace := U.endpointMarkedContract (rescalePairing (g (k + 1)) ζ⁻¹) perturb
    let O := D.item4AddressedOut V u g (k + 1)
    ⟨Sum.elim (fun a => (replace a).normalize ζ)
      (fun a => (O.term a).degreeMultiply (fun m => -(m : ℂ) * v.2 / ζ)),
      Sum.elim (fun _ => false) O.initialR, fun _ => false⟩
  | k + 1, .unary =>
    let H : Hist (k + 1) := fun i => u i.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut V u g k).map (D.rem (k + 1))
    let U := D.sineFreshSelfInput H R
    ⟨wickFreshSelfRoot (rescalePairing (g (k + 1)) ζ⁻¹) (dg (k + 1))
      (infraredScale D.shell (k + 1)) ζ U.term,
      fun a => U.initialR a.2.1, fun a => a.2.2.2.2.isLeft⟩
  | k + 1, .branch =>
    let H : Hist (k + 1) := fun i => u i.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut V u g k).map (D.rem (k + 1))
    let U := D.taylorMarkInput H R
    let G := rescalePairing (g (k + 1)) ζ⁻¹
    let s := infraredScale D.shell (k + 1)
    match D.loc with
    | .taylor =>
      ⟨fun a => wickMarkedRoot G (dg (k + 1)) s ζ
        a.1.2.1.family a.1.2.1.mask (fun i => U.term (a.1.2.2 i)) a.2,
        fun a => decide (∃ i, U.initialR (a.1.2.2 i) = true), fun a => a.2.2.2.isLeft⟩
    | .sine =>
      ⟨fun a => wickMarkedRoot G (dg (k + 1)) s ζ a.1.2.1.family a.1.2.1.mask
        (fun i => D.sineInputComponent H R (a.1.2.2 i) (a.2.1 i)) a.2.2,
        fun a => decide (∃ i, U.initialR (a.1.2.2 i) = true), fun a => a.2.2.2.2.isLeft⟩

end TiltedIsing.Impl.RG.Packet3
