-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredDiagonalOrders

/-! # The fixed positive ordinary order of the diagonal probe -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private noncomputable def diagonalBranchFibreEquiv (r : ℕ) :
    ((Fin 2 → Pt) × JetKernelOneStepColorDatum (r+2)) ≃
      {u : (Fin 2 → Pt) × OrderedFieldRoot // orderedFieldRootOrdinaryOrder u.2 = r+1} :=
  Equiv.ofBijective (fun u => ⟨(u.1, .inr (.inr ⟨r,u.2⟩)), rfl⟩) (by
    constructor
    · rintro ⟨x,d⟩ ⟨y,f⟩ h
      have h' := congrArg Subtype.val h
      have hxy := congrArg Prod.fst h'
      have hdf := congrArg Prod.snd h'
      injection hdf with hdf
      injection hdf with hdf
      cases hdf
      cases hxy
      rfl
    · rintro ⟨⟨x, u⟩, hu⟩
      rcases u with _ | u
      · exact ((Nat.succ_ne_zero r) hu.symm).elim
      rcases u with _ | ⟨k,d⟩
      · exact ((Nat.succ_ne_zero r) hu.symm).elim
      have hk : k = r := Nat.succ.inj hu
      subst k
      exact ⟨(x,d), rfl⟩)

/-- A positive ordinary order is the actual colour sum of the ordered
branch, with the two retained lattice positions tested together. -/
theorem Item5PrimitivePrefix.diagonalOrdinaryOrder_succ_eq_branch
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (i : Fin 2) (r : ℕ) :
    let a : Fin 2 → JetLeg := fun l =>
      ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero)
    X.diagonalOrdinaryOrder j e i (r+1) =
      ∑' u : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r+2),
        (((r+2).factorial : ℂ)⁻¹ * allocate [e] (X.sourcePrepared j) (fun K =>
          sourceRGRawColorContraction (X.paired j) (r+2) u.2 K 2 a
            (fun l => u.1 l + anchor e))) := by
  intro a
  exact ((diagonalBranchFibreEquiv r).tsum_eq
    (fun u => orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.1.2 2 a
      (fun l => u.1.1 l + anchor e))).symm

end TiltedIsing.Impl.RG.Packet3
