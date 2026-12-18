-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalBranchFibre
import TiltedIsing.Impl.RG.RouteBReferenceSingletonRoot
import all TiltedIsing.Impl.RG.DensityInitialContractions

/-! # Root the actual lattice diagonal in its marked vertex -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

/-- At positive ordinary order the lattice diagonal uses the same
ordinary-vertex factorial as the native rooted insertion. The marked
owner is moved to vertex zero inside the signed colour sum. -/
theorem Item5PrimitivePrefix.diagonalOrdinaryOrder_succ_eq_root_of_summable
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (i : Fin 2) (r : ℕ) :
    let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
    let U := X.sourcePrepared j
    let g := X.paired j
    let row (v : Fin (r+2)) (z : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r+2)) :=
      sourceRGRawColorContraction g (r+2) z.2 (fun t => if t = v then U [e] else U [])
        2 a (fun l => z.1 l + anchor e)
    (∀ v, Summable (row v)) →
    X.diagonalOrdinaryOrder j e i (r+1) =
      ∑' x : Fin 2 → Pt, ((r+1).factorial : ℂ)⁻¹ *
        ∑' d : JetKernelOneStepColorDatum (r+2),
          sourceRGRawColorContraction g (r+2) d (Fin.cons (U [e]) (fun _ : Fin (r+1) => U []))
            2 a (fun l => x l + anchor e) := by
  classical
  intro a U g row hRow
  rw [X.diagonalOrdinaryOrder_succ_eq_branch j e i r]
  change (∑' z : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r+2),
    ((r+2).factorial : ℂ)⁻¹ * allocate [e] U (fun K =>
      sourceRGRawColorContraction g (r+2) z.2 K 2 a (fun l => z.1 l + anchor e))) = _
  have hAlloc (z : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r+2)) :
      allocate [e] U (fun K => sourceRGRawColorContraction g (r+2) z.2 K 2 a
        (fun l => z.1 l + anchor e)) = ∑ v, row v z := by
    rw [allocate_singleton_eq_sum_update]
    apply Finset.sum_congr rfl
    intro v _
    unfold row
    apply congrArg (fun K => sourceRGRawColorContraction g (r+2) z.2 K 2 a (fun l => z.1 l + anchor e))
    funext t
    simp only [Function.update_apply]
  simp_rw [hAlloc]
  have hAll : Summable (fun z => ((r+2).factorial : ℂ)⁻¹ * ∑ v, row v z) :=
    (summable_sum fun v _ => hRow v).mul_left _
  rw [hAll.tsum_prod]
  refine tsum_congr fun x => ?_
  exact routeB_rawMarkedBranch_eq_root_of_summable g (U [e]) (U []) 2 a
    (fun l => x l + anchor e) (fun v => (hRow v).prod_factor x)

end TiltedIsing.Impl.RG.Packet3
