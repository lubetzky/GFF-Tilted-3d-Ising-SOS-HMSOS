-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceProjectedFourier
public import TiltedIsing.Impl.Reference.W4B1OrdinarySector
public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter

/-! # The joint seed phase in the canonical marked plane coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At zero transfer the joint phase in a signed seed summand reduces to
the canonical fermion phase with the same retained permutation. -/
theorem routeBReferenceSeed_zeroTransferPhase_eq_planeOrdinaryPhase
    (D : AdaptedInfraredCutoffData) {f : ℕ} (hf : 2 ≤ f)
    (α : Fin f → Fin 4) (q : Fin f → ℝ × ℝ) (π : Equiv.Perm (Fin f))
    (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) :
    let S := nativeUVC3LatticeSlots f 1 hf
    let Q (i : Fin (f+1-1+1)) := (S i).elim (fun l => jetLabelSign (α l) • q l) (fun _ => 0)
    let p := routeBReferenceFieldPerm (m := 1) hf π
    (∏ i, o4WardSamplingPhase
        ((packet7InitialRadius D / 2)⁻¹ • (packet7C3Parameters D).chartInv (Q (p i))) (x (S i))) =
      planeOrdinaryPhase D (α ∘ π) (q ∘ π) (fermionRestrict f 1 x) := by
  intro S Q p
  let W := fun k : Fin f ⊕ Fin 1 =>
    o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
      (packet7C3Parameters D).chartInv (k.elim (fun l => jetLabelSign (α l) • q l) (fun _ => 0)))
  let F := fun k : Fin f ⊕ Fin 1 => W ((π.sumCongr (Equiv.refl (Fin 1))) k) (x k)
  have he (i : Fin (f+1-1+1)) : S (p i) = (π.sumCongr (Equiv.refl (Fin 1))) (S i) := by
    simp only [S, p, routeBReferenceFieldPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  calc
    _ = ∏ k, F k :=
      Fintype.prod_equiv S _ F (fun i => by simp only [F, W, Q, he])
    _ = _ := by
      rw [Fintype.prod_sum_type, Fin.prod_univ_one]
      have hz : (packet7C3Parameters D).chartInv 0 = 0 := by simp [GMT20Parameters.chartInv]
      simp [F, W, planeOrdinaryPhase, fermionRestrict, o4WardSamplingPhase, momentumPairing, hz]

end TiltedIsing.Impl.RG.Packet3
