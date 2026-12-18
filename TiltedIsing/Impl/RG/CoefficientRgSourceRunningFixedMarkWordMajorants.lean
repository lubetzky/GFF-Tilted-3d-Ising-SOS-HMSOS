-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSlice
import Mathlib.Tactic

/-! # Ordinary Taylor order at a fixed outgoing word -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal

/-- The zero-order Wick estimates keep an outgoing word fixed. The
first clause is absolute summability within a color datum. The second
sums self and branching datums at that same requested word. The
positive-order estimates instead pin a physical source. -/
@[expose] def SourceRGOrdinaryWickWordBudget
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel) (ρ s : ℝ) (ζ : ℂ) (R : NNReal) : Prop :=
  (∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) a x,
    Summable fun u => ‖sourceRGOutgoingWickTerm G d (fun _ => input 0) a x u‖) ∧
  ∀ n (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
    let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
      let labels (i : Fin d.external) :=
        if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
      let sitesAt (i : Fin d.external) :=
        if h : d.external = n then x (Fin.cast h i) else 0
      sourceRGOutgoingWickBasisMass G d input labels sitesAt ρ s ζ R 0
    (Summable fun u : JetKernelOneStepCanonicalSelfIndex => mass u.datum) ∧
      Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) => mass u.2

/-- Commute the split into order zero and positive orders with the
absolutely summable family of diagrams. -/
theorem sourceRG_summable_orderProd_of_zero_and_succ {I : Type*} (f : I → ℕ → ℝ)
    (h₀ : ∀ i n, 0 ≤ f i n) (hz : Summable fun i => f i 0)
    (hs : Summable fun u : I × ℕ => f u.1 (u.2 + 1)) :
    Summable fun u : I × ℕ => f u.1 u.2 := by
  have hTail := (summable_prod_of_nonneg (fun u : I × ℕ => h₀ u.1 (u.2 + 1))).mp hs
  have hf (i : I) : Summable (f i) := (summable_nat_add_iff 1).mp (hTail.1 i)
  refine (summable_prod_of_nonneg (fun u : I × ℕ => h₀ u.1 u.2)).mpr ⟨hf, ?_⟩
  have he (i : I) : (∑' n, f i n) = f i 0 + ∑' n, f i (n + 1) := by
    simpa only [Finset.sum_range_one] using ((hf i).sum_add_tsum_nat_add 1).symm
  simpa only [he] using (hz.add hTail.2)

/-- The unique order-zero readout is evaluation at zero, so its Wick
sum is the ordinary fixed-word sum. -/
theorem coefficientRgSourceTaylorReadout_zero_order {E : Finset CoefficientRgEdge}
    (f : CoefficientRgFiniteSource E → ℂ) (e : Fin 0 → E) :
    coefficientRgSourceTaylorReadout f e = f 0 := by
  simp only [coefficientRgSourceTaylorReadout, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedFDeriv_zero_apply]

end TiltedIsing.Impl.RG

end
