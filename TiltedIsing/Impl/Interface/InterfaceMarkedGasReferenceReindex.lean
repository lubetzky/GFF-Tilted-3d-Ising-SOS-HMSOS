-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAbstract

/-! # Reindexing marked group coefficients

The canonical rule in Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`] compares the sums
over marked groups in two references.  These lemmas isolate the final reindexing
step; constructing the weight-preserving equivalence remains a separate task.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical ENNReal
noncomputable section

variable {Face : Type} (G H : GasData Face) (P : Finset Face)

/-- A weight-preserving equivalence of groups at a pattern transports the signed
coefficient, including when the sums are not summable. -/
theorem coeff_eq_of_groupEquiv (e : G.GroupsAt P ≃ H.GroupsAt P)
    (hw : ∀ g, G.weight g.1 = H.weight (e g).1) : G.coeff P = H.coeff P := by
  unfold GasData.coeff
  calc
    _ = ∑' g : G.GroupsAt P, H.weight (e g).1 := tsum_congr hw
    _ = _ := e.tsum_eq (fun g : H.GroupsAt P => H.weight g.1)

/-- The same reindexing transports the absolute envelope. -/
theorem envelope_eq_of_groupEquiv (e : G.GroupsAt P ≃ H.GroupsAt P)
    (hw : ∀ g, G.weight g.1 = H.weight (e g).1) : G.envelope P = H.envelope P := by
  unfold GasData.envelope GasData.absWeight
  calc
    _ = ∑' g : G.GroupsAt P, ENNReal.ofReal |H.weight (e g).1| :=
      tsum_congr fun g => congrArg (fun x : ℝ => ENNReal.ofReal |x|) (hw g)
    _ = _ := e.tsum_eq (fun g : H.GroupsAt P => ENNReal.ofReal |H.weight g.1|)

/-- A weight-preserving equivalence also transports a selected part of the
absolute envelope when it preserves the selection predicate.  This applies to
both the thin and fat parts of the marked gas. -/
theorem selectedEnvelope_eq_of_groupEquiv (e : G.GroupsAt P ≃ H.GroupsAt P)
    (S : G.GroupsAt P → Prop) (T : H.GroupsAt P → Prop)
    (hw : ∀ g, G.weight g.1 = H.weight (e g).1)
    (hs : ∀ g, S g ↔ T (e g)) :
    (∑' g : G.GroupsAt P, if S g then G.absWeight g.1 else 0) =
      ∑' g : H.GroupsAt P, if T g then H.absWeight g.1 else 0 := by
  calc
    _ = ∑' g : G.GroupsAt P, if T (e g) then H.absWeight (e g).1 else 0 := by
      apply tsum_congr
      intro g
      rw [hs g]
      simp only [GasData.absWeight, hw g]
    _ = _ := e.tsum_eq (fun g : H.GroupsAt P => if T g then H.absWeight g.1 else 0)

end
end TiltedIsing.Impl.Interface.MarkedGas
