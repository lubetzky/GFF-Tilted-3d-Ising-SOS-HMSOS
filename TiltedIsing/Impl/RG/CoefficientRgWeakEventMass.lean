-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMarkedEnvelopeStatement

/-! # Comparison through a sector event mass -/

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

open scoped Classical

/-- Chain two event-mass bounds when the predicates agree, using proof irrelevance for the instances. -/
theorem le_of_eventMass_le_of_event_eq {α : Type} {i j : Fintype α} {p : PMF α} {E E' : α → Prop}
    {d : DecidablePred E} {d' : DecidablePred E'} {a b : ℝ}
    (h₁ : a ≤ @coefficientRgPMFEventMass α i p E d) (he : E = E')
    (h₂ : @coefficientRgPMFEventMass α j p E' d' ≤ b) : a ≤ b := by
  subst E'
  cases Subsingleton.elim i j
  cases Subsingleton.elim d d'
  exact h₁.trans h₂

end
end TiltedIsing.Impl.RG.Weak51
end
