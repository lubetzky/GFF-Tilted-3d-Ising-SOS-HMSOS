-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInteraction
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryExcess

/-! # The active auxiliary primitive completion before regrouping marks -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- A finite multiplicity configuration of both kinds of marks of an actual auxiliary history. -/
abbrev AuxiliaryHistoryMarkConfig (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) :=
  (AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X) →₀ ℕ

/-- The term before marks are attached to blocks, with its three-stage excess and
one factorial for each mark multiplicity (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
def auxiliaryHistoryMarkedConfigWeight (t : ℝ) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (c : AuxiliaryHistoryMarkConfig U s X) : ℝ :=
  let w := Sum.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryInteractionWeight U s X t)
  Real.exp (-t * X.history.excess) * c.prod (fun m l => w m ^ l / (l.factorial : ℝ))

/-- The weights of configurations of marks over a fixed auxiliary history are absolutely
summable and sum to the history's positive primitive term. -/
theorem auxiliaryHistoryMarkedConfigWeight_sum (t : ℝ) (ht : U.threshold ≤ t)
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) :
    Summable (fun c => ‖auxiliaryHistoryMarkedConfigWeight U s t X c‖) ∧
      (∑' c, auxiliaryHistoryMarkedConfigWeight U s t X c) =
        Real.exp (-t * X.history.excess + interfacePerturbedEnergy U s t X.history.interface) := by
  obtain ⟨hs, heq⟩ := auxiliaryHistory_contactExp_eq_markSum U s X t ht
  unfold auxiliaryHistoryMarkedConfigWeight
  constructor
  · simpa only [norm_mul] using hs.mul_left ‖Real.exp (-t * X.history.excess)‖
  · rw [tsum_mul_left, heq, Real.exp_add]

/-! ## Single-history expansion and iterated primitive identity (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`])

`interfaceAuxiliaryPrimitive_eq_iteratedMarkedSum` quantifies the admissible perturbation,
its matching sector and the weight temperature in the anchored contact-norm regime.
The positive third orientation count selects the active auxiliary branch.
The outer sum is over its actual cylinder histories. The inner signed sum uses a
finite multiplicity function on reference incidences and interaction marks of nonempty
subfamilies. `auxiliaryHistoryMarkedConfigWeight_sum` gives the absolute convergence
of each inner sum and identifies it with the original positive summand.
-/

/-- The active auxiliary primitive completion equals the iterated signed mark expansion. -/
theorem interfaceAuxiliaryPrimitive_eq_iteratedMarkedSum (t : ℝ) (ht : U.threshold ≤ t)
    (hN : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2) :
    interfacePerturbedPositivePrimitiveCompletion U s t =
      ∑' X : AuxiliaryInterfaceHistory (U.sectorEquiv s),
        ENNReal.ofReal (∑' c, auxiliaryHistoryMarkedConfigWeight U s t X c) := by
  unfold interfacePerturbedPositivePrimitiveCompletion
  rw [ite_eq_left hN]
  exact tsum_congr (fun X => congrArg ENNReal.ofReal (auxiliaryHistoryMarkedConfigWeight_sum U s t ht X).2.symm)

end
end TiltedIsing.Impl.Interface
