-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceActualWitnessTail
public import TiltedIsing.Impl.Interface.InterfaceConditionalLocality
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedBudget

/-! # Annealed locality for the actual interface witness family -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface

/--
Statement (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]).
The four locality clauses use the actual six-class witness family and its
concrete enlargement. The quenched estimate supplies its constants
uniformly on each compact positive slope range. The remaining image-law
input bounds actual rooted witnesses with threshold `max s B_I`.
-/
theorem interfaceConditionalLocality_of_actualWitnessTail
    (htail : InterfaceActualInteractingWitnessTailStatement) :
    InterfaceConditionalLocalityStatement
      (fun {_} U β n a b => interfaceSixClassFamily U β n a b) interfaceWitnessEnlargementFn := by
  apply interfaceConditionalLocality_of_quenched_and_witnessTail _ _
    interfaceQuenchedLocalityStatement_concrete
  intro C₀ U K hK
  obtain ⟨C, c, β₀, hC, hc, htail⟩ := htail U K hK
  refine ⟨C, c, β₀, hC, hc, fun β hβ => ?_⟩
  obtain ⟨N, hN⟩ := htail β hβ
  refine ⟨N, fun n a b hn hslopes hn3 x s hs => ?_⟩
  refine (hN n a b hn hslopes hn3 x s hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (max_le_max_left _ (historyBudget_le_interfaceHistoryBudget β)) (neg_nonpos.mpr hc.le)

end TiltedIsing.Impl.Transfer
