-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasTypes
public import TiltedIsing.Impl.Interface.ComponentConnectivity

/-! # Finite components of the present complete-type overlap graph
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. A component is extracted from the actual two-copy
sample. Its connected carrier union retains every internal type.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier}

/-- The full present component of a specified root. -/
def presentComponent (U : Finset G.Carrier) (a : G.Carrier) : Finset G.Carrier :=
  U.filter fun d => d ∈ (gasUnionGraph (G := G) U).connectedComponentMk a

/-- Reachability from a present type stays among present types. -/
theorem reachable_mem_present (U : Finset G.Carrier) {a b : G.Carrier}
    (ha : a ∈ U) (hab : (gasUnionGraph (G := G) U).Reachable a b) : b ∈ U := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih h.2.2.1

/-- Filtering by the component loses no vertex when its root is present. -/
theorem presentComponent_coe (U : Finset G.Carrier) {a : G.Carrier} (ha : a ∈ U) :
    (presentComponent (G := G) U a : Set G.Carrier) =
      ((gasUnionGraph (G := G) U).connectedComponentMk a).supp := by
  ext b
  simp only [presentComponent, Finset.mem_coe, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hb
    exact ⟨reachable_mem_present U ha
      (((gasUnionGraph (G := G) U).connectedComponentMk a).reachable_of_mem_supp
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem hb),hb⟩

/-- All connected physical carriers in a present overlap component have
a connected union. Incompatibility is required to imply carrier overlap. -/
theorem presentComponent_carrier_connected {V : Type*} (H : SimpleGraph V)
    (P : G.Carrier → Set V)
    (hP : ∀ d, (H.induce (P d)).Connected)
    (hov : ∀ d e, ¬ Compatible G d e → (P d ∩ P e).Nonempty)
    (U : Finset G.Carrier) {a : G.Carrier} (ha : a ∈ U) :
    (H.induce (⋃ d ∈ (presentComponent (G := G) U a : Set G.Carrier), P d)).Connected := by
  rw [presentComponent_coe U ha]
  exact TiltedIsing.Impl.Interface.componentFootprint_connected_of_assigned
    (gasUnionGraph (G := G) U) P H hP (fun h => hov _ _ h.2.2.2) _

/-- A switching exception supplies a present observable root, a forbidden
present type, and their entire common finite overlap component. -/
theorem exceptional_presentComponent {L M : Set G.Carrier}
    (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M)
    (hex : gasSwitchExceptional (G := G) A p) :
    ∃ a b : G.Carrier, a ∈ A ∧ a ∈ p.1.1.1 ∪ p.2.1.1 ∧
      b ∉ L ∩ M ∧ b ∈ presentComponent (G := G) (p.1.1.1 ∪ p.2.1.1) a := by
  obtain ⟨b,hb,hbad⟩ := Set.not_subset.mp hex
  obtain ⟨hbU,a,ha,hab⟩ := Finset.mem_filter.mp hb
  have haU : a ∈ p.1.1.1 ∪ p.2.1.1 := reachable_mem_present _ hbU hab.symm
  refine ⟨a,b,ha,haU,hbad,Finset.mem_filter.mpr ⟨hbU,?_⟩⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    (SimpleGraph.ConnectedComponent.sound hab.symm)

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
