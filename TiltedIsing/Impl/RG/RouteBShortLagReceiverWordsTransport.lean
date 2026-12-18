-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarExchangeAllocation
public import TiltedIsing.Impl.RG.SelectedReceiverBridge
import TiltedIsing.Impl.RG.RouteBSelectedScalarJetAllocation
import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarSingletonContact
import TiltedIsing.Impl.RG.RouteBReferenceLocalizedQuarticRead
import all TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The conserved receiver transport in the two-source H₃ cut -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

private theorem scalarProfileJetRow_eq_of_receiverActions
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (s : SelectedP180ScalarShape) (κ : Slots 0 2 → Plane) (hκ : ∑ a, κ a = 0)
    (R B : SelectedPlaneWords) (col : Colour) (σ : Equiv.Perm (Fin s.q))
    (hAction : ∀ f n, Even f → 0 < f → n ≤ 2 → ∀ (co : Fin n → Fin 3)
      (α : Fin f → Bool × Bool) (p : Slots f n → Plane), ∑ a, p a = 0 →
      receiverAction D R co α p = receiverAction D B co α p) :
    routeBScalarProfileJetRow D g j s κ 1 (routeBReceiverAlternated R) col σ =
      routeBScalarProfileJetRow D g j s κ 1 (routeBReceiverAlternated B) col σ := by
  classical
  let A := selectedPlaneOccurrenceFamily s
  let χ := selectedPlaneBlackColour s
  let ψ := selectedPlaneWhiteColour s
  unfold routeBScalarProfileJetRow
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · by_cases hm : ∀ i, χ (σ i) = ψ i
    · obtain ⟨hb, hw⟩ := packet9_occurrence_vertices s
      apply congrArg (fun z : ℂ => (1 * (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        selectedPlaneOccurrenceFactor s * A.wickSign)) * z)
      exact routeB_planeScalarMatching_projected_eq_of_conservingReceiverActions D g j hz
        A s.pick 0 χ ψ s.sourceSlots κ σ hc hb hw hm hκ R B
        (fun v i => col (s.sourceSlots.symm ⟨v,i⟩))
        (fun v i => (s.legs v i).1.1) (fun v i => (s.legs v i).1.2)
        (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
        (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
        (fun _ _ v hp => hAction _ _ (s.fields_even v) (s.fields_positive v)
          (selectedP180Shape_sourceCount_le_two s v) _ _ _ hp)
    · simp only [planeRoutedReadoutTerm, A, χ, ψ, dite_eq_left hc, dite_eq_right hm,
        Finset.sum_const_zero]
  · simp only [planeRoutedReadoutTerm, A, dite_eq_right hc, Finset.sum_const_zero]

/-- Transport H₃'s raw receiver words to the projected prepared words on
the same state and ordered two-source cut. The ordinary and singleton
Taylor contact identities are its only local comparison inputs. -/
theorem routeB_scalarDegreeOwnerExchangedSum_eq_of_receiverContacts
    (D : AdaptedInfraredCutoffData) (g κ₀ : ℝ) (c : Fin 3 → Bool → ℂ)
    (T : State) (hκ₀ : 0 < κ₀) (hMass : incomingMass D g κ₀ T) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1))
    (hContact : ∀ f n, Even f → 0 < f → n < 2 → ∀ (colour : Fin n → Fin 3)
      (α : Fin f → Bool × Bool) (p : Slots f n → Plane), ∑ a, p a = 0 →
      receiverLocalAction D (prepared D g j (T j)) colour α p =
        receiverAction D (receiverContact D g c j) colour α p)
    (hInt : ∀ s : SelectedP180ScalarShape, routeBReceiverHistoryIntegrable D g j
      (routeBReceiverAlternated (prepared D g j (T j))) s col) :
    routeB_scalarDegreeOwnerExchangedSum D g j (receiverWords D g c j (T j)) col q d owner =
      routeB_scalarDegreeOwnerExchangedSum D g j
        (routeBReceiverAlternated (prepared D g j (T j))) col q d owner := by
  classical
  let R := receiverWords D g c j (T j)
  let B := prepared D g j (T j)
  let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
  let κ : Slots 0 2 → Plane := Sum.elim Fin.elim0 ![p,-p]
  let key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin 2 → Fin (r+1)) := ⟨n, (fun v => d v+2), owner⟩
  have hκ : ∑ a, κ a = 0 := by
    simp [κ, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hArea : ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 ≠ 0 := by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (planeHalf_pos D).ne')
  apply mul_left_cancel₀ hArea
  refine (routeB_scalarDegreeOwnerExchangedSum_eq_alternatedAllocation D g j hz R col q d owner).trans
    (Eq.trans ?_ (routeB_scalarDegreeOwnerExchangedSum_eq_allocation_of_integrable D g j hz
      (routeBReceiverAlternated B) col q d owner hInt).symm)
  let S := {s : SelectedP180ScalarShape //
    (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
      Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin 2 → Fin (r+1))) = key}
  change (∑' s : S, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ 1
      (selectedPlaneVertexInput s.val (routeBReceiverAlternated R) col) σ) =
    ∑' s : S, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ 1
      (selectedPlaneVertexInput s.val (routeBReceiverAlternated B) col) σ
  rw [routeB_scalarAllocation_eq_sum_jetRows D g j key κ 1 (routeBReceiverAlternated R) col,
    routeB_scalarAllocation_eq_sum_jetRows D g j key κ 1 (routeBReceiverAlternated B) col]
  refine tsum_congr fun z => Finset.sum_congr rfl fun σ _ => ?_
  apply scalarProfileJetRow_eq_of_receiverActions D g j hz z.val.val κ hκ R B col σ
  intro f m he hf hm co α μ hμ
  rcases lt_or_eq_of_le hm with hm' | rfl
  · have h := receiverActionMassInputs_of_incomingMass D g κ₀ T hκ₀ hMass
    exact receiverAction_of_contacts he hf hm D g c j (T j) co α μ hμ
      (h.1 j _ _ he hf hm co) (h.2 j _ _ he hf hm co) (hContact _ _ he hf hm' co α μ hμ)
  · exact receiverAction_twoMarks_of_incomingMass D g κ₀ c T hκ₀ hMass j _ he hf co α μ hμ

/-- The L4 certificate supplies the degree sums and history integrability
for the same state on both sides of the H₃ cut. -/
theorem routeB_scalarDegreeOwnerExchangedSum_eq_of_localizedReceiverContacts
    (D : AdaptedInfraredCutoffData) (g κ ρ C : ℝ) (c : Fin 3 → Bool → ℂ)
    (T Uord : State) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hLocalized : ∀ j, RouteBReceiverLocalizedAt D g κ ρ C 2 T Uord j)
    (hQuadratic : ∀ j (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane),
      (∑ a, p a = 0) → receiverLocalAction D (prepared D g j (T j)) Fin.elim0 α p = 0)
    (hQuartic : ∀ j (α : Fin 4 → Bool × Bool),
      receiverAction D (prepared D g j (T j)) Fin.elim0 α 0 =
        receiverAction D (receiverContact D g c j) Fin.elim0 α 0)
    (hSingleton : ∀ j (colour : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool),
      receiverAction D (prepared D g j (T j)) colour α 0 =
        receiverAction D (receiverContact D g c j) colour α 0)
    (j : ℕ) (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)) :
    routeB_scalarDegreeOwnerExchangedSum D g j (receiverWords D g c j (T j)) col q d owner =
      routeB_scalarDegreeOwnerExchangedSum D g j
        (routeBReceiverAlternated (prepared D g j (T j))) col q d owner := by
  have hMass := routeB_incomingMass_of_preparedDegreeSums D g κ ρ T hκ.le hρ
    (fun j m hm => (hLocalized j).2.2.1 m hm)
  refine routeB_scalarDegreeOwnerExchangedSum_eq_of_receiverContacts D g κ c T hκ
    hMass j (hLocalized j).1 col q d owner ?_
    (fun s => (hLocalized j).2.2.2.1 Fin.elim0 col s le_rfl ⟨.inr 1⟩)
  intro f n he hf hn colour α p hp
  interval_cases n
  · have hc : colour = Fin.elim0 := Subsingleton.elim _ _
    subst colour
    by_cases h₂ : f = 2
    · subst f
      rw [hQuadratic j α p hp]
      simp [receiverAction, receiverAlt, receiverContact, receiverLeaf, planeLeafSymbolTerm,
        planeLeafReadout]
    by_cases h₄ : f = 4
    · subst f
      have hc (u : Slots 4 0 → Plane) :
          receiverAction D (receiverContact D g c j) Fin.elim0 α u =
            receiverAction D (receiverContact D g 0 j) Fin.elim0 α u := rfl
      rw [packet9RouteB_receiverLocalAction_quartic_eq_atZero, hQuartic, hc 0, hc p,
        packet9RouteB_receiverContactAction_quartic, packet9RouteB_receiverContactAction_quartic]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 5 ≤ f by
      obtain ⟨l, hl⟩ := he
      omega)
    rw [Nat.add_comm 5 k] at hk
    subst f
    simp [receiverLocalAction, receiverAction, receiverAlt, receiverLocal, planeTrimLocal,
      receiverContact, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, h₂, h₄]
  · by_cases h₂ : f = 2
    · subst f
      rw [routeB_receiverLocalAction_singleton_eq_atZero D _ colour α p, hSingleton,
        routeB_receiverContactAction_singleton_eq_atZero D g c j colour α p]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ f by
      obtain ⟨l, hl⟩ := he
      omega)
    rw [Nat.add_comm 3 k] at hk
    subst f
    simp [receiverLocalAction, receiverAction, receiverAlt, receiverLocal,
      receiverContact, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, h₂]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
