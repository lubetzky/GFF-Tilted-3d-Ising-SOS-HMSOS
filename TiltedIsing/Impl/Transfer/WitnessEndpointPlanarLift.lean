-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointTreeLift
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
import Mathlib.Tactic

/-! # Planar lift of the full localized insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

/-- The length of a labelled tree computed from its actual lifted edges. -/
@[expose] noncomputable def witnessLiftedSupportTreeLength {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ℤ × ℤ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun v w => Real.sqrt (1 + momentumNorm (((f v - f w).1 : ℝ), ((f v - f w).2 : ℝ))),
      fun v w => by
        simp only [momentumNorm, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
        apply congrArg (fun t : ℝ => Real.sqrt (1 + Real.sqrt t))
        ring⟩ e

private theorem witnessLiftedSupportTreeLength_eq {X : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) (pos : X → (ℤ × ℤ) ⧸ Γ)
    (S : Finset X) (G : SimpleGraph {x // x ∈ S}) (f : {x // x ∈ S} → ℤ × ℤ)
    (h : ∀ v w, G.Adj v w →
      momentumNorm (((f v-f w).1 : ℝ), ((f v-f w).2 : ℝ)) =
        infraredTorusDistance Γ (pos v.1 - pos w.1)) :
    witnessLiftedSupportTreeLength G f = torusFirstTreesQuotientTreeCost Γ pos S G := by
  unfold witnessLiftedSupportTreeLength torusFirstTreesQuotientTreeCost
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ v w =>
    change Real.sqrt (1 + momentumNorm (((f v-f w).1 : ℝ), ((f v-f w).2 : ℝ))) =
      torusFirstTreesQuotientEdgeCost Γ (pos v.1) (pos w.1)
    rw [h v w (SimpleGraph.mem_edgeFinset.mp he)]
    rfl

/-- Lifting every monomial along a minimizing support tree, with its
character correction, preserves the original anchored sum. This is the
planar representative estimate at all fermion degrees in the proof of Lemma 5.47 [`lem:one-insertion-rg`].
The root lift is common to all atoms. Each field keeps its original colour
label, and the scalar coefficient is retained independently of the lift. -/
theorem witnessEndpoint_planarLift_norm_eq
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2*d) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (τ : Fin (2*d) → AddChar (rgPeriodLattice T.basis) ℂ)
    (hτ : ∀ j γ, ‖τ j γ‖ = 1) (K : Algebra d) (a c : ℝ) :
    let carrier := fun S : Finset (Fin (2*d)) => {v // v ∈ insert x (S.image out)}
    let root : ∀ S, carrier S := fun _ => ⟨x, Finset.mem_insert_self _ _⟩
    let site : ∀ (S : Finset (Fin (2*d))), S → carrier S := fun _ j =>
      ⟨out j.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem out j.property)⟩
    let coeff := fun S => (monomialBasis d).coord S K
    ∃ (G : ∀ S, SimpleGraph (carrier S)) (f : ∀ S, carrier S → HexCoord)
      (amplitude : Finset (Fin (2*d)) → ℂ),
      (∀ S, (G S).IsTree ∧ f S (root S) = r ∧
        ∀ v, (f S v : HexCoord ⧸ rgPeriodLattice T.basis) = v.val.1) ∧
      (∀ (S : Finset (Fin (2*d))), (∑' γ : S → rgPeriodLattice T.basis, (∏ j : S, τ j.val (γ j)) *
        (if (fun j : S => base j.val + (γ j : HexCoord)) = (fun j : S => f S (site S j)) then
          amplitude S else 0)) = coeff S) ∧
      ‖coeff ∅‖ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2*d)))).erase ∅,
        ‖amplitude S‖ * c ^ S.card * Real.exp (a * witnessLiftedSupportTreeLength (G S) (f S)) =
        singleInsertionNorm out a c x K := by
  intro carrier root site coeff
  let Γ := rgPeriodLattice T.basis
  have hlift (S : Finset (Fin (2*d))) := witnessEndpoint_minimizingTreeLift Γ Prod.fst
    (insert x (S.image out)) (root S) r hr
  choose G f ht hmin hr' hproj he using hlift
  have hphase (S : Finset (Fin (2*d))) := witnessEndpoint_atom_periodization Γ
    (fun j : S => τ j.val) (fun j => hτ j.val) (fun j : S => base j.val)
    (fun j : S => f S (site S j))
    (fun j => (hproj S (site S j)).trans (hbase j.val).symm) (coeff S)
  choose amplitude hnorm hperiod using hphase
  refine ⟨G,f,amplitude,fun S => ⟨ht S, hr' S, hproj S⟩,hperiod,?_⟩
  unfold singleInsertionNorm
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [hnorm, witnessLiftedSupportTreeLength_eq Γ Prod.fst _ _ _ (he S), ← hmin]

end TiltedIsing.Impl.Transfer
