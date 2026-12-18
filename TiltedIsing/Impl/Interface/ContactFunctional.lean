-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Basic
public import TiltedIsing.Impl.Tetris.DotArrow
public import TiltedIsing.Impl.Lozenge.Projection

import Mathlib.Tactic

/-!
# Contact terms for interface perturbations

The contact functional and anchored norm are the displays at
Definition 3.27 [`def:interface-perturbation`]. A world is either the planar family or one auxiliary
period sector. Its plaquettes and labels are carried as finite plaquette sets and countable label
types. The planar plaquette carrier is the `Bond` type, with edge adjacency given by the
frozen `PlaquetteAdj` relation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge

/-- Edge adjacency of the cubic-lattice plaquette carrier. -/
def interfacePlaquetteGraph : SimpleGraph Bond where
  Adj := TiltedIsing.PlaquetteAdj
  symm := ⟨by
    intro a b h
    change TiltedIsing.PlaquetteAdj a b at h
    rcases h with ⟨hne, c, i, j, hij, ha, hb⟩
    exact ⟨hne.symm, c, i, j, hij, hb, ha⟩
  ⟩
  loopless := ⟨by
    intro a h
    change TiltedIsing.PlaquetteAdj a a at h
    exact h.1 rfl
  ⟩

/-- Contact labels on the planar family and on all auxiliary period sectors.
The index `none` denotes the planar family; `some γ` denotes the auxiliary sector `γ`.
The data fields do not depend on inverse temperature. -/
structure InterfaceContactFamily (C₀ : ℕ) where
  Sector : Type
  Plaquette : Option Sector → Type
  Label : Option Sector → Type
  countableLabel : ∀ w, Countable (Label w)
  graph : ∀ w, SimpleGraph (Plaquette w)
  planarPlaquetteEquiv : Plaquette none ≃ Bond
  planarGraph_matches : ∀ p q,
    (graph none).Adj p q ↔ interfacePlaquetteGraph.Adj (planarPlaquetteEquiv p)
      (planarPlaquetteEquiv q)
  carrier : ∀ w, Label w → Finset (Plaquette w)
  mass : ∀ w, Label w → ℕ
  coefficient : ∀ w, Label w → ℝ
  mass_pos : ∀ w x, 1 ≤ mass w x
  carrier_nonempty : ∀ w x, (carrier w x).Nonempty
  carrier_connected : ∀ w x,
    ((graph w).induce (carrier w x : Set (Plaquette w))).Connected
  carrier_size_le : ∀ w x, (carrier w x).card ≤ C₀ * mass w x

/-- The coefficient `a_t(X)=b_X exp(-t m_X)` of a contact label
(eq. (3.27) [`eq:interface-contact-functional`]). -/
noncomputable def contactActivity {C₀ : ℕ} (F : InterfaceContactFamily C₀) (t : ℝ)
    (w : Option F.Sector) (x : F.Label w) : ℝ :=
  F.coefficient w x * Real.exp (-t * (F.mass w x : ℝ))

/-- The indicator that an interface meets a label's plaquette carrier
(eq. (3.27) [`eq:interface-contact-functional`]). -/
noncomputable def contactIndicator {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (w : Option F.Sector) (x : F.Label w) (I : Finset (F.Plaquette w)) : ℝ := by
  classical
  exact if ∃ p, p ∈ I ∧ p ∈ F.carrier w x then 1 else 0

/-- The three equations in `eq:interface-contact-functional` as one functional record:
`a` is the activity, `h` is the contact indicator, and `U` sums their products over the
countable family (eq. (3.27) [`eq:interface-contact-functional`]). -/
structure InterfaceContactFunctional {C₀ : ℕ} (F : InterfaceContactFamily C₀) (t : ℝ)
    (w : Option F.Sector) where
  a : F.Label w → ℝ
  h : F.Label w → Finset (F.Plaquette w) → ℝ
  U : Finset (F.Plaquette w) → ℝ

/-- The source contact functional on every finite interface in a planar or auxiliary sector. -/
noncomputable def interfaceContactFunctional {C₀ : ℕ} (F : InterfaceContactFamily C₀) (t : ℝ)
    (w : Option F.Sector) : InterfaceContactFunctional F t w := by
  classical
  letI : Countable (F.Label w) := F.countableLabel w
  exact
    { a := contactActivity F t w
      h := contactIndicator F w
      U := fun I => ∑' x, contactActivity F t w x * contactIndicator F w x I }

/-- The anchored contribution at a plaquette in one sector, using the weight
`|b_X| exp(-3 t m_X / 4)` (eq. (3.28) [`eq:interface-contact-norm`]). -/
noncomputable def anchoredContactLoad {C₀ : ℕ} (F : InterfaceContactFamily C₀) (t : ℝ)
    (w : Option F.Sector) (p : F.Plaquette w) : ENNReal := by
  classical
  letI : Countable (F.Label w) := F.countableLabel w
  exact ∑' x, if p ∈ F.carrier w x then
    ENNReal.ofReal |F.coefficient w x| *
      ENNReal.ofReal (Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) else 0

/-- The anchored contact norm condition. `C`, `c`, and `t₀` are the absolute constants and
large-parameter threshold in the source display. Requiring the bound for every `w` includes all
auxiliary sectors and the planar family (Definition 3.27 [`def:interface-perturbation`]). -/
def interfaceContactNorm (C c t₀ : ℝ) {C₀ : ℕ} (F : InterfaceContactFamily C₀) : Prop :=
  ∀ t, t₀ ≤ t → ∀ (w : Option F.Sector) (p : F.Plaquette w),
    anchoredContactLoad F t w p ≤ ENNReal.ofReal (C * Real.exp (-c * t))

end TiltedIsing.Impl.Interface

end
