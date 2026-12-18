-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumFibre
public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
public import TiltedIsing.Impl.RG.RenormalizedTreeFields
import TiltedIsing.Impl.Reference.W4B1LabelAtoms
import Mathlib.Tactic

/-! # Canonical sampled jet words and ordered vacuum shapes -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Translate a sampled jet leg to the oriented chirality and colour used
in the canonical vacuum cut. -/
noncomputable def routeBVacuumJetLegEquiv (D : AdaptedInfraredCutoffData) :
    JetLeg ≃ SelectedPlaneLeg :=
  Equiv.prodCongr
    ((Equiv.ofBijective (planeColourOfLabel D)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨planeColourOfLabel_injective D, by simp⟩)).trans
          (Equiv.prodCongr (Equiv.refl Bool) (Equiv.swap true false)))
    (Equiv.refl JetMultiIndex)

private theorem routeBVacuumJetLegEquiv_colour (D : AdaptedInfraredCutoffData) (a : JetLeg) :
    (routeBVacuumJetLegEquiv D a).1.2 = decide (a.1.val % 2 = 0) := by
  change Equiv.swap true false (planeColourOfLabel D a.1).2 = _
  by_cases h : a.1.val % 2 = 0 <;>
    simp [planeColourOfLabel, packet7C3NativeModeColour, h]

/-- At a fixed vacuum colour datum and ordered source allocation the
sampled masked jet words enumerate precisely the corresponding plane
shapes. The plane cut bit is true on sampled black slots. -/
noncomputable def routeBVacuumJetShapeEquiv
    (D : AdaptedInfraredCutoffData) {r : ℕ} (d : SourceRGVacuumColorDatum (r+1))
    (owner : Fin 2 → Fin (r+1)) :
    {a : ∀ i, Fin (d.family.words i).length → JetLeg // ∀ i, d.mask i (a i)} ≃
    {s : SelectedP180ScalarShape //
      (⟨s.r, routeBVacuumDatum s, fun l => (s.sourceSlots l).1⟩ :
        Σ k : ℕ, SourceRGVacuumColorDatum (k+1) × (Fin 2 → Fin (k+1))) = ⟨r, d, owner⟩} := by
  let E := Equiv.piCongrRight fun i =>
    Equiv.arrowCongr (finCongr (d.length i)) (routeBVacuumJetLegEquiv D)
  have hE (a : ∀ i, Fin (d.family.words i).length → JetLeg) (i k) :
      (E a i k).1.2 = decide ((a i (Fin.cast (d.length i).symm k)).1.val % 2 = 0) :=
    routeBVacuumJetLegEquiv_colour D _
  refine (E.subtypeEquiv ?_).trans (routeBVacuumShapeFibreEquiv d owner)
  intro a
  constructor
  · intro ha i k
    rw [hE]
    have h := ha i (Fin.cast (d.length i).symm k)
    simpa only [Fin.cast_cast, Fin.cast_eq_self, decide_eq_true_eq] using
      (Bool.eq_iff_iff).mpr (by simpa only [decide_eq_true_eq, Fin.cast_cast, Fin.cast_eq_self] using h)
  · intro ha i k
    have h := ha i (Fin.cast (d.length i) k)
    rw [hE, Fin.cast_cast, Fin.cast_eq_self] at h
    simpa only [decide_eq_true_eq] using
      (Iff.of_eq (congrArg (fun b : Bool => b = true) h))

/-- The label in the phased sampling dictionary is recovered by flipping
the cut bit. The oriented chirality and derivative index are preserved. -/
theorem routeBVacuumJetLabel_seedColour (D : AdaptedInfraredCutoffData) {f : ℕ}
    (a : Fin f → JetLeg) (k : Fin f) :
    let β := (routeBVacuumJetLegEquiv D (a k)).1
    (packet7C3SeedLabelEquiv D f (fun i => referenceTorus_jetToLabel (a i).1)) k =
      (β.1, !β.2) := by
  intro β
  have h := seedLabelEquiv_jetToLabel_eq_planeColour D (fun i => (a i).1)
  rw [show (fun i => referenceTorus_jetToLabel (a i).1) =
    referenceTorus_jetToLabel ∘ (fun i => (a i).1) from rfl, h]
  change planeColourOfLabel D (a k).1 =
    ((planeColourOfLabel D (a k).1).1,
      !(Equiv.swap true false (planeColourOfLabel D (a k).1).2))
  cases (planeColourOfLabel D (a k).1) with
  | mk x y => cases y <;> simp

/-- The same enumeration on the complete internal occurrence carrier of
the signed lattice forest. The masks are exactly those on the input
words of the bulk vacuum contraction. -/
noncomputable def routeBVacuumOccurrenceShapeEquiv
    (D : AdaptedInfraredCutoffData) {r : ℕ} (d : SourceRGVacuumColorDatum (r+1))
    (owner : Fin 2 → Fin (r+1)) :
    {a : Fin (vacuumPairs d + vacuumPairs d) → JetLeg //
      ∀ i, d.mask i (fun k => a (Fin.cast (by rw [d.vacuum, Nat.add_zero]) ((d.family.words i).get k)))} ≃
    {s : SelectedP180ScalarShape //
      (⟨s.r, routeBVacuumDatum s, fun l => (s.sourceSlots l).1⟩ :
        Σ k : ℕ, SourceRGVacuumColorDatum (k+1) × (Fin 2 → Fin (k+1))) = ⟨r, d, owner⟩} := by
  let e := d.family.wordSlotsEquiv.trans (finCongr (by
    change vacuumPairs d + vacuumPairs d + _ = _
    rw [d.vacuum, Nat.add_zero]))
  let E := (Equiv.arrowCongr e.symm (Equiv.refl JetLeg)).trans (Equiv.piCurry fun _ _ => JetLeg)
  exact (E.subtypeEquiv (fun _ => Iff.rfl)).trans (routeBVacuumJetShapeEquiv D d owner)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
