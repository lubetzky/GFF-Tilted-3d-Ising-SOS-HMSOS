-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopProbeMass
import Mathlib.Tactic

/-! # Reindexing a rooted datum by the complete bare words

The absolute-mass sum can be indexed by the complete ordered legs of
each vertex and the external embedding. The probes are recoverable
from the embedding, so the multiplicity at fixed words only costs a
power of the total field count.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- All ordered bare inputs together with the selected external
occurrences, at fixed vertex count and output degree. -/
abbrev PlaneTopRestoredDatum (s m : ℕ) :=
  Σ degree : Fin s → ℕ, (PlaneSlot degree → Leg) × (Fin (2 * (m + 1)) ↪ PlaneSlot degree)

/-- Restore the full original word without forgetting which fields were
selected for the readout. -/
noncomputable def planeTopRestoreDatum {s m : ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (i : ι × PlaneWickDatum s m) :
    PlaneTopRestoredDatum s m :=
  ⟨i.2.degree, planeDatumLeg i.2 (probe i.1), i.2.external⟩

/-- A probe and each internal leg can be recovered from the complete
input words and the external embedding. -/
theorem planeTopRestoreDatum_injective {s m : ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (hp : Function.Injective probe) :
    Function.Injective (planeTopRestoreDatum (s := s) probe) := by
  rintro ⟨i, d, e, v⟩ ⟨i', d', e', v'⟩ h
  have hd := (Sigma.mk.inj h).1
  change d = d' at hd
  subst d'
  have he := eq_of_heq (Sigma.mk.inj h).2
  have hE := congrArg Prod.snd he
  change e = e' at hE
  subst e'
  let D : PlaneWickDatum s m := ⟨d, e, v⟩
  let D' : PlaneWickDatum s m := ⟨d, e, v'⟩
  have hlegs : planeDatumLeg D (probe i) = planeDatumLeg D' (probe i') := congrArg Prod.fst he
  have hi : i = i' := hp (funext fun j =>
    (planeDatumLeg_external D (probe i) j).symm.trans
      ((congrFun hlegs (e j)).trans (planeDatumLeg_external D' (probe i') j)))
  have hv : v = v' := funext fun j => by
    exact (planeDatumLeg_internal D (probe i) j).symm.trans
      ((congrFun hlegs j.1).trans (planeDatumLeg_internal D' (probe i') j))
  subst i'
  subst v'
  rfl

/-- There are at most N to the external degree many injections at a
fixed tuple of complete input words with N slots. -/
theorem planeTop_external_count_le {s m : ℕ} (degree : Fin s → ℕ) :
    Fintype.card (Fin (2 * (m + 1)) ↪ PlaneSlot degree) ≤
      Fintype.card (PlaneSlot degree) ^ (2 * (m + 1)) := by
  classical
  have h := Fintype.card_le_of_injective
    (fun e : (Fin (2 * (m + 1)) ↪ PlaneSlot degree) => (e : Fin (2 * (m + 1)) → PlaneSlot degree))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

/-- The single displacement is recoverable from the kinetic probe. -/
theorem planeTopKineticProbe_injective : Function.Injective planeTopKineticProbe := by
  intro r t h
  have he := congrArg Prod.fst (congrFun h (1 : Fin 2))
  exact neg_injective he

/-- The rooted quartic probe determines the three positions and the
permutation of the four external colors. -/
theorem planeTopQuarticProbe_injective : Function.Injective planeTopQuarticProbe := by
  rintro ⟨⟨a, b, c⟩, σ⟩ ⟨⟨a', b', c'⟩, τ⟩ h
  have ha : a = a' := congrArg Prod.fst (congrFun h (1 : Fin 4))
  have hb : b = b' := congrArg Prod.fst (congrFun h (2 : Fin 4))
  have hc : c = c' := congrArg Prod.fst (congrFun h (3 : Fin 4))
  have hs : σ = τ := Equiv.ext fun j => congrArg Prod.snd (congrFun h j)
  exact Prod.ext (Prod.ext ha (Prod.ext hb hc)) hs

end TiltedIsing.Impl.Reference.GMT17Native
