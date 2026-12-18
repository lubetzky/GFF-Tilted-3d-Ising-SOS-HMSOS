-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRecenter
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalRow

/-! # Recentring each ordinary trim occurrence on the common cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5RemainderSlot

/-- Ordinary correction columns have an invariant coefficient modulus and
already read the same relative input. The identity column follows the
predecessor's recentering. Both retain the same finite column gate. -/
theorem translateTrimAddresses_ordinary_mass (D : KernelChart) (j : ℕ)
    {A : Item5RemainderSlot → Item5AddressFamily} {t : Pt}
    (T : Item5SlotTransport A t) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    (∀ i : (A p).Ix, trimOccurrenceMass (A (p.translateSources t)) F w W (T p i) =
      trimOccurrenceMass (A p) F w W i) →
    ∀ i : (p.trimFamily D j A).Ix,
      trimOccurrenceMass ((p.translateSources t).trimFamily D j A) F w W
        (p.translateTrimAddresses D j T i) = trimOccurrenceMass (p.trimFamily D j A) F w W i := by
  classical
  intro p hA i
  let Q (y : Fin n → Pt) (k : Item5OrdinaryTrimAddress) :=
    Item5OrdinaryTrimAddress.canonicalProbe D j n l y k
  let B y k := (A (Q y k).slot).scale (Q y k).weight
  let x' := fun k => x k + t
  let G (F : Item5Cutoff) := Item5OrdinaryTrimAddress.window F.1 j
  let e : (Σ k : Item5OrdinaryTrimAddress, (B x k).Ix) ≃
      (Σ k : Item5OrdinaryTrimAddress, (B x' k).Ix) := p.translateTrimAddresses D j T
  change trimOccurrenceMass (.bind G (B x')) F w W (e i) =
    trimOccurrenceMass (.bind G (B x)) F w W i
  change (Σ k : Item5OrdinaryTrimAddress, (B x k).Ix) at i
  rcases i with ⟨k, a⟩
  cases k with
  | inl k =>
    change (A p).Ix at a
    let ζ : ℂ := if jetIrrelevantWord l then 1 else 0
    change trimOccurrenceMass (.bind G (B x')) F w W ⟨.inl k, T p a⟩ =
      trimOccurrenceMass (.bind G (B x)) F w W ⟨.inl k, a⟩
    rw [Item5PrimitivePrefix.trimOccurrenceMass_bind, Item5PrimitivePrefix.trimOccurrenceMass_bind]
    have he : trimOccurrenceMass ((A (p.translateSources t)).scale ζ) F w W (T p a) =
        trimOccurrenceMass ((A p).scale ζ) F w W a := by
      rw [Item5CenteredAddress.scale_occurrenceMass, Item5CenteredAddress.scale_occurrenceMass, hA a]
    by_cases hk : (Sum.inl k : Item5OrdinaryTrimAddress) ∈ G F
    · rw [ite_eq_left hk, ite_eq_left hk]
      exact he
    · rw [ite_eq_right hk, ite_eq_right hk]
  | inr k =>
    let P := Q x (.inr k)
    let R := Q x' (.inr k)
    change (A P.slot).Ix at a
    change trimOccurrenceMass (.bind G (B x')) F w W ⟨.inr k, a⟩ =
      trimOccurrenceMass (.bind G (B x)) F w W ⟨.inr k, a⟩
    rw [Item5PrimitivePrefix.trimOccurrenceMass_bind, Item5PrimitivePrefix.trimOccurrenceMass_bind]
    have h : ‖R.weight‖ₑ = ‖P.weight‖ₑ :=
      item5_ordinaryEnorm_translate (k.correction D j) n l x t
    have he : trimOccurrenceMass ((A P.slot).scale R.weight) F w W a =
        trimOccurrenceMass ((A P.slot).scale P.weight) F w W a := by
      rw [Item5CenteredAddress.scale_occurrenceMass, Item5CenteredAddress.scale_occurrenceMass, h]
    by_cases hk : (Sum.inr k : Item5OrdinaryTrimAddress) ∈ G F
    · rw [ite_eq_left hk, ite_eq_left hk]
      exact he
    · rw [ite_eq_right hk, ite_eq_right hk]

end TiltedIsing.Impl.RG.Packet3.Item5RemainderSlot
