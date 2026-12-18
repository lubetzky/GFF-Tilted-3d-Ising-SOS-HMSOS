-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

/-! # The original Wick cutoff at a transported sourced occurrence -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem trimOccurrenceMass_bind {I : Type} (Z : Item5Cutoff → Finset I)
    (A : I → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : Σ i, (A i).Ix) :
    trimOccurrenceMass (.bind Z A) F w W v =
      if v.1 ∈ Z F then trimOccurrenceMass (A v.1) F w W v.2 else 0 := by
  unfold trimOccurrenceMass
  have hs : v ∈ (Item5AddressFamily.bind Z A).select F ↔
      v.1 ∈ Z F ∧ v.2 ∈ (A v.1).select F := Finset.mem_sigma
  by_cases h : v.1 ∈ Z F
  · by_cases hi : v.2 ∈ (A v.1).select F
    · exact (ite_eq_left (hs.mpr ⟨h, hi⟩)).trans
        (((ite_eq_left h).trans (ite_eq_left hi)).symm)
    · exact (ite_eq_right (fun hv => hi (hs.mp hv).2)).trans
        (((ite_eq_left h).trans (ite_eq_right hi)).symm)
  · exact (ite_eq_right (fun hv => h (hs.mp hv).1)).trans (ite_eq_right h).symm

private theorem trimOccurrenceMass_scale (A : Item5AddressFamily) (c : ℂ)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (i : A.Ix) :
    trimOccurrenceMass (A.scale c) F w W i = ‖c‖ₑ * trimOccurrenceMass A F w W i := by
  unfold trimOccurrenceMass
  change (if i ∈ A.select F then W * (‖c * A.coefficient i‖ₑ * _) else 0) =
    ‖c‖ₑ * (if i ∈ A.select F then W * (‖A.coefficient i‖ₑ * _) else 0)
  by_cases h : i ∈ A.select F
  · simp only [h, ite_true, enorm_mul]
    ac_rfl
  · simp only [h, ite_false, mul_zero]

/-- The index at a nonempty word retains its exterior permutation,
complete Wick label and recursive child occurrence. -/
abbrev SourceWickIx (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :=
  Σ π : Equiv.Perm (Fin n),
    fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) ⟨e.1 :: e.2, n, l ∘ π, x ∘ π⟩

/-- At positive order the exterior scalar is just the normalized sign.
The unary or branch cutoff is tested on the whole label before reading
the recursive child mass. -/
theorem sourceWickAddresses_cons_row (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : X.SourceWickIx Y j e n l x) :
    let s : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
    let p := s.exteriorProbe D v.1
    let a := v.2.1
    let B := a.2.addressChildren (D := D) (fun k => X.history k.val) (fun k => Y.history k.val)
      (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
      (fun k => p.slot.legs (Fin.cast a.1.external_eq k))
      (fun k => p.slot.positions (Fin.cast a.1.external_eq k))
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
    trimOccurrenceMass (X.sourceWickAddresses Y j unary s) F w W v =
      if a ∈ (Item5FieldRootAddress.window D j (F.1.lattice j) p.slot.positions).filter
          (fun i => decide (i.1.siblings = 0) = unary) then
        (n.factorial : ENNReal)⁻¹ * trimOccurrenceMass B F w W v.2.2
      else 0 := by
  intro s p a B
  have hnorm : ‖p.weight‖ₑ = (n.factorial : ENNReal)⁻¹ := by
    change ‖(n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign v.1 : ℂ)‖ₑ = _
    have hs : ‖(Equiv.Perm.sign v.1 : ℂ)‖ₑ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign v.1) with h | h <;> simp [h]
    rw [enorm_mul, hs, mul_one, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero n)]
    simp [enorm]
  let Probe (π : Equiv.Perm (Fin n)) := s.exteriorProbe D π
  let Z (π : Equiv.Perm (Fin n)) (G : Item5Cutoff) :=
    (Item5FieldRootAddress.window (e := (Probe π).slot.word) D j (G.1.lattice j)
      (Probe π).slot.positions).filter (fun i => decide (i.1.siblings = 0) = unary)
  let C (π : Equiv.Perm (Fin n))
      (i : Item5FieldRootAddress (Probe π).slot.degree (Probe π).slot.word) :=
    i.2.addressChildren (D := D) (j := j) (fun k => X.history k.val) (fun k => Y.history k.val)
      (X.source j) (Y.source j) i.1.datum.mask (X.paired j).value (Y.paired j).value
      (fun k => (Probe π).slot.legs (Fin.cast i.1.external_eq k))
      (fun k => (Probe π).slot.positions (Fin.cast i.1.external_eq k))
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
  let L (π : Equiv.Perm (Fin n)) :=
    (Item5AddressFamily.bind (Z π) (C π)).scale (Probe π).weight
  have hOuter := trimOccurrenceMass_bind (fun _ => Finset.univ) L F w W v
  have hInner := trimOccurrenceMass_bind (Z v.1) (C v.1) F w W v.2
  calc
    _ = trimOccurrenceMass (L v.1) F w W v.2 :=
      hOuter.trans (ite_eq_left (Finset.mem_univ v.1))
    _ = ‖p.weight‖ₑ * trimOccurrenceMass (.bind (Z v.1) (C v.1)) F w W v.2 :=
      trimOccurrenceMass_scale (.bind (Z v.1) (C v.1)) (Probe v.1).weight F w W v.2
    _ = _ := by
      by_cases h : a ∈ Z v.1 F
      · have hc := hInner.trans (ite_eq_left (show v.2.1 ∈ Z v.1 F from h))
        exact (congrArg₂ (· * ·) hnorm hc).trans (ite_eq_left h).symm
      · have hc := hInner.trans (ite_eq_right (show v.2.1 ∉ Z v.1 F from h))
        exact ((congrArg₂ (· * ·) hnorm hc).trans (mul_zero _)).trans (ite_eq_right h).symm

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
