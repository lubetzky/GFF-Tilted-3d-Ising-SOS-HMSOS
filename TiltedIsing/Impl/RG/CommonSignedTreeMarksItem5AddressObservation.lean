-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveObservation

/-! # Common signed occurrence family of the four item 5 observations -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

/-- Descend from each complete signed vacuum atom to the actual incoming
ordinary or sourced child, on the same centered window. -/
noncomputable def addressScalar (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (e : PosWord) : Item5AddressFamily :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  .bind (fun F => Item5VacuumRootAddress.window D j (F.1.lattice j) (e.1 :: e.2)) fun i =>
    i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.2.mask
      (X.paired j).value (Y.paired j).value
      (fun l => (Fin.cast i.1.2.vacuum l).elim0) (fun l => (Fin.cast i.1.2.vacuum l).elim0)
      (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)

@[simp] theorem restrict_addressScalar (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ) (e : PosWord) (F : Item5Cutoff) :
    (addressScalar X Y j e).restrict F = expandScalar X Y F.1 hValid j e := by
  simp only [addressScalar, expandScalar, Item5AddressFamily.restrict_bind,
    Item5CenteredAddress.restrict_addressChildren, Item5PrimitivePrefix.restrict_addressRemainder _ hValid,
    Item5PrimitivePrefix.restrict_addressRemainderChange _ _ hValid]

/-- Expand the numerator mark and the old numerator in a ratio mark,
with the direct source carry already subtracted. -/
noncomputable def addressBilinear (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) : Item5AddressFamily :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  .bind (fun F => Item5BilinearMark.window D j F.1 F.2 e) fun b =>
    let π := b.2.1
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) (π i), JetMultiIndex.zero)
    let x := fun i => b.1 (π i) + anchor e
    let c : ℂ := ((2 : ℕ).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
    match b.2.2 with
    | .inl i => .scale (c * (1 + Y.outgoing j)⁻¹)
      (i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
        (X.paired j).value (Y.paired j).value
        (fun k => l (Fin.cast i.1.external_eq k)) (fun k => x (Fin.cast i.1.external_eq k))
        (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j))
    | .inr i => .scale (c * ((1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹))
      (i.2.addressChildren (D := D) H (X.source j) i.1.datum.mask (X.paired j).value
        (fun k => l (Fin.cast i.1.external_eq k)) (fun k => x (Fin.cast i.1.external_eq k))
        (X.addressRemainder j))

@[simp] theorem restrict_addressBilinear (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) (F : Item5Cutoff) :
    (addressBilinear X Y j e v w).restrict F = expandBilinear X Y F.1 F.2 hValid j e v w := by
  simp only [addressBilinear, expandBilinear, Item5AddressFamily.restrict_bind]
  congr 1
  funext b
  rcases b with ⟨_, _, _ | _⟩ <;>
    simp only [Item5AddressFamily.restrict_scale, Item5CenteredAddress.restrict_addressChildren,
      Item5CenteredUnmarkedAddress.restrict_addressChildren,
      Item5PrimitivePrefix.restrict_addressRemainder _ hValid,
      Item5PrimitivePrefix.restrict_addressRemainderChange _ _ hValid]

/-- The same recursively expanded family serves the scalar, remainder,
generated bilinear and carry-subtracted matrix entry. -/
noncomputable def address (X Y : Item5PrimitivePrefix D) (j : ℕ) :
    Item5Observation → Item5AddressFamily
  | .scalar e => addressScalar X Y j e
  | .remainder (e, es) n a x => X.addressRemainderChange Y (j + 1) ⟨e :: es, n, a, x⟩
  | .bilinear e v w => addressBilinear X Y j e v w
  | .unit k e v w v' w' =>
    addressBilinear (X.withUnitSource k e v w) (Y.withUnitSource k e v w) j e v' w'

@[simp] theorem restrict_address (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ)
    (q : Item5Observation) (F : Item5Cutoff) :
    (address X Y j q).restrict F = expand X Y F.1 F.2 hValid j q := by
  cases q with
  | scalar e => exact restrict_addressScalar X Y hValid j e F
  | remainder e n a x =>
    rcases e with ⟨e, es⟩
    exact X.restrict_addressRemainderChange Y hValid (j + 1) ⟨e :: es, n, a, x⟩ F
  | bilinear e v w => exact restrict_addressBilinear X Y hValid j e v w F
  | unit k e v w v' w' =>
    exact restrict_addressBilinear (X.withUnitSource k e v w) (Y.withUnitSource k e v w)
      hValid j e v' w' F

/-- Fix the initial or single-scale switch at the outermost occurrence. -/
noncomputable def addressChronological (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (q : Item5Observation) : Item5AddressFamily :=
  .bind (fun _ => Finset.univ : Item5Cutoff → Finset (Option (Fin (j + 1)))) fun
  | none => address X (X.replaceBefore Y 0) j q
  | some t => address (X.replaceBefore Y t.val) (X.replaceBefore Y (t.val + 1)) j q

@[simp] theorem restrict_addressChronological (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ)
    (q : Item5Observation) (F : Item5Cutoff) :
    (addressChronological X Y j q).restrict F = expandChronological X Y F.1 F.2 hValid j q := by
  simp only [addressChronological, expandChronological, Item5AddressFamily.restrict_bind]
  congr 1
  funext i
  cases i <;> exact restrict_address _ _ hValid j q F

/-- The fixed coefficients reconstruct the signed difference on every
common cutoff, with the existing complete-fibre finite evaluator. -/
theorem sum_addressChronological (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ)
    (q : Item5Observation) (F : Item5Cutoff) :
    let A := addressChronological X Y j q
    (∑ i ∈ A.supportedWindow F, A.coefficient i.val) =
      finite Y F.1 F.2 j q - finite X F.1 F.2 j q := by
  dsimp only
  calc
    _ = ((addressChronological X Y j q).restrict F).value :=
      Item5AddressFamily.sum_supportedWindow _ _
    _ = _ := by
      rw [restrict_addressChronological X Y hValid j q F]
      exact value_expandChronological X Y F.1 F.2 hValid j q

end TiltedIsing.Impl.RG.Packet3.Item5Observation
