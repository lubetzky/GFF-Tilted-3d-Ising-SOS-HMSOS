-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
public import TiltedIsing.Impl.RG.JetKernelOneStepColorData
public import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # The retained selections of the bare reference action

Each coupling insertion has two density sites, with both
fields of a density at the same site. The source insertion has one site
and contributes one coordinate to every output. These coincidences
are built into the coordinate maps.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- The ordered field count of a polarized coupling or source vertex. -/
@[expose] def referenceUV_bareDegree (r q : ℕ) (i : Fin (r+q)) : ℕ :=
  if i.val < r then 4 else 2

/-- Ordered field slots of all coupling and source insertions. -/
abbrev ReferenceUVBareSlot (r q : ℕ) :=
  Fin (Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree r q)))

/-- Position sites of the bare action, two per coupling vertex. -/
abbrev ReferenceUVBarePositions (r q : ℕ) := Fin (2*r+q) → ℝ × ℝ

/-- Assign the two occurrences of each density to its single site. -/
@[expose] def referenceUV_bareSite {r q : ℕ} (z : JetKernelOneStepInputSlots
    (referenceUV_bareDegree r q)) : Fin (2*r+q) :=
  if hi : z.1.val < r then
    ⟨2*z.1.val + z.2.val / 2, by
      have hj := z.2.isLt
      simp [referenceUV_bareDegree, hi] at hj
      omega⟩
  else ⟨r + z.1.val, by have := z.1.isLt; omega⟩

/-- Sources carry the chirality of the corresponding test direction.
A coupling vertex has the two chiralities in density order. -/
@[expose] def referenceUV_bareChirality {r q : ℕ} (χ : Fin q → Bool)
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) : Bool :=
  if hi : z.1.val < r then decide (2 ≤ z.2.val)
  else χ ⟨z.1.val-r, by have := z.1.isLt; omega⟩

/-- The subset of original slots determines all three occurrence roles. -/
@[expose] noncomputable def referenceUV_bareRole {r q : ℕ}
    (s : Finset (ReferenceUVBareSlot r q)) : ReferenceUVBareSlot r q → FirstTreeFieldRole :=
  fun j =>
    if j ∈ s then .external
    else if ((jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm j).2.val % 2 = 0
    then .fastBlack else .fastWhite

/-- All retained subsets of the required degree having equal fast colour
counts. Repeated site labels never identify distinct retained subsets. -/
@[expose] noncomputable def referenceUV_bareSelections (r q f : ℕ) :
    Finset (Finset (ReferenceUVBareSlot r q)) :=
  Finset.univ.filter fun s =>
    firstTreeRoleCount (referenceUV_bareRole s) .fastWhite =
        firstTreeRoleCount (referenceUV_bareRole s) .fastBlack ∧
      firstTreeRoleCount (referenceUV_bareRole s) .external = f

/-- Lift a coupling-vertex index to its two density sites. -/
@[expose] def referenceUV_barePair {r q : ℕ} (i : Fin r) (j : Fin 2) : Fin (2*r+q) :=
  ⟨2*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- Lift a source index to its position site. -/
@[expose] def referenceUV_bareSource {r q : ℕ} (i : Fin q) : Fin (2*r+q) :=
  ⟨2*r+i.val, by have := i.isLt; omega⟩

/-- The bare potential product and Haar factors, with the chosen density
site fixed at zero. All remaining sites are integrated over the central
square, using real lifts for evaluating the twisted covariance. -/
@[expose] noncomputable def referenceUV_barePinnedMeasure {r q : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (anchor : Fin (2*r+q)) :
    VectorMeasure (ReferenceUVBarePositions r q) ℂ :=
  (Measure.pi fun i : Fin (2*r+q) =>
    if i = anchor then Measure.dirac (0 : ℝ × ℝ)
    else volume.restrict (Metric.closedBall 0 (L/2))).withDensityᵥ
      (fun x => ∏ i : Fin r, v (referenceUV_toSquareTorus L
        (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1))))

/-- The retained occurrence in the enumeration used by the selected
logarithm. Its original position and field labels travel together. -/
@[expose] noncomputable def referenceUV_bareRetainedSlot {r q f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (i : Fin f) :
    JetKernelOneStepInputSlots (referenceUV_bareDegree r q) := by
  have hs := (Finset.mem_filter.mp s.property).2
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  exact (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
    (firstTreeBalancedRoleEnum role hs.1 (Fin.natAdd (k+k) (Fin.cast hs.2.symm i)))

/-- A retained word records the chirality and colour of each slot. -/
@[expose] noncomputable def referenceUV_bareRetainedWord {r q f : ℕ} (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (i : Fin f) : Bool × Bool :=
  let j := referenceUV_bareRetainedSlot s i
  (referenceUV_bareChirality χ j, decide (j.2.val % 2 = 0))

/-- Build the actual selected input from the ordered density words. The
probe wedge assigns one independent basis vector to each retained
occurrence. The output frame is chosen by a surviving source or field. -/
@[expose] noncomputable def referenceUV_bareSelectedCoefficient
    {r q f : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
      (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q)) := by
  have hs := (Finset.mem_filter.mp s.property).2
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  let e := firstTreeBalancedRoleEnum role hs.1
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let b := fun i : Fin k => slot (e (Fin.castAdd _ (Fin.castAdd k i)))
  let w := fun i : Fin k => slot (e (Fin.castAdd _ (Fin.natAdd k i)))
  let sites : Fin f ⊕ Fin q → Fin (2*r+q) :=
    Sum.elim (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource
  exact {
    contractedPairs := k
    retainedSlots := firstTreeRoleCount role .external
    probeSize := f
    occurrences := firstTreeOccurrenceRelabel
      (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)) e
    evenWords := firstTreeOccurrenceRelabel_even _ e (fun i => by
      simp only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn]
      unfold referenceUV_bareDegree
      split_ifs <;> decide)
    blackChirality := referenceUV_bareChirality χ ∘ b
    whiteChirality := referenceUV_bareChirality χ ∘ w
    blackPosition := fun x i => x (referenceUV_bareSite (b i))
    whitePosition := fun x i => x (referenceUV_bareSite (w i))
    retainedProbes := fun _ i => blackVector (Fin.cast hs.2 i)
    monomial := Finset.univ.image (fun i : Fin f => i.castLE (by omega))
    measure := referenceUV_barePinnedMeasure L v (sites j)
    positions := fun x i => x (sites i) }

/-- The sum of all polarized retained-leg contributions at the given
coupling, fermion and source degrees, using a chosen surviving anchor.
The two factorials convert polarization to ordinary power coefficients. -/
@[expose] noncomputable def referenceUV_torusOrderedCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_anchoredCoefficient
    (Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bareRetainedWord χ s = α))
    (fun s => referenceUV_bareSelectedCoefficient L v χ s j)
    (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) L hL M h n j

end TiltedIsing.Impl.RG
