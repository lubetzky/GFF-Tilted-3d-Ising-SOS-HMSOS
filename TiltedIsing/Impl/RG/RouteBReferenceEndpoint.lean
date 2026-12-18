-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSampling
public import TiltedIsing.Impl.RG.RouteBSourceEndpoints
public import TiltedIsing.Impl.RG.PlaneShellCard
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed

/-! # C.3 endpoint on ordered lattice words

Use the field conversion of the sampled ordinary seed and the labelled
density units of `SelectedPlane.seedOrder`. Both field and source positions
enter the same anchored sample.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- The labelled, field-bearing C.3 UV coefficient series at one width.
The compact-width endpoint theorem supplies these orders together. -/
abbrev RouteBReferenceOrders :=
  (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
    ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ

/-- Sum the UV coefficients in variation at the native unit-symbol
coupling, retaining the bare term at order zero. -/
noncomputable def routeBReferenceUVMeasure (G : AdaptedInfraredCutoffData) (g : ℝ)
    (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
    (hfin : (∑' r, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
      V f m hf χ α r).variation Set.univ) ≠ ⊤) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  referenceUV_sumCoefficients
    (fun r => ((g : ℂ) / (packet7C3Parameters G).discriminant)^r • V f m hf χ α r) hfin

/-- The sampled ordered row includes one chirality and edge-label factor
per source occurrence. The two factorials convert from Taylor measures
to the ordered field and labelled source coefficients. -/
noncomputable def routeBReferenceOrderedSource (G : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (e : PosWord) : Raw := by
  classical
  intro f a x
  exact if hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1) then
    if ∀ i, (a i).2 = JetMultiIndex.zero then
      let m := (e.1 :: e.2).length
      let edges := (e.1 :: e.2).get
      let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
      let y i := Sum.elim x (anchor ∘ edges) (nativeUVC3LatticeSlots f m hf.1 i) -
        x ⟨0, by omega⟩
      let weight (b : Bool) (r : Fin 3) :=
        c r (referenceLatticeOrientedFlavor G (if b then 0 else 1)) /
          ((infraredScale G.shell 0 : ℂ) *
            Weak51.packet9InitialDensity G g (if b then 1 else -1))
      ((f.factorial : ℂ) * (m.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ)) *
        (∑ χ : Fin m → Bool, (∏ i, weight (χ i) (edges i).2) *
          packet8RouteBSampledCoefficient G f m hf.1 (W f m hf.1 χ α) y) *
        ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum G.shell.p (a i).1) (x i)
    else 0
  else 0

/-- Apply the exterior projection to the sampled source endpoint and
retain the two labelled source orders used by Route B. -/
noncomputable def routeBReferenceSource (G : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : PosWord → Raw :=
  routeBSourceEndpoint 1 (fun e => jetAntisymmetrize (routeBReferenceOrderedSource G g c W e))

/-- The exterior projection gives the exact alternating and balanced
source law at both retained orders. -/
theorem routeBReferenceSource_law (G : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    SourceLaw (routeBReferenceSource G g c W) := by
  classical
  intro e n a x
  simp only [routeBReferenceSource, routeBSourceEndpoint, one_pow, one_mul]
  split_ifs
  · refine ⟨jetAntisymmetrize_permute _ n a x, ?_⟩
    intro h
    have hz (π : Equiv.Perm (Fin n)) :
        routeBReferenceOrderedSource G g c W e n (a ∘ π) (x ∘ π) = 0 := by
      have hp : ¬ (2 ≤ n ∧ Even n ∧
          InfraredBalancedLabels (fun i => ((a ∘ π) i).1)) := by
        intro hb
        exact h ⟨hb.1, hb.2.1, (jetBalanced_comp a π).mp hb.2.2⟩
      simp only [routeBReferenceOrderedSource, dite_eq_right hp]
    simp only [jetAntisymmetrize, hz, mul_zero, Finset.sum_const_zero]
  · simp

end TiltedIsing.Impl.RG.Packet3
