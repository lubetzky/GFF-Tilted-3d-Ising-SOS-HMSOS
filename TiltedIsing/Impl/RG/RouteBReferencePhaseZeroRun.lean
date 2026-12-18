-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRun
public import TiltedIsing.Impl.RG.RouteBReferenceTaylorSeed
import Mathlib.Tactic

/-! # The phase-zero C.3 recursion with independently sampled sources -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The sampled ordered row includes one chirality and edge-label factor
per source occurrence. The two factorials convert from Taylor measures
to the ordered field and labelled source coefficients. leaves the
 sample in quasi-momentum coordinates (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
noncomputable def routeBReferencePhaseZeroOrderedSource (G : AdaptedInfraredCutoffData) (b g : ℝ)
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
          routeBReferenceMixedSample G f m hf.1 b (W f m hf.1 χ α) y)
    else 0
  else 0

/-- Apply the exterior projection to the sampled source endpoint and
retain the two labelled source orders used by Route B. -/
noncomputable def routeBReferencePhaseZeroSource (G : AdaptedInfraredCutoffData) (b g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : PosWord → Raw :=
  routeBSourceEndpoint 1 (fun e => jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource G b g c W e))

/-- The exterior projection gives the exact alternating and balanced
source law at both retained orders. -/
theorem routeBReferencePhaseZeroSource_law (G : AdaptedInfraredCutoffData) (b g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    SourceLaw (routeBReferencePhaseZeroSource G b g c W) := by
  classical
  intro e n a x
  simp only [routeBReferencePhaseZeroSource, routeBSourceEndpoint, one_pow, one_mul]
  split_ifs
  · refine ⟨jetAntisymmetrize_permute _ n a x, ?_⟩
    intro h
    have hz (π : Equiv.Perm (Fin n)) :
        routeBReferencePhaseZeroOrderedSource G b g c W e n (a ∘ π) (x ∘ π) = 0 := by
      have hp : ¬ (2 ≤ n ∧ Even n ∧
          InfraredBalancedLabels (fun i => ((a ∘ π) i).1)) := by
        intro hb
        exact h ⟨hb.1, hb.2.1, (jetBalanced_comp a π).mp hb.2.2⟩
      simp only [routeBReferencePhaseZeroOrderedSource, dite_eq_right hp]
    simp only [jetAntisymmetrize, hz, mul_zero, Finset.sum_const_zero]
  · simp

/-- Restart the concrete reference run with the mixed UV source sample.
Both source orders use the same radius and UV family. -/
noncomputable def packet8RouteBReferencePhaseZeroRun (A : AdaptedInfraredCutoffData) (b g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation Set.univ) ≠ ⊤) :
    Item5PrescribedExpansion (physicalKernelChart A false) :=
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  { packet8RouteBReferenceRun A g c V hfin with
    initial := fun e => sourceRGRawNormalize (1 + nativeStepRatio G g 0)
      (routeBReferencePhaseZeroSource G b g c W e) }

/-- The same source support and alternating law holds after the UV field
conversion applied to the initial rows of the run. -/
theorem packet8RouteBReferencePhaseZeroRun_initial_law (A : AdaptedInfraredCutoffData) (b g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) :
    SourceLaw (packet8RouteBReferencePhaseZeroRun A b g c V hfin).initial := by
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  intro e n a x
  obtain ⟨hperm, hsupport⟩ := routeBReferencePhaseZeroSource_law G b g c W e n a x
  change (∀ σ : Equiv.Perm (Fin n),
    sourceRGRawNormalize (1 + nativeStepRatio G g 0) (routeBReferencePhaseZeroSource G b g c W e)
      n (a ∘ σ) (x ∘ σ) = _) ∧ _
  constructor
  · intro σ
    simp only [packet8RouteBReferencePhaseZeroRun, sourceRGRawNormalize, hperm σ]
    ring
  · intro h
    change (1 + nativeStepRatio G g 0)⁻¹ ^ (n / 2) *
      routeBReferencePhaseZeroSource G b g c W e n a x = 0
    rw [hsupport h, mul_zero]

/-- The phase-zero source endpoint uses the prescribed dressed covariance at every shell. -/
theorem packet8RouteBReferencePhaseZeroRun_paired (A : AdaptedInfraredCutoffData) (b g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (j : ℕ) :
    (packet8RouteBReferencePhaseZeroRun A b g c V hfin).toPrimitive.paired j =
      (packet8RouteBReferenceRun A g c V hfin).toPrimitive.paired j := rfl

/-- The field character of the phased endpoint factors through the
signed exterior average. -/
theorem routeBReferenceMixedSource_eq_phaseZero_mul
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (e : PosWord) (f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt) :
    routeBReferenceMixedSource G b g c W e f a x =
      routeBReferencePhaseZeroSource G b g c W e f a x *
        ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum G.shell.p (a i).1) (x i) := by
  classical
  let phase (i : Fin f) :=
    renormalizedLatticeCharacter (referencePlanar_legMomentum G.shell.p (a i).1) (x i)
  have h (π : Equiv.Perm (Fin f)) :
      routeBReferenceMixedOrderedSource G b g c W e f (a ∘ π) (x ∘ π) =
        routeBReferencePhaseZeroOrderedSource G b g c W e f (a ∘ π) (x ∘ π) *
          ∏ i, phase i := by
    unfold routeBReferenceMixedOrderedSource routeBReferencePhaseZeroOrderedSource
    split_ifs <;> simp only [zero_mul]
    change _ * (∏ i, phase (π i)) = _ * ∏ i, phase i
    rw [Equiv.prod_comp π phase]
  simp only [routeBReferenceMixedSource, routeBReferencePhaseZeroSource,
    routeBSourceEndpoint, one_pow, one_mul]
  split_ifs
  · simp only [jetAntisymmetrize, h, ← mul_assoc, ← Finset.sum_mul, phase]
  · rw [zero_mul]

/-- The Taylor normalization applied to the endpoint. -/
noncomputable def packet8RouteBReferencePhaseZeroTaylorRun
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation Set.univ) ≠ ⊤) :
    Item5PrescribedExpansion (physicalKernelChart A false) :=
  routeBTaylorSeed (packet8RouteBReferencePhaseZeroRun A b g c V hfin)

/-- The normalized phase-zero input carries the same exterior and balance laws. -/
theorem packet8RouteBReferencePhaseZeroTaylorRun_initial_law
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    SourceLaw (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).initial :=
  routeBTaylorSeed_initial_law _ (packet8RouteBReferencePhaseZeroRun_initial_law A b g c V hfin)

end TiltedIsing.Impl.RG.Packet3
