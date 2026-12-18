-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingOrderedTest
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingTestMass

/-! # Absolute convergence on the original ordered matching carrier -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Pull the absolute matching estimate back to the lattice Fourier tuples
at their original pin. Each retained permutation determines its own pinned
occurrence in the complete input word. -/
theorem routeB_orderedFieldMatching_summable_of_childMass
    {p₀ : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p₀)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p₀ U)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (owner : Fin m → Fin (r+1))
    (σ : Equiv.Perm (Fin d.pairs))
    (hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (hLine : ∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖))
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (π : Equiv.Perm (Fin d.external)) :
    let pin := π.symm ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
    let A := d.family
    let I := (Fin d.external → JetMultiIndex) × RGAnchoredPositionTuple (d.external+m-1)
    (∀ v (k : Fin (A.words v).length),
      Summable (fun y : {w : Fin (A.words v).length → JetLeg × Pt // (w k).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge) =>
        ‖U ((item5AllocationSlots owner v).map y.2) (A.words v).length
          (Prod.fst ∘ y.1.val) (Prod.snd ∘ y.1.val)‖)) →
    Summable (fun x : I × (Fin (d.pairs+d.pairs) → JetLeg × Pt) =>
      let w := routeBOrderedFieldOccurrenceEquiv (q := d.pairs) d.nonconstant α col π x
      ‖routeBFieldMatchingTestedRow G U A d.mask owner σ (α ∘ π) (u ∘ π) η w.val.1 w.val.2‖) := by
  intro pin A I hChild
  obtain ⟨root,pivot,hPin⟩ := d.retained_pivot_exists pin
  have hMass := routeB_fieldMatchingTested_summable_of_childMass G hU A root pivot owner σ hc hLine
    (α ∘ π) (u ∘ π) η d.mask (fun v => hChild v (pivot v))
  let E := routeBOrderedFieldOccurrenceEquiv (q := d.pairs) d.nonconstant α col π
  let pack (w : I × (Fin (d.pairs+d.pairs) → JetLeg × Pt)) :
      {z : Fin (d.pairs+d.pairs+d.external) → JetLeg × Pt //
        (z ((A.words root).get (pivot root))).2 = 0} × (Fin m → CoefficientRgEdge) :=
    (⟨(E w).val.1, by rw [hPin]; exact (E w).property.1⟩, (E w).val.2)
  have hPack : Function.Injective pack := by
    intro i j h
    apply E.injective
    exact Subtype.ext (Prod.ext (congrArg (fun w => w.1.val) h) (congrArg (fun w => w.2) h))
  change Summable (fun x : I × _ =>
    ‖routeBFieldMatchingTestedRow G U A d.mask owner σ (α ∘ π) (u ∘ π) η
      (pack x).1.val (pack x).2‖)
  exact hMass.comp_injective hPack

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
