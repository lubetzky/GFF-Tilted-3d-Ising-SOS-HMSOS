-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroRun
import Mathlib.Tactic

/-! # Common translations fields and source anchors -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

private theorem phaseZeroOrderedSource_translate
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    ∀ (m : ℕ) (e f : Fin (m+1) → CoefficientRgEdge) (t : Pt),
      (∀ i, (f i).2 = (e i).2 ∧ anchor (f i) = anchor (e i) + t) →
      ∀ n a x, routeBReferencePhaseZeroOrderedSource G b g c W
          (f 0, List.ofFn (f ∘ Fin.succ)) n a (fun i => x i + t) =
        routeBReferencePhaseZeroOrderedSource G b g c W
          (e 0, List.ofFn (e ∘ Fin.succ)) n a x := by
  classical
  intro m e f t h n a x
  by_cases hn : 2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)
  · by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
    · have hlist (v : Fin (m+1) → CoefficientRgEdge) :
          v 0 :: List.ofFn (v ∘ Fin.succ) = List.ofFn v := (List.ofFn_succ (f := v)).symm
      simp only [routeBReferencePhaseZeroOrderedSource, dite_eq_left hn, ite_eq_left ha]
      generalize he : e 0 :: List.ofFn (e ∘ Fin.succ) = es
      generalize hf : f 0 :: List.ofFn (f ∘ Fin.succ) = fs
      rw [hlist e] at he
      rw [hlist f] at hf
      subst es
      subst fs
      simp only [List.length_ofFn]
      congr 1
      let read (v : Σ k, Fin k → CoefficientRgEdge) (y : Fin n → Pt) : ℂ :=
        ∑ χ : Fin v.1 → Bool,
          (∏ i, c (v.2 i).2 (referenceLatticeOrientedFlavor G (if χ i then 0 else 1)) /
            ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ i then 1 else -1))) *
          routeBReferenceMixedSample G n v.1 hn.1 b
            (W n v.1 hn.1 χ (packet7C3SeedLabelEquiv G n
              (fun i => referenceTorus_jetToLabel (a i).1)))
            (fun i => Sum.elim y (anchor ∘ v.2) (nativeUVC3LatticeSlots n v.1 hn.1 i) -
              y ⟨0, by omega⟩)
      have hpair (L : List CoefficientRgEdge) (k : ℕ) (v : Fin k → CoefficientRgEdge)
          (hk : L.length = k) (hv : ∀ i, L.get i = v (Fin.cast hk i)) :
          (⟨L.length, L.get⟩ : Σ k, Fin k → CoefficientRgEdge) = ⟨k, v⟩ := by
        subst k
        congr 1
        funext i
        exact hv i
      have htuple (v : Fin (m+1) → CoefficientRgEdge) :=
        hpair (List.ofFn v) (m+1) v List.length_ofFn (List.get_ofFn v)
      change read ⟨_, (List.ofFn f).get⟩ (fun i => x i+t) = read ⟨_, (List.ofFn e).get⟩ x
      rw [htuple e, htuple f]
      unfold read
      apply Finset.sum_congr rfl
      intro χ _
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by rw [(h i).1]
      · congr 1
        funext i
        cases hslot : nativeUVC3LatticeSlots n (m + 1) hn.1 i with
        | inl j => simp [hslot]
        | inr j => simp [hslot, (h j).2]
    · simp [routeBReferencePhaseZeroOrderedSource, hn, ha]
  · simp [routeBReferencePhaseZeroOrderedSource, hn]

/-- A simultaneous shift of fields and source anchors leaves the complete
phase-zero row invariant, with the source directions in their original order. -/
theorem routeBReferencePhaseZeroSource_translate
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (m : ℕ) (e f : Fin (m+1) → CoefficientRgEdge) (t : Pt)
    (h : ∀ i, (f i).2 = (e i).2 ∧ anchor (f i) = anchor (e i) + t)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    routeBReferencePhaseZeroSource G b g c W
        (f 0, List.ofFn (f ∘ Fin.succ)) n a (fun i => x i + t) =
      routeBReferencePhaseZeroSource G b g c W
        (e 0, List.ofFn (e ∘ Fin.succ)) n a x := by
  classical
  simp only [routeBReferencePhaseZeroSource, routeBSourceEndpoint, List.length_ofFn, one_pow, one_mul]
  split_ifs
  · simp only [jetAntisymmetrize]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    rw [show ((fun i => x i + t) ∘ π) = (fun i => (x ∘ π) i + t) from rfl,
      phaseZeroOrderedSource_translate G b g c W m e f t h n (a ∘ π) (x ∘ π)]
  · rfl

end TiltedIsing.Impl.RG.Packet3
