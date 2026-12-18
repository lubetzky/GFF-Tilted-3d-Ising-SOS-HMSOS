-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedTest
public import TiltedIsing.Impl.RG.SelectedFiniteWindowVertexRead
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Grouping profile-tested signed exterior coordinates -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A bounded profile multiplier on each word commutes with signed
restoration and grouping in an exterior coordinate. The native mass
gives absolute convergence. Only the canonical words at the tested
exterior degree can contribute, even for nonzero transfer. -/
theorem finiteWindowGroupedProfileCoord_hasSum_of_mass
    {I : Type*} [Countable I] {m : ℕ} (c L T κ ρ s r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (p : I → SectorWord m) (hpos : ∀ i, 0 < (p i).1) (row : ∀ i, VM (p i).1 m)
    (v : ∀ q : SectorWord m, VM q.1 m)
    (profile : ∀ q : SectorWord m, Pos q.1 m → ℂ)
    (P : SectorWord m → ℝ) (hMeas : ∀ q, Measurable (profile q))
    (hBound : ∀ q x, ‖profile q x‖ ≤ P q) :
    let dirs (q : SectorWord m) := selectedPlaneDirections ∘ q.2.1
    let mass := nativeJetFamilyMass (fun i => (p i).1) T κ ρ s r (fun i => dirs (p i)) row
    let test (q : SectorWord m) (x : Pos q.1 m) :=
      profile q x * nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
        (Prod.fst ∘ q.2.1) (fun i => (dirs q i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
    let read (q : SectorWord m) (V : VM q.1 m) :=
      ∫ᵛ x, test q x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]
    mass < ⊤ →
    nativeJetFamilyMass (fun q : SectorWord m => q.1) T κ ρ s r dirs v ≤ mass →
    (∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} => (cast (congrArg (fun y : SectorWord m => VM y.1 m)
        (show p i.val = q from i.property)) (row i.val)) E) (v q E)) →
    (HasSum (fun q => read q (v q)) (∑' i, read (p i) (row i))) ∧
      Summable (fun i => ‖read (p i) (row i)‖) := by
  intro dirs mass test read hMass hv hSetwise
  classical
  haveI finiteRow (q : SectorWord m) (i : p ⁻¹' {q}) :
      IsFiniteMeasure ((cast (congrArg (fun y : SectorWord m => VM y.1 m)
        (show p i.val = q from i.property)) (row i.val))).variation := by
    obtain ⟨i,hi⟩ := i
    change p i = q at hi
    subst q
    exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ s r hκ hρ hs (hpos i)
      (dirs (p i)) (row i) (ENNReal.lt_top_of_tsum_ne_top hMass.ne i)
  haveI finiteWord (q : SectorWord m) : IsFiniteMeasure (v q).variation := by
    by_cases hq : 0 < q.1
    · exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ s r hκ hρ hs hq
        (dirs q) (v q) (ENNReal.lt_top_of_tsum_ne_top (ne_top_of_le_ne_top hMass.ne hv) q)
    · haveI : IsEmpty (p ⁻¹' {q}) := ⟨fun i => hq ((congrArg Sigma.fst i.property) ▸ hpos i.val)⟩
      have hz : v q = 0 := by
        ext E hE
        rw [← (hSetwise q E hE).tsum_eq, tsum_empty, zero_apply]
      rw [hz, VectorMeasure.variation_zero]
      infer_instance
  have hFibre (q : SectorWord m) :
      HasSum (fun i : p ⁻¹' {q} => read (p i.val) (row i.val)) (read q (v q)) := by
    obtain ⟨hG,B,hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
      ((basis _).coord u) (Prod.fst ∘ q.2.1) (fun i => (dirs q i).map ![(1,0),(0,1)])
    have hTest : Measurable (test q) :=
      (hMeas q).mul (hG.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
    have hTestBound (x : Pos q.1 m) : ‖test q x‖ ≤ P q * B := by
      rw [show ‖test q x‖ = ‖profile q x‖ * ‖nativeOrdinaryLabelledRetainedRead c L T a
        ((basis _).coord u) (Prod.fst ∘ q.2.1) (fun i => (dirs q i).map ![(1,0),(0,1)])
          (x ∘ Sum.inl)‖ from norm_mul _ _]
      exact mul_le_mul (hBound q x) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hBound q x))
    have hh := receivingWord_hasSum_restoredIntegral_of_setwise T _ (v q)
      (finiteWindowGroupedFibre_variation_ne_top_of_mass T κ ρ s r hκ hρ hs p hpos
        (fun i => dirs (p i)) row (fun _ => rfl) hMass q) (hSetwise q) _ hTest hTestBound
    refine hh.congr_fun fun i => ?_
    rcases i with ⟨i,hi⟩
    change p i = q at hi
    subst q
    rfl
  have hZero (q : SectorWord m) (hq : u.card ≠ q.1) (V : VM q.1 m) : read q V = 0 := by
    have hTest (x : Pos q.1 m) : test q x = 0 := by
      let G (l : Fin q.1) :=
        nativeOrdinaryOccurrenceJet c L T a (q.2.1 l).1
          ((dirs q l).map ![(1,0),(0,1)]) (x (.inl l))
      have hz : ((basis (irDim c L)).coord u) (ExteriorAlgebra.ιMulti ℂ q.1 G) = 0 :=
        coord_wedge_eq_zero_of_card_ne G u (2*irDim c L) (by omega) hq
      change profile q x * ((basis (irDim c L)).coord u) (ExteriorAlgebra.ιMulti ℂ q.1 G) = 0
      rw [hz,mul_zero]
    simp only [read,hTest,VectorMeasure.integral_zero]
  let readRow (i : I) := read (p i) (row i)
  let e := Equiv.sigmaFiberEquiv p
  have hAbsSigma : Summable (fun t : Σ q : SectorWord m, p ⁻¹' {q} => ‖readRow t.2.val‖) := by
    apply (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    refine ⟨fun q => (hFibre q).summable.norm, ?_⟩
    apply summable_of_hasFiniteSupport
    let f (z : (Fin u.card → SelectedPlaneLeg) × (Fin m → Fin 3)) : SectorWord m := ⟨u.card,z⟩
    refine (Set.finite_range f).subset ?_
    intro q hq
    by_cases hc : u.card = q.1
    · rcases q with ⟨n,z⟩
      change u.card = n at hc
      subst n
      exact ⟨z,rfl⟩
    · exfalso
      apply hq
      have hz (i : p ⁻¹' {q}) : readRow i.val = 0 :=
        hZero _ (fun h => hc (h.trans (congrArg Sigma.fst i.property))) _
      simp only [hz,norm_zero,tsum_zero]
  have hAbs : Summable (fun i => ‖readRow i‖) := e.summable_iff.mp hAbsSigma
  exact ⟨(e.hasSum_iff.mpr hAbs.of_norm.hasSum).sigma hFibre,hAbs⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
