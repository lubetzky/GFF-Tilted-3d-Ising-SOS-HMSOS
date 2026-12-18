-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePreparedTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge

/-! # Rooted child coefficients in the all-order reference contraction -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem rootedChild_translate_source (t : Pt) (e : CoefficientRgEdge) :
    item5TranslateSource t e = physicalT2ShiftEdge t e := by
  rcases t with ⟨x,y⟩
  rcases e with ⟨⟨a,b⟩,col⟩
  simp [item5TranslateSource, item5SourceAt, physicalT2ShiftEdge, anchor,
    firstTreePlanarOccurrence, Lozenge.blackVertex, selectedPatchFourierCoord, add_comm]

/-- On the comparison run, each actual allocated child coefficient
depends only on its rooted configuration. Its field character is
trivial in the neutral sector and the other coefficients vanish.
The child word keeps the original ordering of the source owners. -/
theorem packet9RouteBReference_rootedChild_eq
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ n, V f m hf χ α n = 0)
    (hRatio : ∀ j, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g j ≠ 0)
    (j : ℕ) {r N m : ℕ} (F : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (F.words i).length) (owner : Fin (m+1) → Fin r)
    (u : Pt) (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) F pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let p := (item5PinnedBranchEquiv F pivot owner u).symm (z,x)
    let w := List.ofFn p.2.val
    let a := owner ∘ Fin.cast List.length_ofFn
    Q.sourcePrepared j (subword w a i) (F.words i).length
        (fun k => (p.1 ((F.words i).get k)).1) (fun k => (p.1 ((F.words i).get k)).2) =
      Q.sourcePrepared j ((item5AllocationSlots owner i).map (z i).2) (F.words i).length
        (fun k => ((z i).1.val k).1) (fun k => ((z i).1.val k).2) := by
  intro Z Q p w a
  let X := (packet9RouteBReferenceAllOrderRun A b g (-c) V hfin).toPrimitive
  have hQ : Q = X := congrArg Item5PrescribedExpansion.toPrimitive
    (packet9RouteBReferenceAllOrderRun_negatedContacts A b g c V hfin)
  let t := item5BranchAbsolutePivot u z x i
  let w' := (item5AllocationSlots owner i).map (z i).2
  let β (k : Fin (F.words i).length) := ((z i).1.val k).1
  let y (k : Fin (F.words i).length) := ((z i).1.val k).2
  have hWord : subword w a i = w'.map (physicalT2ShiftEdge t) := by
    have h := item5PinnedBranchEquiv_symm_subword F pivot owner u z x i
    change subword w a i = w'.map (item5TranslateSource t) at h
    rw [h, funext (rootedChild_translate_source t)]
  have hFields (k : Fin (F.words i).length) : p.1 ((F.words i).get k) = (β k, y k + t) :=
    item5PinnedBranchEquiv_symm_word F pivot owner u z x i k
  rw [hQ, hWord]
  simp only [hFields]
  change X.sourcePrepared j (w'.map (physicalT2ShiftEdge t)) _ β (fun k => y k + t) =
    X.sourcePrepared j w' _ β y
  by_cases h : (∑ l, referenceFlavorCharge (β l).1) = 0
  · have hCov := packet9RouteBReferenceAllOrderRun_prepared_covariant A b g (-c) V hfin hV hRatio j
    change PhysicalT2SourceCovariant (physicalKernelChart A false).p (X.sourcePrepared j) at hCov
    rw [hCov t w' _ β y, jetWordMomentum_eq_zero_of_referenceFlavorNeutral _ _ h]
    simp [renormalizedLatticeCharacter, sourceMomentumDot]
  · exact (packet9RouteBReferenceAllOrderRun_prepared_neutral A b g (-c) V hfin hV hRatio
        j _ _ β _ h).trans
      (packet9RouteBReferenceAllOrderRun_prepared_neutral A b g (-c) V hfin hV hRatio
        j _ _ β _ h).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
