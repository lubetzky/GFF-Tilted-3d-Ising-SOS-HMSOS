-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceActualVacuumLoop
public import TiltedIsing.Impl.RG.RouteBReferenceRootedChild

/-! # Source-pinned placement of the actual lattice vacuum matching -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Recenter an actual prepared vacuum matching at the first source.
Every incoming word is then read at its own field pivot, and the
common translation cancels from each covariance. The test is still
evaluated on the original ordered source edges. -/
theorem packet9RouteB_rootedVacuumMatching_of_summable
    (D₀ : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ n, V f m hf χ α n = 0)
    (hRatio : ∀ j, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g j ≠ 0)
    (j : ℕ) {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r q m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (m+1) → Fin r)
    (σ : Equiv.Perm (Fin q)) (test : (Fin (m+1) → CoefficientRgEdge) → ℂ) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D₀ g { Z with source := -Z.source }).toPrimitive
    let O := Fin (q+q+0) → JetLeg × Pt
    let W := Fin (m+1) → CoefficientRgEdge
    let row (y : W × O) :=
      let e := List.ofFn y.1
      let own := owner ∘ Fin.cast List.length_ofFn
      let K i := Q.sourcePrepared j (subword e own i)
      test y.1 * (jetKernelOneStepInputProduct A (fun i => K i (A.words i).length) y.2 *
        gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (y.2 ∘ Fin.castAdd 0)) σ)
    let I := ((i : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner i) ×
      {x : Fin r → Pt // x (owner 0) = 0}
    let e (y : I) (u : Pt) := ((item5PinnedBranchEquiv A pivot owner u).symm y).2.val
    let rel (y : I) :=
      let place (l : Fin (q+q+0)) :=
        let t := (y.1 (A.owner l)).1.val (A.wordSlot l)
        (t.1,t.2 + y.2.val (A.owner l))
      (∏ i, Q.sourcePrepared j ((item5AllocationSlots owner i).map (y.1 i).2) (A.words i).length
        (fun k => ((y.1 i).1.val k).1) (fun k => ((y.1 i).1.val k).2)) *
        gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (place ∘ Fin.castAdd 0)) σ
    (Summable (fun y : W × O => ‖row y‖) ↔
      Summable (fun y : I × Pt => ‖rel y.1 * test (e y.1 y.2)‖)) ∧
    (Summable (fun y : W × O => ‖row y‖) →
      (∑' y, row y) = ∑' y : I, rel y * ∑' u : Pt, test (e y u)) := by
  classical
  intro Z Q O W row I e rel
  let key (x : W × O) := anchor (x.1 0)
  let E : I × Pt ≃ W × O :=
    (Equiv.prodComm I Pt).trans ((Equiv.sigmaEquivProd Pt I).symm.trans
      ((Equiv.sigmaCongrRight fun u => (item5PinnedBranchEquiv (L := JetLeg) A pivot owner u).symm.trans
        ((Equiv.prodComm O (Item5PinnedSources m u)).trans
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun w : W => anchor (w 0) = u)).symm)).trans
        (Equiv.sigmaFiberEquiv key)))
  have hRow (y : I) (u : Pt) : row (E (y,u)) = rel y * test (e y u) := by
    let P := (item5PinnedBranchEquiv A pivot owner u).symm y
    let place (l : Fin (q+q+0)) :=
      let t := (y.1 (A.owner l)).1.val (A.wordSlot l)
      (t.1,t.2 + y.2.val (A.owner l))
    let shift := u - anchor (item5BranchSourceOffsets y.1 0)
    have hField (l : Fin (q+q+0)) : P.1 l = ((place l).1, (place l).2 + shift) := by
      have h := item5PinnedBranchEquiv_symm_word A pivot owner u y.1 y.2
        (A.owner l) (A.wordSlot l)
      rw [A.get_wordSlot] at h
      simpa only [P, place, shift, item5BranchAbsolutePivot, add_assoc] using h
    have hCov : jetKernelOneStepCovariance G.value (P.1 ∘ Fin.castAdd 0) =
        jetKernelOneStepCovariance G.value (place ∘ Fin.castAdd 0) := by
      funext a b
      simp only [jetKernelOneStepCovariance, Function.comp_apply, hField]
      exact G.translate shift _ _
    let e₀ := List.ofFn P.2.val
    let a₀ := owner ∘ Fin.cast (List.length_ofFn (f := P.2.val))
    let K i := Q.sourcePrepared j (subword e₀ a₀ i) (A.words i).length
    let child i := Q.sourcePrepared j ((item5AllocationSlots owner i).map (y.1 i).2)
      (A.words i).length (fun k => ((y.1 i).1.val k).1) (fun k => ((y.1 i).1.val k).2)
    have hProd : jetKernelOneStepInputProduct A K P.1 = ∏ i, child i := by
      unfold jetKernelOneStepInputProduct
      exact Finset.prod_congr rfl fun i _ => packet9RouteBReference_rootedChild_eq
        D₀ b g c V hfin hV hRatio j A pivot owner u y.1 y.2 i
    change test P.2.val * (jetKernelOneStepInputProduct A K P.1 * gaussianMomentCoefficient
      (jetKernelOneStepCovariance G.value (P.1 ∘ Fin.castAdd 0)) σ) =
      ((∏ i, child i) * gaussianMomentCoefficient
        (jetKernelOneStepCovariance G.value (place ∘ Fin.castAdd 0)) σ) * test P.2.val
    rw [hCov, hProd, mul_comm]
  have hNorm : (fun y : W × O => ‖row y‖) ∘ E =
      (fun y : I × Pt => ‖rel y.1 * test (e y.1 y.2)‖) :=
    funext fun y => congrArg norm (hRow y.1 y.2)
  constructor
  · rw [← hNorm]
    exact E.summable_iff.symm
  intro hMass
  rw [← E.tsum_eq row]
  have h := hMass.of_norm.comp_injective E.injective
  refine h.tsum_prod.trans ?_
  apply tsum_congr
  intro y
  simp only [Function.comp_apply, hRow, tsum_mul_left]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
