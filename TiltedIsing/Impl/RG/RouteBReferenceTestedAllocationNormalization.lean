-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTestedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAddress

/-! # Source factorial cancellation on the tested BBF allocation fibre -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The full source factorial in the tested scalar cancels on each
allocation. The remaining factorials count ordered source slots at
each vertex and are independent of the absolute source edges. -/
theorem packet9RouteB_testedAllocation_fibre_normalized
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {m r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin m → Fin (r + 1))
    (test : (Fin m → CoefficientRgEdge) → ℂ) :
    let I := Σ e : Fin m → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let root (u : I) : Σ k : ℕ, SourceRGVacuumColorDatum (k + 1) × (Fin m → Fin (k + 1)) :=
      ⟨u.2.1, u.2.2.1, u.2.2.2.1 ∘ Fin.cast List.length_ofFn.symm⟩
    let N := (((r+1).factorial : ℂ)⁻¹ * ∏ i,
      ((Fintype.card {l : Fin m // owner l = i}).factorial : ℂ))
    let tested (u : I) := ((m.factorial : ℂ) * test u.1) *
      bulkVacuumBBFRow G U (List.ofFn u.1) u.2
    (∀ e : Fin m → CoefficientRgEdge,
      Summable (fun u => ‖bulkVacuumBBFRow G U (List.ofFn e) u‖)) →
    Summable (fun u => ‖tested u‖) →
    (∑' u : {u // root u = ⟨r,d,owner⟩}, tested u.val) =
      N * ∑' e : Fin m → CoefficientRgEdge, test e *
        sourceRGVacuumContraction G (r+1) d
          (fun i => U (subword (List.ofFn e) (owner ∘ Fin.cast List.length_ofFn) i)) := by
  classical
  intro I root N tested hRow hTest
  rw [packet9RouteB_testedAllocation_fibre_eq G U d owner
    (fun e => (m.factorial : ℂ) * test e) hRow hTest, ← tsum_mul_left]
  apply tsum_congr
  intro e
  let a := owner ∘ Fin.cast (List.length_ofFn (f := e))
  have hLen (i : Fin (r+1)) :
      (subword (List.ofFn e) a i).length = Fintype.card {l : Fin m // owner l = i} := by
    let E : {l : Fin (List.ofFn e).length // a l = i} ≃ {l : Fin m // owner l = i} :=
      (finCongr (List.length_ofFn (f := e))).subtypeEquiv (fun _ => Iff.rfl)
    simpa only [Fintype.card_fin] using
      Fintype.card_congr ((item5SubwordSlotEquiv (List.ofFn e) a i).trans E)
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  dsimp only
  change ((m.factorial : ℂ) * test e) *
      ((((r+1).factorial : ℂ)⁻¹ * ((List.ofFn e).length.factorial : ℂ)⁻¹ *
          ∏ i, ((subword (List.ofFn e) a i).length.factorial : ℂ)) *
        sourceRGVacuumContraction G (r+1) d (fun i => U (subword (List.ofFn e) a i))) = _
  simp only [List.length_ofFn, hLen]
  unfold N
  field_simp <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
