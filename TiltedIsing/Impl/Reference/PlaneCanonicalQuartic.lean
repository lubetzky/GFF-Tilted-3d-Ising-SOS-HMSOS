-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneQuarticLocalSum
public import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import all TiltedIsing.Impl.Reference.PlanePureQuarticSymbol
import all TiltedIsing.Impl.Reference.PlaneQuarticLocalSum
import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-! # Signed quartic contact of a canonical plane expansion -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem planeQuarticLabelTerm_eq_contact (D : AdaptedInfraredCutoffData)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (trim : NativePositionTrim f 0 dirs) :
    planeLabelTerm D (fun _ : Unit => f) (fun _ => β) (fun _ => dirs) (fun _ => U)
      4 () id (fun _ => 0) =
      nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP β 1 U
        (.inr nativePositionLocalQuarticColors) := by
  classical
  by_cases hf : f = 4
  · subst f
    rw [nativePositionContactAmplitude_canonical_quartic]
    obtain ⟨τ, hτ, hcol⟩ := quarticColourOrder D
    have hcontact : nativePositionTrimFirstContact nativePositionTrimGeometryP (.inl 0) U =
        U Set.univ := rfl
    unfold planeLabelTerm
    simp only [dite_true, Fin.cast_refl, id_eq, planeColourLeaf]
    simp_rw [planeLatticeLeaf_at_zero]
    rw [hcontact]
    by_cases hd : ordinaryJetOrder dirs = 0
    · simp only [hd, ite_true, inv_one, one_pow, one_mul, nativePositionQuarticContactSign]
      rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hm : (∀ i, planeColourOfLabel D (τ (π i)) = β i) ↔
          β = nativePositionLocalQuarticColors ∘ π := by
        simp only [hcol]
        exact ⟨fun h => funext fun i => (h i).symm, fun h i => (congrFun h i).symm⟩
      simp [Equiv.coe_mulLeft, hm, hτ, apply_ite (fun x : ℂ => x * U Set.univ)]
    · simp [hd]
  · have hDegree : nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) = 4 := rfl
    have hne : f ≠ nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) :=
      fun h => hf (h.trans hDegree)
    simp only [planeLabelTerm, nativePositionContactAmplitude, dite_eq_right hf, dite_eq_right hne]

/-- The untrimmed signed plane quartic series reads the canonical local
quartic before outgoing normalization, in the original chart units. -/
theorem planeQuarticContact_hasSum_of_symbolInv
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (trim : ∀ l, NativePositionTrim (deg l) 0 (dirs l))
    (K : JetKernel D.shell.p) (j : ℕ) (s : ℝ)
    (hInv : PlaneLeafSymbolInv D deg col dirs U j
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) K) :
    HasSum (fun l => ((packet7C3Parameters D).sqrtDisc : ℂ)^2 *
      nativePositionContactAmplitude (m := 0) (trim l) nativePositionTrimGeometryP
        (col l) 1 (U l) (.inr nativePositionLocalQuarticColors))
      (K.localReadout s).quartic := by
  have hcons : ∑ i, infraredPhysicalMomenta D.shell.p (id : Fin 4 → Fin 4) (fun _ => 0) i =
      0 := by
    simp [infraredPhysicalMomenta, infraredSignedMomentum, infraredLabelFlavor, Fin.sum_univ_four]
  have h := planeLabelLoc_quartic_hasSum_of_symbolInv D deg col dirs U K j s
    (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) hInv id (fun _ => 0) hcons
  rw [JetKernel.localize_quartic_symbol] at h
  refine h.congr_fun fun l => ?_
  rw [planeLabelLoc_quartic_eq_zeroMomentum, packet7C3SeedPhysicalFactor_four,
    ← (packet7C3Parameters D).sqrtDisc_sq, Complex.ofReal_pow]
  exact congrArg (fun a : ℂ => _ * a) (planeQuarticLabelTerm_eq_contact D (col l) (dirs l) (U l) (trim l)).symm

end TiltedIsing.Impl.Reference.Packet7R1
