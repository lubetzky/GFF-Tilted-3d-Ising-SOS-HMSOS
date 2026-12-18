-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingLabelledPlacement
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingTestTranslation
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior

/-! # Reanchoring the signed matching series on fixed label fibres -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Opposite ends of each matched fast line have cancelling Fermi
momenta. The remaining total is the physical momentum of the retained
fields, which is the quantity used in the reciprocal guard. -/
theorem routeB_routedFieldMatching_totalMomentum
    {q f m : ℕ} (p₀ : Fin 2 → ℝ × ℝ) (σ : Equiv.Perm (Fin q))
    (ω : Fin q → Fin 2) (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) :
    jetWordMomentum p₀ (fun l => (routedSlotLabels σ ω α l, JetMultiIndex.zero)) +
        jetQuasiMomentum α u + ∑ l, η l =
      (∑ l, infraredPhysicalMomenta p₀ α u l) + ∑ l, η l := by
  rw [jetPhysicalMomentum_sum]
  congr 2
  simp only [jetWordMomentum, routedSlotLabels, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [← Equiv.sum_comp σ (fun e => infraredSignedMomentum (jetBlackLabel (ω (σ.symm e)))
    (p₀ (infraredLabelFlavor (jetBlackLabel (ω (σ.symm e))))))]
  simp only [Equiv.symm_apply_apply, ← Finset.sum_add_distrib]
  have hPair (e : Fin q) :
      infraredSignedMomentum (jetBlackLabel (ω e)) (p₀ (infraredLabelFlavor (jetBlackLabel (ω e)))) +
      infraredSignedMomentum (jetWhiteLabel (ω e)) (p₀ (infraredLabelFlavor (jetWhiteLabel (ω e)))) = 0 := by
    generalize ω e = t
    fin_cases t <;> exact add_neg_cancel _
  simp only [hPair, Finset.sum_const_zero, zero_add]

/-- On the reciprocal branch the signed matching sum can move from
the original Fourier pin to the chosen child center. After this shift
the sum is over the independent pinned child words and their centers. -/
theorem routeB_fieldMatching_tsum_eq_rooted_of_reciprocal
    {p₀ : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p₀)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p₀ U)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (root : Fin r) (pivot : (v : Fin r) → Fin (A.words v).length)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (ω : Fin q → Fin 2) (col : Fin m → Fin 3) (first : Fin (q+q+f))
    (hRec : InfraredReciprocalMomentum
      ((∑ l, infraredPhysicalMomenta p₀ α u l) + ∑ l, η l)) :
    let labels := routedSlotLabels σ ω α
    let X (k : Fin (q+q+f)) :=
      {w : {w : Fin (q+q+f) → JetLeg × Pt // (w k).2 = 0} × (Fin m → CoefficientRgEdge) //
        (∀ l, (w.1.val l).1.1 = labels l) ∧ (∀ l, (w.2 l).2 = col l)}
    let row (k : Fin (q+q+f)) (w : X k) :=
      routeBFieldMatchingTestedRow G U A mask owner σ α u η w.val.1.val w.val.2
    let E := routeBFieldMatchingLabelledPlacementEquiv A root pivot owner labels col
    Summable (row first) →
      (∑' w, row first w) = ∑' y, ∑' x,
        let w := E.symm (y,x)
        routeBFieldMatchingTestedRow G U A mask owner σ α u η w.val.1.val w.val.2 := by
  intro labels X row E hSum
  let next := (A.words root).get (pivot root)
  have hNext : HasSum (row next) (∑' w, row first w) :=
    routeB_repinFieldMatching_hasSum_of_reciprocal G hU A mask owner σ α u η labels col
      first next _ ((routeB_routedFieldMatching_totalMomentum p₀ σ ω α u η).symm ▸ hRec) hSum.hasSum
  have hRoot := E.symm.summable_iff.mpr hNext.summable
  have hEq := E.symm.tsum_eq (row next)
  rw [← hNext.tsum_eq, ← hEq]
  exact hRoot.tsum_prod

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
