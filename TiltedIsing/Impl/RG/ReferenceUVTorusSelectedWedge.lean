-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelectedLogAssembly
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import Mathlib.Tactic

/-! # Retained exterior words in the restored coefficient readout

A selected logarithmic density is a scalar spatial coefficient
times a single exterior word of the surviving probes. The
independent reference probes read the scalar with coefficient one.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem coord_blackWedge (f : ℕ) :
    (monomialBasis f).coord
        (Finset.univ.image (fun i : Fin f => i.castLE (by omega)))
      (ExteriorAlgebra.ιMulti ℂ f blackVector) = 1 := by
  let e : Fin f ↪o Fin (2*f) := OrderEmbedding.ofStrictMono
    (fun i : Fin f => i.castLE (by omega)) (fun _ _ h => h)
  let u : Finset (Fin (2*f)) := Finset.univ.image e
  have hu : u.card = f := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have he : u.orderEmbOfFin hu = e :=
    (Finset.orderEmbOfFin_unique' hu (fun i => Finset.mem_image_of_mem e (Finset.mem_univ i))).symm
  have hm : monomialBasis f u = ExteriorAlgebra.ιMulti ℂ f blackVector := by
    change (Pi.basisFun ℂ (Fin (2*f))).ExteriorAlgebra u = _
    rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*f))) hu,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change ExteriorAlgebra.ιMulti ℂ f (⇑(Pi.basisFun ℂ (Fin (2*f))) ∘ ⇑(u.orderEmbOfFin hu)) = _
    rw [he]
    congr 1
    funext i
    rw [Function.comp_apply, Pi.basisFun_apply]
    rfl
  change (monomialBasis f).coord u (ExteriorAlgebra.ιMulti ℂ f blackVector) = 1
  rw [← hm]
  simp

private theorem coord_castBlackWedge {t f : ℕ} (h : t = f) :
    (monomialBasis f).coord
        (Finset.univ.image (fun i : Fin f => i.castLE (by omega)))
      (ExteriorAlgebra.ιMulti ℂ t (fun i => blackVector (Fin.cast h i))) = 1 := by
  cases h
  exact coord_blackWedge _

private theorem coord_selectedBlackWedge {r q f : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    (monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 := by
  exact coord_castBlackWedge (Finset.mem_filter.mp s.property).2.2

/-- Changing the retained probes in one tree multiplies its scalar
coefficient by the desired exterior coordinate. This identity holds
also when probes coincide or when there are no retained fermions. -/
theorem referenceUV_bareSelectedMarkedDensity_withProbes
    {r q d : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let B := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    B.markedDensity L hL M h n S H x = A.markedDensity L hL M h n S H x *
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) := by
  intro A B
  have hA := coord_selectedBlackWedge L v χ s j x
  simp only [ReferenceUVSelectedCoefficient.markedDensity, referenceUV_markedDensity, map_smul,
    smul_eq_mul]
  dsimp only at hA
  change _ = _ * (monomialBasis d).coord u _
  rw [show (monomialBasis A.probeSize).coord A.monomial
    (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 from hA, mul_one]
  rfl

/-- The factorization persists after summing the finite connected
expansion, so a shell can use the original scalar measure with
arbitrary finite-carrier exterior probes. -/
theorem referenceUV_bareSelectedLog_withProbes
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let B := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    B.logDensity L hL M h n x = A.logDensity L hL M h n x *
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) := by
  intro A B
  rw [B.logDensity_eq_markedSum, A.logDensity_eq_markedSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun H _ =>
    referenceUV_bareSelectedMarkedDensity_withProbes L hL v χ M h n u E s j S H x

end TiltedIsing.Impl.RG
