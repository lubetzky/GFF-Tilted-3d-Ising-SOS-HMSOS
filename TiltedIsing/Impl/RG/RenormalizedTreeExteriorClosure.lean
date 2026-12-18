-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeAntisymmetry
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimateJets
import Mathlib.Tactic

/-!
# Taylor insertion transport for exterior coefficients

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The first-order quartic insertion also
applies to repeated-label sectors: exterior projection has already killed
the diagonal. All identities precede the absolute spatial sums.
-/

public section
open Classical MeasureTheory
open scoped ContDiff BigOperators
namespace TiltedIsing.Impl.RG

/-- Every exterior quartic remainder is one directional insertion,
including arithmetic resonances and repeated-label sectors. -/
theorem renormalizedExteriorQuarticRemainder_eq_insertion_integral
    (α : Fin 4 → Fin 4) (F : RenormalizedTest 4) (hF : ContDiff ℝ ∞ F)
    (x : RenormalizedPositions 4) :
    renormalizedTestRemainder 4 α (renormalizedExteriorTest α F) x =
      ∫ t in (0 : ℝ)..1, renormalizedDirectionalInsertions (renormalizedExteriorTest α F)
        [x - renormalizedCollapsed x] (renormalizedTaylorPath x t) := by
  rw [renormalizedExteriorTest_quartic_remainder]
  have h := renormalizedQuarticRemainder_eq_insertion_integral
    (id : Fin 4 → Fin 4) Function.injective_id (renormalizedExteriorTest α F)
    (renormalizedExteriorTest_contDiff α F hF) x
  simpa only [renormalizedTestRemainder, renormalizedTestLocalization,
    Function.injective_id, ite_true] using h

/-- Integral representative of the ordered exterior R. The quartic
branch always has one insertion; it has no repeated-label exception.
Quadratic cross-flavor exclusion belongs to the physical carrier. -/
@[expose] noncomputable def renormalizedExteriorRemainderIntegral :
    (n : ℕ) → (Fin n → Fin 4) → RenormalizedTest n → RenormalizedTest n
  | 4, α, F => fun x => ∫ t in (0 : ℝ)..1,
      renormalizedDirectionalInsertions (renormalizedExteriorTest α F)
        [x - renormalizedCollapsed x] (renormalizedTaylorPath x t)
  | n, α, F => renormalizedTestRemainderIntegral n α (renormalizedExteriorTest α F)

/-- Exact conversion in every degree, before any sum/integral interchange.
The fields and their occurrence labels are kept on the same carrier. -/
theorem renormalizedExteriorRemainder_eq_integral
    (n : ℕ) (α : Fin n → Fin 4) (F : RenormalizedTest n) (hF : ContDiff ℝ ∞ F) :
    renormalizedTestRemainder n α (renormalizedExteriorTest α F) =
      renormalizedExteriorRemainderIntegral n α F := by
  by_cases hn : n = 4
  · subst n
    funext x
    exact renormalizedExteriorQuarticRemainder_eq_insertion_integral α F hF x
  · have he : renormalizedExteriorRemainderIntegral n α F =
        renormalizedTestRemainderIntegral n α (renormalizedExteriorTest α F) := by
      rcases n with (_ | (_ | (_ | (_ | (_ | n))))) <;>
        simp_all [renormalizedExteriorRemainderIntegral]
    rw [he]
    exact renormalizedTestRemainder_eq_integral n α (renormalizedExteriorTest α F)
      (renormalizedExteriorTest_contDiff α F hF)

/-- The actual ordered child fold admits the exterior insertion formula.
Smoothness is required only on the actual remaining-child slices; the
existing weighted series closure can supply it from joint raw envelopes. -/
theorem renormalizedTensorEvaluation_exteriorRemainders_eq_integrals {s : ℕ}
    (degree : Fin s → ℕ) (α : (i : Fin s) → Fin (degree i) → Fin 4)
    {Y : Fin s → Type*} (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (hF : RenormalizedTensorSmoothTails degree
      (fun i test => ∑' y, K i y *
        renormalizedTestRemainder (degree i) (α i) (renormalizedExteriorTest (α i) test)
          (position i y)) F (List.finRange s)) :
    renormalizedTensorEvaluation degree
      (fun i test => ∑' y, K i y *
        renormalizedTestRemainder (degree i) (α i) (renormalizedExteriorTest (α i) test)
          (position i y)) F =
      renormalizedTensorEvaluation degree
        (fun i test => ∑' y, K i y *
          renormalizedExteriorRemainderIntegral (degree i) (α i) test (position i y)) F := by
  unfold renormalizedTensorEvaluation
  have he := renormalizedTensor_fold_eq_of_smoothChildIdentity degree
    (fun i test => ∑' y, K i y *
      renormalizedTestRemainder (degree i) (α i) (renormalizedExteriorTest (α i) test)
        (position i y))
    (fun i test => ∑' y, K i y *
      renormalizedExteriorRemainderIntegral (degree i) (α i) test (position i y))
    (fun i test ht => by rw [renormalizedExteriorRemainder_eq_integral _ _ _ ht])
    F (List.finRange s) hF
  rw [he]

end TiltedIsing.Impl.RG
