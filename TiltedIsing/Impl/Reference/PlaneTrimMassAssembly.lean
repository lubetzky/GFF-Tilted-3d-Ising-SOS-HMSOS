-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.Reference.PlaneTrimMassSummability
import Mathlib.Tactic

/-! # Assemble a plane trim from the trimmed family size data -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

variable (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
  (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 0 (dirs ℓ)) (ζ : ℂ)

/-- The trim identity and the local-term summability follow once the trimmed labels have their
plane size data.  In applications that size data is obtained from the incoming plane mass and the
trimmed-mass estimate. -/
theorem planeLabelTrim_hasSum_of_sizeData
    (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0) (hζ : ζ ≠ 0)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ) ∨ U ℓ = 0)
    [hfin : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hmom : ∀ ℓ, ∀ l l' : Fin (deg ℓ) ⊕ Fin 0,
      Integrable (fun x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2)
        (U ℓ).variation)
    {S : ℂ} (hS : HasSum (fun ℓ => planeLabelTerm D deg col dirs U N ℓ β p) S)
    (R : ℝ) (hR : 0 ≤ R)
    (hsize : PlaneLabelSizeData D (fun x : TrimLabel deg dirs trim => deg x.1)
      (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) R)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R) :
    Summable (fun ℓ => planeLabelLoc D deg col dirs U N ℓ β p) ∧
      HasSum (fun x : TrimLabel deg dirs trim =>
        planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
          (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p)
        (ζ⁻¹ ^ (N / 2) * (S - ∑' ℓ, planeLabelLoc D deg col dirs U N ℓ β p)) := by
  have htrim : Summable (fun x : TrimLabel deg dirs trim =>
      planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p) :=
    planeLabelTerm_summable_of_sizeData D
      (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
      (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) R hR hsize N β p hp
  exact planeLabelTrim_hasSum D deg col dirs U trim ζ N β p hcons hζ hneut hmom hS htrim

end TiltedIsing.Impl.Reference.Packet7R1

