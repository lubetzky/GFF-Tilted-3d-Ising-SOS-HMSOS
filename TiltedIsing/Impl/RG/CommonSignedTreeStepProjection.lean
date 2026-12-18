-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStepLattice
public import TiltedIsing.Impl.RG.InfraredLocalizationOperator
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation

/-! # Taylor and sine localization of anchored output symbols -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Both projections have the same zeroth and first jets at the origin. -/
@[expose] noncomputable def Loc.momentum (loc : Loc) (q : ℝ × ℝ) : ℝ × ℝ :=
  match loc with
  | .taylor => q
  | .sine => (Real.sin q.1, Real.sin q.2)

/-- The subtraction variable vanishes at the origin. -/
theorem Loc.momentum_zero (loc : Loc) : loc.momentum 0 = 0 := by
  cases loc <;> simp [Loc.momentum]

/-- The subtraction variable has identity derivative at the origin. -/
theorem Loc.hasFDerivAt_momentum (loc : Loc) :
    HasFDerivAt loc.momentum (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  cases loc with
  | taylor => exact hasFDerivAt_id _
  | sine =>
    have h₁ : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
      simpa only [show (0 : ℝ × ℝ).1 = 0 from rfl, Real.cos_zero, one_smul] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).sin
    have h₂ : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
      simpa only [show (0 : ℝ × ℝ).2 = 0 from rfl, Real.cos_zero, one_smul] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).sin
    have he : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      exact ContinuousLinearMap.ext fun _ => rfl
    rw [← he]
    exact h₁.prodMk h₂

/-- Both legs of a same-flavor source-free bilinear have the same
quasi-momentum. Their opposite color signs enforce conservation. -/
@[expose] def quadraticMomentum (q : ℝ × ℝ) : Fin 2 → ℝ × ℝ :=
  fun _ => q

/-- Taylor or sine projection of the actual ordered symbol in one
allowed quadratic order. -/
@[expose] noncomputable def Loc.quadratic (loc : Loc) (W : (ℝ × ℝ) → ℂ)
    (q : ℝ × ℝ) : ℂ :=
  W 0 + fderiv ℝ W 0 (loc.momentum q)

/-- The projected symbol retains the constant. -/
theorem Loc.quadratic_zero (loc : Loc) (W : (ℝ × ℝ) → ℂ) :
    loc.quadratic W 0 = W 0 := by
  simp [Loc.quadratic, loc.momentum_zero]

/-- The projected symbol retains the first jet. -/
theorem Loc.hasFDerivAt_quadratic (loc : Loc) (W : (ℝ × ℝ) → ℂ) :
    HasFDerivAt (loc.quadratic W) (fderiv ℝ W 0) 0 := by
  have h := ((fderiv ℝ W 0).hasFDerivAt.comp 0 loc.hasFDerivAt_momentum).const_add (W 0)
  rw [ContinuousLinearMap.comp_id] at h
  change HasFDerivAt (fun q : ℝ × ℝ => W 0 + fderiv ℝ W 0 (loc.momentum q))
    (fderiv ℝ W 0) 0
  exact h

/-- Reprojecting a quadratic symbol is the identity on the projected range. -/
theorem Loc.quadratic_idempotent (loc : Loc) (W : (ℝ × ℝ) → ℂ) :
    loc.quadratic (loc.quadratic W) = loc.quadratic W := by
  funext q
  rw [Loc.quadratic, Loc.quadratic_zero, (loc.hasFDerivAt_quadratic W).fderiv]
  rfl

/-- Apply the common Fourier projection to one field and source degree.
The source labels are held fixed when evaluating the field symbol.
At (2,1) that symbol is in momenta relative to the source anchor, which
can carry the difference of two distinct Fermi momenta. -/
@[expose] noncomputable def Loc.project (loc : Loc) :
    (n m : ℕ) → (Fin n → Fin 4) → ((Fin n → ℝ × ℝ) → ℂ) → (Fin n → ℝ × ℝ) → ℂ
  | 2, 0, α, W, q => if InfraredQuadraticLabels α then
        loc.quadratic (W ∘ quadraticMomentum) (q 1) else 0
  | 4, 0, α, W, _ => if Function.Injective α then W 0 else 0
  | 2, 1, α, W, _ => if (α 0).val % 2 ≠ (α 1).val % 2 then W 0 else 0
  | _, _, _, _, _ => 0

/-- The sector projection is idempotent, including the sine choice.
For the bilinear, re-evaluation on the conserved momentum slice gives
exactly the projected bilinear in the relative momentum. -/
theorem Loc.project_idempotent (loc : Loc) (n m : ℕ) (α : Fin n → Fin 4)
    (W : (Fin n → ℝ × ℝ) → ℂ) :
    loc.project n m α (loc.project n m α W) = loc.project n m α W := by
  funext q
  rcases n with _ | _ | _ | _ | _ | n
  all_goals rcases m with _ | _ | m
  all_goals simp only [Loc.project]
  · by_cases h : InfraredQuadraticLabels α
    · simp only [h, ite_true]
      have hW : loc.project 2 0 α W ∘ quadraticMomentum =
          loc.quadratic (W ∘ quadraticMomentum) := by
        funext u
        simp [Function.comp_apply, Loc.project, quadraticMomentum, h]
      rw [hW, loc.quadratic_idempotent]
    · simp [h]
  · by_cases h : (α 0).val % 2 ≠ (α 1).val % 2 <;> simp [h]
  · by_cases h : Function.Injective α <;> simp [h]

/-- The zero-momentum source projection retains every black-white
flavor pair, including the off-diagonal source channels. -/
theorem Loc.project_source_bilinear (loc : Loc) (α : Fin 2 → Fin 4)
    (hα : (α 0).val % 2 ≠ (α 1).val % 2)
    (W : (Fin 2 → ℝ × ℝ) → ℂ) (q : Fin 2 → ℝ × ℝ) :
    loc.project 2 1 α W q = W 0 := by
  simp [Loc.project, hα]

/-- The prescribed-history remainder subtracts the projection of the
unprescribed output. -/
@[expose] noncomputable def Loc.remainder (loc : Loc) {n m : ℕ}
    (α : Fin n → Fin 4) (W : (Fin n → ℝ × ℝ) → ℂ) (q : Fin n → ℝ × ℝ) : ℂ :=
  W q - loc.project n m α W q

/-- Finite source-free Fourier output in the same anchors and derivative
conventions as `JetKernel.symbol`. The connected scalar is read separately. -/
@[expose] noncomputable def LatticeOutput.symbol (U : LatticeOutput)
    (window : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) :
    (n : ℕ) → (Fin n → Fin 4) → (Fin n → ℝ × ℝ) → ℂ
  | 0, _, _ => 0
  | k + 1, α, q => ∑ m : Fin (k + 1) → JetMultiIndex,
      (∑ x ∈ window k, U.fields (k + 1) (fun i => (α i, m i)) x.val *
        jetSymbolPhase α q x.val) * jetWordMultiplier α m q

/-- Read the signed relative kinetic coefficient at the plus-flavor
kinetic test. The chart fixes the nonzero slope of the unit jet. -/
@[expose] noncomputable def outputKinetic
    (W : (n : ℕ) → (Fin n → Fin 4) → (Fin n → ℝ × ℝ) → ℂ)
    (slopeUnit : ℂ) : ℂ :=
  fderiv ℝ (W 2 (jetQuadraticLabels 0) ∘ quadraticMomentum) 0 (1, 0) / slopeUnit

/-- Finite full-output-slope readout of the quartic increment. The quartic
and kinetic readouts use the same unprescribed output symbol family.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
@[expose] noncomputable def outputQuarticIncrement
    (W : (n : ℕ) → (Fin n → Fin 4) → (Fin n → ℝ × ℝ) → ℂ)
    (slopeUnit lambdaIn : ℂ) : ℂ :=
  quarticIncrement (W 4 id 0) (outputKinetic W slopeUnit) lambdaIn

/-- Finite full-output-slope readout that appends the generated signed kinetic
coefficient to the history for the next shell.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
@[expose] noncomputable def generatedHistoryNext {j : ℕ}
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) (locals : JetFlowLocalVector)
    (W : (n : ℕ) → (Fin n → Fin 4) → (Fin n → ℝ × ℝ) → ℂ) (slopeUnit : ℂ) :
    ConditionalRenormalizedTreesHistoryCoordinates (j + 1) :=
  Fin.snoc h (locals, outputKinetic W slopeUnit)

/-- The last normalization increment on the generated history is the
one read from the previous unprescribed output. -/
theorem generatedHistoryNext_last {j : ℕ}
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) (locals : JetFlowLocalVector)
    (W : (n : ℕ) → (Fin n → Fin 4) → (Fin n → ℝ × ℝ) → ℂ) (slopeUnit : ℂ) :
    (generatedHistoryNext h locals W slopeUnit (Fin.last (j + 1))).2 =
      outputKinetic W slopeUnit := by
  simp only [generatedHistoryNext, Fin.snoc_last]

end TiltedIsing.Impl.RG.Packet3

