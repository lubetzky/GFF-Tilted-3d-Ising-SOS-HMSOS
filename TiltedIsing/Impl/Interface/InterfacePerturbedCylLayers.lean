-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylAxisFamily
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylHistorySum

/-! # The two lower stages as layers

A lower history over the cylinder of `P` is an outer layer (the outer family and the intermediate
surface it patches) together with an inner layer over that intermediate surface, exactly as in the
physical `SosOuterHistoryLayer`, `SosInnerHistoryLayer` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], the
successive sum over `𝓗`, then `𝓢`). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (φ : Cube → Bool)

/-- The outer layer of a lower history. -/
structure CylOuterLayer where
  outerDefects : Finset (CylAxisDefect P 0 φ)
  outerSupportsNonempty : ∀ d ∈ outerDefects, d.support.Nonempty
  outerSeparated : CylAxisDefectFamilySeparated outerDefects
  intermediate : Cube → Bool
  intermediatePeriodic : CylSurface P intermediate
  intermediateHmsos : IsHMSOSSurface intermediate
  intermediateIsPatch : intermediate =
    combineCylAxisDefectFamily P 0 φ outerDefects outerSeparated
  outerTetris : tetris 0 intermediate = φ ∨ intermediate = φ

variable {P φ} {hφ : IsMonotoneSurface φ}

/-- The inner layer of a lower history over its outer layer. -/
structure CylInnerLayer (O : CylOuterLayer P φ) where
  innerDefects : Finset (CylAxisDefect P 1 O.intermediate)
  innerSupportsNonempty : ∀ d ∈ innerDefects, d.support.Nonempty
  innerSeparated : CylAxisDefectFamilySeparated innerDefects
  finalSurface : Cube → Bool
  finalPeriodic : CylSurface P finalSurface
  finalSos : IsSosInputSurface finalSurface
  finalIsPatch : finalSurface =
    combineCylAxisDefectFamily P 1 O.intermediate innerDefects innerSeparated
  innerTetris : tetris 1 finalSurface = O.intermediate ∨ finalSurface = O.intermediate

def CylTwoStepHistory.outerLayer (h : CylTwoStepHistory P φ hφ) : CylOuterLayer P φ :=
  ⟨h.outerDefects, h.outerSupportsNonempty, h.outerSeparated, h.intermediate,
    h.intermediatePeriodic, h.intermediateHmsos, h.intermediateIsPatch, h.outerTetris⟩

def CylTwoStepHistory.innerLayer (h : CylTwoStepHistory P φ hφ) : CylInnerLayer h.outerLayer :=
  ⟨h.innerDefects, h.innerSupportsNonempty, h.innerSeparated, h.finalSurface, h.finalPeriodic,
    h.finalSos, h.finalIsPatch, h.innerTetris⟩

def CylInnerLayer.toHistory (hφ : IsMonotoneSurface φ) {O : CylOuterLayer P φ}
    (I : CylInnerLayer O) : CylTwoStepHistory P φ hφ :=
  ⟨O.outerDefects, O.outerSupportsNonempty, O.outerSeparated, O.intermediate,
    O.intermediatePeriodic, O.intermediateHmsos, O.intermediateIsPatch, O.outerTetris,
    I.innerDefects, I.innerSupportsNonempty, I.innerSeparated, I.finalSurface, I.finalPeriodic,
    I.finalSos, I.finalIsPatch, I.innerTetris⟩

/-- A lower history is an outer layer with an inner layer over it. -/
def cylTwoStepHistoryEquiv (P : Λ →+ Cube) (φ : Cube → Bool) (hφ : IsMonotoneSurface φ) :
    CylTwoStepHistory P φ hφ ≃ Σ O : CylOuterLayer P φ, CylInnerLayer O where
  toFun h := ⟨h.outerLayer, h.innerLayer⟩
  invFun p := p.2.toHistory hφ
  left_inv h := by cases h; rfl
  right_inv p := by
    rcases p with ⟨O, I⟩
    cases O
    cases I
    rfl

theorem CylInnerLayer.toHistory_intermediate (hφ : IsMonotoneSurface φ) {O : CylOuterLayer P φ} (I : CylInnerLayer O) :
    (I.toHistory hφ).intermediate = O.intermediate := rfl

theorem CylInnerLayer.toHistory_finalSurface (hφ : IsMonotoneSurface φ) {O : CylOuterLayer P φ} (I : CylInnerLayer O) :
    (I.toHistory hφ).finalSurface = I.finalSurface := rfl

/-- The excess of a lower history splits into the outer and the inner drop. -/
theorem CylInnerLayer.excess_eq (hφ : IsMonotoneSurface φ) {O : CylOuterLayer P φ} (I : CylInnerLayer O) :
    (I.toHistory hφ).excess = ((cylEnergy P O.intermediate : ℝ) - cylEnergy P φ) +
      ((cylEnergy P I.finalSurface : ℝ) - cylEnergy P O.intermediate) := rfl

end
end TiltedIsing.Impl.Interface
end
