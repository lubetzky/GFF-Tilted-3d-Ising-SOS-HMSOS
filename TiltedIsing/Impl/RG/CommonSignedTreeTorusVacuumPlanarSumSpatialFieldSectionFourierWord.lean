-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionFourier
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Fourier substitution on one ordered field word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The emitted generators expand in their original slot order. The
product of one-leg phases is the word phase, and the product of the
jet factors is the original word multiplier before any projection. -/
theorem vacuumPlanarSpatial_gridEmit_word_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    {m k : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (a : Fin k → JetLeg × V) :
    let Γ := torusFirstStepModePeriodLattice T
    let α (i : Fin k) := (a i).1.1
    let d (i : Fin k) := (a i).1.2
    let x (i : Fin k) := (a i).2.val
    let q (χ : Fin k → AddChar (Pt ⧸ Γ) ℂ) (i : Fin k) :=
      finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (infraredLabelFlavor (α i),χ i)
    ExteriorAlgebra.map (vacuumPlanarSpatial_gridEmit G O V ix)
      (ExteriorAlgebra.ιMulti ℂ k (vacuumPlanarSpatial_jetGenerator ix ∘ a)) =
      ∑ χ : Fin k → AddChar (Pt ⧸ Γ) ℂ,
        (jetSymbolPhase α (q χ) x * jetWordMultiplier α d (q χ)) •
          ExteriorAlgebra.ιMulti ℂ k (fun i => finiteVolumeBBFGridField Γ G.grid (α i) (χ i))
    := by
  classical
  intro Γ α d x q
  let q₁ (i : Fin k) (χ : AddChar (Pt ⧸ Γ) ℂ) :=
    finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (infraredLabelFlavor (α i),χ)
  let phase (i : Fin k) (χ : AddChar (Pt ⧸ Γ) ℂ) :=
    Complex.exp (Complex.I * ((jetLabelSign (α i) *
      momentumPairing (q₁ i χ) (rgIntegerDisplacement (x i)) : ℝ) : ℂ))
  let mult (i : Fin k) (χ : AddChar (Pt ⧸ Γ) ℂ) := jetLegMultiplier (α i) (d i) (q₁ i χ)
  let ψ (i : Fin k) (χ : AddChar (Pt ⧸ Γ) ℂ) := finiteVolumeBBFGridField Γ G.grid (α i) χ
  have hgen (i : Fin k) :
      vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix (a i)) =
        ∑ χ, (mult i χ * phase i χ) • ψ i χ :=
    vacuumPlanarSpatial_gridEmit_jetGenerator_eq_fourier G O V ix (a i)
  rw [ExteriorAlgebra.map_apply_ιMulti]
  change ExteriorAlgebra.ιMulti ℂ k (fun i =>
    vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix (a i))) = _
  simp_rw [hgen]
  rw [show ExteriorAlgebra.ιMulti ℂ k (fun i => ∑ χ, (mult i χ * phase i χ) • ψ i χ) =
      ∑ χ : Fin k → AddChar (Pt ⧸ Γ) ℂ,
        ExteriorAlgebra.ιMulti ℂ k (fun i => (mult i (χ i) * phase i (χ i)) • ψ i (χ i)) from
    (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap.map_sum _]
  apply Finset.sum_congr rfl
  intro χ _
  have hPhase : (∏ i, phase i (χ i)) = jetSymbolPhase α (q χ) x := by
    simp only [phase, jetSymbolPhase, q, q₁, ← Complex.exp_sum, ← Finset.mul_sum,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have hMultiplier : (∏ i, mult i (χ i)) = jetWordMultiplier α d (q χ) := rfl
  calc
    _ = (∏ i, mult i (χ i) * phase i (χ i)) •
        ExteriorAlgebra.ιMulti ℂ k (fun i => ψ i (χ i)) :=
      (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap.map_smul_univ
        (fun i => mult i (χ i) * phase i (χ i)) (fun i => ψ i (χ i))
    _ = _ := congrArg (fun z : ℂ => z • ExteriorAlgebra.ιMulti ℂ k (fun i => ψ i (χ i))) (by
      rw [Finset.prod_mul_distrib, hMultiplier, hPhase, mul_comm])

end TiltedIsing.Impl.RG.Packet3

