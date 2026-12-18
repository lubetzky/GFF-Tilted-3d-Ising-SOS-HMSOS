-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionFourierWord
import Mathlib.Tactic

/-! # The finite Fourier source sum at one complete exterior degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem fieldFourierCoord_sum {D S : Type*} [Fintype D] [Fintype S]
    (f : D → S → ℂ) (p : S → ℂ) (m : D → ℂ) (c w : ℂ) :
    (∑ j, ∑ y, (c * f j y) * ((p y * m j) * w)) =
      (c * ∑ j, (∑ y, f j y * p y) * m j) * w := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem fieldFourierCoord_reindex
    {ι L D S X : Type*} [DecidableEq ι] [Fintype ι] [Fintype L] [Fintype D] [Fintype S] [Fintype X]
    (u : (ι → L) → (ι → D) → (ι → S) → ℂ)
    (phase : (ι → L × X) → (ι → S) → ℂ)
    (multiplier : (ι → L × X) → (ι → D) → ℂ)
    (word : (ι → L × X) → ℂ) (c : ℂ) :
    let b (a : ι → (L × D) × S) (χ : ι → X) := fun i => ((a i).1.1,χ i)
    (∑ a : ι → (L × D) × S, ∑ χ : ι → X,
      (c * u (fun i => (a i).1.1) (fun i => (a i).1.2) (fun i => (a i).2)) *
        ((phase (b a χ) (fun i => (a i).2) * multiplier (b a χ) (fun i => (a i).1.2)) *
          word (b a χ))) =
    ∑ f : ι → L × X,
      (c * ∑ j : ι → D, (∑ y : ι → S, u (Prod.fst ∘ f) j y * phase f y) * multiplier f j)
        * word f := by
  intro b
  let E : (ι → (L × D) × S) × (ι → X) ≃ (ι → L × X) × ((ι → D) × (ι → S)) :=
    ⟨fun (a,χ) => (b a χ,(fun i => (a i).1.2),fun i => (a i).2),
      fun (f,j,y) => (fun i => (((f i).1,j i),y i),fun i => (f i).2),
      fun _ => rfl,fun _ => rfl⟩
  let term (t : (ι → L × X) × ((ι → D) × (ι → S))) :=
    (c * u (Prod.fst ∘ t.1) t.2.1 t.2.2) *
      ((phase t.1 t.2.2 * multiplier t.1 t.2.1) * word t.1)
  calc
    _ = ∑ t, term (E t) := (Fintype.sum_prod_type _).symm
    _ = ∑ t, term t := Equiv.sum_comp E term
    _ = ∑ f : ι → L × X, ∑ j : ι → D, ∑ y : ι → S, term (f,j,y) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    _ = _ := Finset.sum_congr rfl (fun f _ =>
      fieldFourierCoord_sum (u (Prod.fst ∘ f)) (phase f) (multiplier f) c (word f))

/-- Summing the ordered section words in one degree reads the same
projected coordinate as the finite grid sum over modes, jets and positions. -/
theorem vacuumPlanarSpatial_gridEmit_degree_coord_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    {m k : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (P : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes)
    (I : Finset (Fin (2*G.modes))) (U : Raw) :
    let Γ := torusFirstStepModePeriodLattice T
    let M := Fin 4 × AddChar (Pt ⧸ Γ) ℂ
    let q (b : M) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (infraredLabelFlavor b.1,b.2)
    let ψ (b : M) := finiteVolumeBBFGridField Γ G.grid b.1 b.2
    let C := ((monomialBasis G.modes).coord I).comp (ExteriorAlgebra.map P).toLinearMap
    (∑ a : Fin k → JetLeg × V,
      ((k.factorial : ℂ)⁻¹ * U k (fun i => (a i).1) (fun i => (a i).2.val)) *
        C (ExteriorAlgebra.map (vacuumPlanarSpatial_gridEmit G O V ix)
          (ExteriorAlgebra.ιMulti ℂ k (fun i => vacuumPlanarSpatial_jetGenerator ix (a i))))) =
    ∑ b : Fin k → M,
      ((k.factorial : ℂ)⁻¹ * ∑ d : Fin k → JetMultiIndex,
        (∑ x : Fin k → V, U k (fun i => ((b i).1,d i)) (Subtype.val ∘ x) *
          jetSymbolPhase (Prod.fst ∘ b) (q ∘ b) (Subtype.val ∘ x)) *
          jetWordMultiplier (Prod.fst ∘ b) d (q ∘ b)) *
        C (ExteriorAlgebra.ιMulti ℂ k (ψ ∘ b)) := by
  classical
  intro Γ M q ψ C
  let D := Fin k → JetMultiIndex
  let S := Fin k → V
  let Y := Fin k → M
  let phase (f : Y) (y : S) := jetSymbolPhase (Prod.fst ∘ f) (q ∘ f) (Subtype.val ∘ y)
  let multiplier (f : Y) (j : D) := jetWordMultiplier (Prod.fst ∘ f) j (q ∘ f)
  let coeff (a : Fin k → Fin 4) (j : D) (y : S) :=
    U k (fun i => (a i,j i)) (Subtype.val ∘ y)
  let word (f : Y) := C (ExteriorAlgebra.ιMulti ℂ k (ψ ∘ f))
  have hE := fieldFourierCoord_reindex coeff phase multiplier word ((k.factorial : ℂ)⁻¹)
  refine Eq.trans ?_ hE
  apply Finset.sum_congr rfl
  intro a _
  change ((k.factorial : ℂ)⁻¹ * U k (fun i => (a i).1) (fun i => (a i).2.val)) *
    C (ExteriorAlgebra.map (vacuumPlanarSpatial_gridEmit G O V ix)
      (ExteriorAlgebra.ιMulti ℂ k (vacuumPlanarSpatial_jetGenerator ix ∘ a))) = _
  rw [vacuumPlanarSpatial_gridEmit_word_eq_fourier G O V ix a, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [map_smul, smul_eq_mul]
  rfl

end TiltedIsing.Impl.RG.Packet3

