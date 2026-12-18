-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionGridSource
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionGridSource
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Fourier emission of all positive even degrees at cutoff zero -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- On a section with all its emitted positions present, the corrected
source term agrees with grid emission in each positive even exterior
degree admitted by the section cutoff. -/
theorem vacuumPlanarSpatial_rawPolynomial_coord_eq_gridSource_zero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (cut : ℕ) (U : Raw) (I : Finset (Fin (2*G.modes)))
    (hmin : 2 ≤ I.card) (hEven : Even I.card) (hcut : I.card ≤ cut)
    (hU : ∀ n a (x : Fin n → Pt), (¬ ∀ i, x i ∈ V) → U n a x = 0) :
    let A := movingNativeChart O
    let F := physicalKernelGrid G A
    let P := G.projection (physicalNativeShellChart A) 0
    (monomialBasis G.modes).coord I
      (ExteriorAlgebra.map (P.comp (vacuumPlanarSpatial_gridEmit G O V ix))
        (vacuumPlanarSpatial_rawPolynomial V cut ix U)) =
    (monomialBasis G.modes).coord I (ExteriorAlgebra.map P (F.source 0 U)) := by
  classical
  intro A F P
  let C := ((monomialBasis G.modes).coord I).comp (ExteriorAlgebra.map P).toLinearMap
  let degree := I.card
  let k₀ := degree - 2
  have hk : k₀ + 2 = degree := Nat.sub_add_cancel hmin
  have hi : degree ≤ 2*G.modes := I.card_le_univ.trans_eq (Fintype.card_fin _)
  have hk₀ : k₀ ∈ Finset.range (2*G.modes) := Finset.mem_range.mpr (by omega)
  let J := (Finset.range (cut+1)).filter (fun n => 2 ≤ n ∧ Even n)
  have hmax : degree < cut+1 := by dsimp [degree]; omega
  have hd : degree ∈ J := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmax,hmin,hEven⟩
  let κ : J := ⟨degree,hd⟩
  have hCoordZero (d : ℕ) (z : Fin d → GeneratorSpace G.modes) (hne : degree ≠ d) :
      C (ExteriorAlgebra.ιMulti ℂ d z) = 0 := by
    change (monomialBasis G.modes).coord I (ExteriorAlgebra.map P _) = 0
    rw [ExteriorAlgebra.map_apply_ιMulti]
    exact Reference.coord_ιMulti_eq_zero_of_card_ne _ hne
  let Γ := torusFirstStepModePeriodLattice T
  let M := Fin 4 × AddChar (Pt ⧸ Γ) ℂ
  let q (b : M) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O)
    (infraredLabelFlavor b.1,b.2)
  let ψ (b : M) := finiteVolumeBBFGridField Γ G.grid b.1 b.2
  let test (d : ℕ) (b : Fin d → M) (jets : Fin d → JetMultiIndex) (x : Fin d → Pt) :=
    U d (fun i => ((b i).1,jets i)) x * jetSymbolPhase (Prod.fst ∘ b) (q ∘ b) x
  let sample (d : ℕ) (b : Fin d → M) :=
    ((d.factorial : ℂ)⁻¹ * ∑ jets : Fin d → JetMultiIndex,
      (∑' x, test d b jets x) * jetWordMultiplier (Prod.fst ∘ b) jets (q ∘ b)) *
      C (ExteriorAlgebra.ιMulti ℂ d (ψ ∘ b))
  let emitted (d : ℕ) (a : Fin d → JetLeg × V) :=
    ((d.factorial : ℂ)⁻¹ * U d (fun i => (a i).1) (fun i => (a i).2.val)) *
      C (ExteriorAlgebra.map (vacuumPlanarSpatial_gridEmit G O V ix)
        (ExteriorAlgebra.ιMulti ℂ d (fun i => vacuumPlanarSpatial_jetGenerator ix (a i))))
  have hSection :
      (monomialBasis G.modes).coord I
        (ExteriorAlgebra.map (P.comp (vacuumPlanarSpatial_gridEmit G O V ix))
          (vacuumPlanarSpatial_rawPolynomial V cut ix U)) =
      ∑ d : J, ∑ a : Fin d.val → JetLeg × V, emitted d.val a := by
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    simp only [vacuumPlanarSpatial_rawPolynomial, Fintype.sum_sigma, map_sum, map_smul,
      smul_eq_mul, J, emitted, C, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      List.map_ofFn, ExteriorAlgebra.ιMulti_apply] <;> rfl
  have hGrid :
      (monomialBasis G.modes).coord I (ExteriorAlgebra.map P (F.source 0 U)) =
      ∑ k ∈ Finset.range (2*G.modes), ∑ b : Fin (k+2) → M, sample (k+2) b := by
    rw [GridModes.source, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hP : P.comp (finiteVolumeActiveModeProjection (F.slow 0)) = P :=
      vacuumPlanarSpatial_nativeProjection_comp_geometric G O 0
    rw [hP]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hSection,hGrid]
  rw [Fintype.sum_eq_single κ, Finset.sum_eq_single_of_mem k₀ hk₀]
  · change (∑ a, emitted degree a) = ∑ b, sample (k₀+2) b
    rw [hk]
    have hFourier := vacuumPlanarSpatial_gridEmit_degree_coord_eq_fourier
      G O (k := degree) V ix P I U
    refine hFourier.trans (Finset.sum_congr rfl fun b _ => ?_)
    unfold sample
    have hx (jets : Fin degree → JetMultiIndex) :
        (∑' x, test degree b jets x) = ∑ x : Fin degree → V, test degree b jets (Subtype.val ∘ x) :=
      fieldSectionGridSource_tsum_positions V _ (fun x hx => by
        simp only [test, hU _ _ _ hx, zero_mul])
    simp only [hx,test] <;> rfl
  · intro k _ hne
    apply Finset.sum_eq_zero
    intro b _
    have hne' : degree ≠ k+2 := fun he => hne (by omega)
    simp only [sample,hCoordZero _ _ hne',mul_zero]
  · intro d hne
    apply Finset.sum_eq_zero
    intro a _
    have hn : degree ≠ d.val := fun h => hne (Subtype.ext h.symm)
    simp only [emitted,ExteriorAlgebra.map_apply_ιMulti,hCoordZero _ _ hn,mul_zero]

end TiltedIsing.Impl.RG.Packet3
