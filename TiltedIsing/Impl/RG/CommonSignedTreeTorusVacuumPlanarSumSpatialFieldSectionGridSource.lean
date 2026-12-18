-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionFourierCoord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldOutputSupport
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # The supported source polynomial on a physical Fourier section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem fieldSectionGridSource_tsum_positions
    (V : Finset Pt) {k : ℕ} (f : (Fin k → Pt) → ℂ)
    (hf : ∀ x, (¬ ∀ i, x i ∈ V) → f x = 0) :
    (∑' x, f x) = ∑ x : Fin k → V, f (Subtype.val ∘ x) := by
  classical
  let E : (Fin k → V) ↪ (Fin k → Pt) :=
    ⟨(Subtype.val ∘ ·), fun x y h => funext (fun i => Subtype.ext (congrFun h i))⟩
  have hOutside (x : Fin k → Pt) (hx : x ∉ Finset.univ.map E) : f x = 0 := by
    apply hf x
    intro h
    let y (i : Fin k) : V := ⟨x i,h i⟩
    exact hx (Finset.mem_map.mpr ⟨y,Finset.mem_univ _,rfl⟩)
  rw [tsum_eq_sum hOutside, Finset.sum_map] <;> rfl

/-- On a section with all its emitted positions present, the corrected
source term has the same quadratic or quartic coefficient as the grid
source before taking the spatial limit. -/
theorem vacuumPlanarSpatial_rawPolynomial_coord_eq_gridSource
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (cut : ℕ) (U : Raw) (I : Finset (Fin (2*G.modes)))
    (hI : I.card = 2 ∨ I.card = 4) (hcut : I.card ≤ cut)
    (hU : ∀ n a (x : Fin n → Pt), (¬ ∀ i, x i ∈ V) → U n a x = 0) :
    let A := movingNativeChart O
    let F := physicalKernelGrid G A
    let P := G.projection (physicalNativeShellChart A) 1
    (monomialBasis G.modes).coord I
      (ExteriorAlgebra.map (P.comp (vacuumPlanarSpatial_gridEmit G O V ix))
        (vacuumPlanarSpatial_rawPolynomial V cut ix U)) =
    (monomialBasis G.modes).coord I (ExteriorAlgebra.map P (F.source 1 U)) := by
  classical
  intro A F P
  let C := ((monomialBasis G.modes).coord I).comp (ExteriorAlgebra.map P).toLinearMap
  let degree := I.card
  let k₀ := degree - 2
  have hk : k₀ + 2 = degree := by rcases hI with h | h <;> simp [k₀,degree,h]
  have hi : degree ≤ 2*G.modes := I.card_le_univ.trans_eq (Fintype.card_fin _)
  have hk₀ : k₀ ∈ Finset.range (2*G.modes) := Finset.mem_range.mpr (by omega)
  let J := (Finset.range (cut+1)).filter (fun n => 2 ≤ n ∧ Even n)
  have hmin : 2 ≤ degree := by dsimp [degree]; omega
  have hmax : degree < cut+1 := by dsimp [degree]; omega
  have hEven : Even degree := by
    rcases hI with h | h
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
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
      (monomialBasis G.modes).coord I (ExteriorAlgebra.map P (F.source 1 U)) =
      ∑ k ∈ Finset.range (2*G.modes), ∑ b : Fin (k+2) → M, sample (k+2) b := by
    rw [GridModes.source, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hP : P.comp (finiteVolumeActiveModeProjection (F.slow 1)) = P :=
      vacuumPlanarSpatial_nativeProjection_comp_geometric G O 1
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

open scoped FirstSourceGaussianBanach

noncomputable local instance fieldSectionGridSourceRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldSectionGridSourceSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem fieldSectionGridSource_fold
    {R J A : Type*} [Fintype J] [NormedAddCommGroup A] [NormedSpace ℂ A]
    (c : A →L[ℂ] ℂ) (v : J → A) (factor value : J → ℂ) (s : R → J → ℂ) (y : A)
    (hVal : ∀ j, (∑' i, s i j) = value j)
    (hSum : HasSum (fun i : R × J => (factor i.2 * s i.1 i.2) • v i.2) y) :
    c y = ∑ j, (factor j * value j) * c (v j) := by
  let f (i : J × R) := (factor i.1 * s i.2 i.1) * c (v i.1)
  let e := Equiv.prodComm J R
  have hS : HasSum (fun i => f (e.symm i)) (c y) :=
    (hSum.map c c.continuous).congr_fun (fun ⟨i,j⟩ => by simp [f,e,smul_eq_mul])
  have hf : Summable f := e.summable_iff.mpr hS.summable
  calc
    _ = ∑' i : R × J, f (e.symm i) := hS.tsum_eq.symm
    _ = ∑' i : J × R, f i := e.symm.tsum_eq _
    _ = ∑ j : J, ∑' i, f (j,i) := hf.tsum_prod.trans (tsum_fintype _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f,tsum_mul_right,tsum_mul_left,hVal]

/-- The already-summable native roots give the same projected grid
source coefficient when evaluated on their complete output words. -/
theorem vacuumPlanarSpatial_nativeSection_hasSum_coord_eq_gridSource
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (K : SourceWord → Raw) (w : SourceWord)
    (cut : ℕ) (I : Finset (Fin (2*G.modes))) (hI : I.card = 2 ∨ I.card = 4) (hcut : I.card ≤ cut)
    (Y : Algebra G.modes) :
    let A := movingNativeChart O
    let F := physicalKernelGrid G A
    let P := G.projection (physicalNativeShellChart A) 1
    let E := P.comp (vacuumPlanarSpatial_gridEmit G O V ix)
    let U := vacuumPlanarSpatialRestrict V K
    let row (i : OrderedFieldRoot × VacuumPlanarSpatialJetWord V cut) :=
      let a := i.2
      (((a.1.val.factorial : ℕ) : ℂ)⁻¹ *
        orderedFieldRoot g U w i.1 a.1.val (fun j => (a.2 j).1) (fun j => (a.2 j).2.val)) •
        ExteriorAlgebra.map E
          (((List.ofFn a.2).map (fun x => ExteriorAlgebra.ι ℂ
            (vacuumPlanarSpatial_jetGenerator ix x))).prod)
    (∀ n α (x : Fin n → V), 2 ≤ n →
      Summable (fun i => ‖orderedFieldRoot g U w i n α (Subtype.val ∘ x)‖)) →
    HasSum row Y →
    (monomialBasis G.modes).coord I Y =
      (monomialBasis G.modes).coord I (ExteriorAlgebra.map P (F.source 1 (orderedField g U w))) := by
  classical
  intro A F P E U row hRoots hSum
  let Coord := (monomialBasis G.modes).coord I
  let c : Algebra G.modes →L[ℂ] ℂ := Coord.toContinuousLinearMap
  let J := VacuumPlanarSpatialJetWord V cut
  let term (a : J) :=
    (((List.ofFn a.2).map (fun x => ExteriorAlgebra.ι ℂ
      (vacuumPlanarSpatial_jetGenerator ix x))).prod)
  let factor (a : J) := (a.1.val.factorial : ℂ)⁻¹
  let root (i : OrderedFieldRoot) (a : J) :=
    orderedFieldRoot g U w i a.1.val (fun j => (a.2 j).1) (fun j => (a.2 j).2.val)
  let value (a : J) :=
    orderedField g U w a.1.val (fun j => (a.2 j).1) (fun j => (a.2 j).2.val)
  have hSupport (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (hx : ¬ ∀ i, x i ∈ V) :
      orderedField g U w n α x = 0 := by
    have hzero (k : OrderedFieldRoot) : orderedFieldRoot g U w k n α x = 0 :=
      vacuumPlanarSpatial_orderedFieldRoot_positionSupport g V K w k n α x hx
    rw [orderedField_eq_tsum_roots_of_summable g U w _ _ _ (by simp only [hzero,norm_zero,summable_zero])]
    simp only [hzero,tsum_zero]
  have hVal (a : J) : (∑' i, root i a) = value a := by
    have ha := (Finset.mem_filter.mp a.1.property).2.1
    exact (orderedField_eq_tsum_roots_of_summable g U w _ _ _
      (hRoots _ (fun j => (a.2 j).1) (fun j => (a.2 j).2) ha)).symm
  have hFold : Coord Y = ∑ a : J, (factor a * value a) * Coord (ExteriorAlgebra.map E (term a)) :=
    fieldSectionGridSource_fold c (fun a => ExteriorAlgebra.map E (term a)) factor value root Y hVal hSum
  calc
    _ = ∑ a : J, (factor a * value a) * Coord (ExteriorAlgebra.map E (term a)) := hFold
    _ = Coord (ExteriorAlgebra.map E
        (vacuumPlanarSpatial_rawPolynomial V cut ix (orderedField g U w))) := by
      simp only [vacuumPlanarSpatial_rawPolynomial, map_sum, map_smul, smul_eq_mul,
        factor, value, term] <;> rfl
    _ = _ := vacuumPlanarSpatial_rawPolynomial_coord_eq_gridSource G O V ix cut
      (orderedField g U w) I hI hcut hSupport

end TiltedIsing.Impl.RG.Packet3

