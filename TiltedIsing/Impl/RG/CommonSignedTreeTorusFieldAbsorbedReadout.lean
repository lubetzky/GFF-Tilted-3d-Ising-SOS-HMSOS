-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldFirstShellCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldFirstShellCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell

/-! # Repeated readout on the absorbed site field polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

/-- The source-dependent polynomial after removing the deterministic
determinant and the residual even quadratic at a native cutoff. -/
@[expose] noncomputable def physicalTorusUVAbsorbedSiteField
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (j : Fin 2) :
    Algebra G.modes :=
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J
    (torusFirstStepProjectSources T E X)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
  let L := physicalTorusUVRetainedSiteMap G S O cut r out j
  finiteVolumeShellMoment C LinearMap.id L (NormedSpace.exp V)

private theorem scalarPart_nilpotentExp_mul {n : ℕ} (J Y : Algebra n) (hJ : IsNilpotent J) :
    grassmannScalarPart n (IsNilpotent.exp J * Y) = grassmannScalarPart n Y := by
  let e : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  rw [grassmannScalarPart_eq_augmentation]
  change e (IsNilpotent.exp J * Y) = e Y
  rw [map_mul,IsNilpotent.map_exp hJ e,isNilpotent_iff_eq_zero.mp (hJ.map e),
    IsNilpotent.exp_zero,one_mul]

private theorem even_of_nilpotentExp_mul {n : ℕ} (J Y : Algebra n)
    (hJ : IsNilpotent J) (hJeven : GrassmannEven J) (h : GrassmannEven (IsNilpotent.exp J * Y)) :
    GrassmannEven Y := by
  have he : GrassmannEven (IsNilpotent.exp (-J)) := by
    rw [grassmannEven_iff_parityMap,IsNilpotent.map_exp hJ.neg,map_neg,
      (grassmannEven_iff_parityMap _).mp hJeven]
  have hmul := he.mul h
  rwa [← mul_assoc,IsNilpotent.exp_neg_mul_exp_self hJ,one_mul] at hmul

private theorem repeatedLogReadout_of_scaledExp {n : ℕ}
    {E : Finset CoefficientRgEdge} (M Y : CoefficientRgFiniteSource E → Algebra n)
    (c : ℂ) (hc : c ≠ 0) (J : Algebra n) (hJ : IsNilpotent J) (hJe : GrassmannEven J)
    (hsplit : ∀ X, M X = c • (IsNilpotent.exp J * Y X))
    (heven : ∀ X, GrassmannEven (M X))
    (hM : ∀ᶠ X in 𝓝 0, grassmannScalarPart n (M X) ≠ 0)
    (e : E) (I : Finset (Fin (2*n))) :
    let aug := grassmannScalarPart n
    let C Z X := (monomialBasis n).coord I (finiteVolumeConnectedInteraction ((aug (Z X))⁻¹ • Z X))
    coefficientRgSourceTaylorReadout (C M) (fun _ : Fin 2 => e) =
      coefficientRgSourceTaylorReadout (C Y) (fun _ : Fin 2 => e) := by
  intro aug C
  let B X := IsNilpotent.exp J * Y X
  have hY : ∀ᶠ X in 𝓝 0, GrassmannEven (Y X) ∧ aug (Y X) ≠ 0 := by
    filter_upwards [hM] with X hX
    have hB : GrassmannEven (B X) := by
      have h := (heven X).smul c⁻¹
      rwa [hsplit X,smul_smul,inv_mul_cancel₀ hc,one_smul] at h
    refine ⟨even_of_nilpotentExp_mul J (Y X) hJ hJe hB,?_⟩
    rw [hsplit X,map_smul,scalarPart_nilpotentExp_mul _ _ hJ] at hX
    exact (mul_ne_zero_iff.mp hX).2
  have hconnect : C M = C B := by
    funext X
    have hscale : (aug (M X))⁻¹ • M X = (aug (B X))⁻¹ • B X := by
      rw [hsplit X,map_smul,smul_eq_mul,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hc,mul_one]
    change (monomialBasis n).coord I (finiteVolumeConnectedInteraction ((aug (M X))⁻¹ • M X)) =
      (monomialBasis n).coord I (finiteVolumeConnectedInteraction ((aug (B X))⁻¹ • B X))
    rw [hscale]
  rw [hconnect]
  exact physicalTorusField_repeatedLogReadout_exp_mul_of_vacuum Y J hJ hJe hY e I

private theorem map_bilinearExp_eq_nilpotentExp {n m : ℕ}
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (N : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra.map P (bilinearExp n N) =
      IsNilpotent.exp (ExteriorAlgebra.map P (bilinearForm n N)) := by
  rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
  exact IsNilpotent.map_exp ⟨_,bilinearForm_pow_eq_zero N⟩ (ExteriorAlgebra.map P)

private theorem physicalTorusUVFields_eq_residual_mul
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge}
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    let U X := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X
    let M X := if j = 0 then U X else physicalTorusFirstShellMoment G (movingNativeChart O) v (U X)
    let Y X := physicalTorusUVAbsorbedSiteField F β ξ hT G S O cut r out X j
    ∃ J : Algebra G.modes, IsNilpotent J ∧ GrassmannEven J ∧
      ∀ X, M X = (∏ i, physicalTorusUVJetFactor G S O j i) • (IsNilpotent.exp J * Y X) := by
  intro U M Y
  let P := G.projection (physicalNativeShellChart (movingNativeChart O)) (if j = 0 then 0 else 1)
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid
  let J₀ := coefficientRgRetainedCutoffModes O 0 q
  let a (i : Fin G.modes) := if i ∈ J₀ then
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) else 0
  let den := physicalTorusUVJetFactor G S O j
  let N := Matrix.diagonal fun i => a i / den i
  let J := ExteriorAlgebra.map P (bilinearForm G.modes N)
  let factor : ℂ := ∏ i, den i
  have hnil : IsNilpotent (bilinearForm G.modes N) := ⟨_,bilinearForm_pow_eq_zero N⟩
  refine ⟨J,hnil.map (ExteriorAlgebra.map P),map_even _ (bilinearForm_even N),?_⟩
  intro X
  have h : M X = factor • (ExteriorAlgebra.map P (bilinearExp G.modes N) * Y X) :=
    physicalTorusUVFields_eq_absorbedSite_of_jetFactors F β ξ hT G S O cut r out v E X j hj
  exact h.trans (congrArg (fun B : Algebra G.modes => factor • (B * Y X))
    (map_bilinearExp_eq_nilpotentExp P N))

/-- At either native cutoff, nonzero jet factors and a nonvanishing
physical vacuum germ at zero give equality of the vacuum-normalized
repeated Taylor readouts on the physical and absorbed site polynomials.
The residual quadratic is independent of the sources, and every emitted
generator retains its physical map. -/
theorem physicalTorusUVFields_repeatedReadout_eq_absorbedSite_of_jetFactors
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge} (e : E)
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (I : Finset (Fin (2*G.modes))) :
    let A := movingNativeChart O
    let aug := grassmannScalarPart G.modes
    let U X := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X
    let M X := if j = 0 then U X else physicalTorusFirstShellMoment G A v (U X)
    let Y X := physicalTorusUVAbsorbedSiteField F β ξ hT G S O cut r out X j
    let C Z X := (monomialBasis G.modes).coord I
      (finiteVolumeConnectedInteraction ((aug (Z X))⁻¹ • Z X))
    (∀ᶠ X in 𝓝 0, aug (M X) ≠ 0) →
    coefficientRgSourceTaylorReadout (C M) (fun _ : Fin 2 => e) =
      coefficientRgSourceTaylorReadout (C Y) (fun _ : Fin 2 => e) := by
  intro A aug U M Y C hM
  obtain ⟨J,hJ,hJe,hs⟩ :=
    physicalTorusUVFields_eq_residual_mul F β ξ hT G S O cut r out v (E := E) j hj
  have heven X : GrassmannEven (M X) := by
    have h := physicalTorusCompensatedUVPolynomial_even F β ξ hT G S O cut r out E X
    change GrassmannEven (if j = 0 then U X else physicalTorusFirstShellMoment G A v (U X))
    split
    · exact h
    · exact shellMoment_even _ _ _ h
  exact repeatedLogReadout_of_scaledExp M Y _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hj i))
    J hJ hJe hs heven hM e I

end TiltedIsing.Impl.RG.Packet3

