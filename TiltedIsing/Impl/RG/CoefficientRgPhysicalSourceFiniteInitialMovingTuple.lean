-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingCumulant
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingShape

/-! # A fixed moving source tuple in the common lift

The fixed tuple uses the same signed field order and degree weights before
and after replacing the planar rows with their actual local Fourier samples.
The comparison is the bounded-lift part of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

@[expose] public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The actual finite character-grid row in the gauge of the given lift. -/
noncomputable def torusFirstStepMovingLocalRow (T : RGTorusShape) (y : Fin 3 → ℂ)
    (m : ℝ × ℝ → ℂ) (x : HexCoord) : ℂ :=
  let Γ := torusFirstStepModePeriodLattice T
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  torusFirstStepOrientationCharacter y x *
    ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      m (torusFirstStepActualModeMomentum y η) * η (-(x : HexCoord ⧸ Γ)))

/-- A fixed displacement has the planar limit for arbitrary choices of
orientation twists along a cofinal sequence of bounded-shape tori. -/
theorem torusFirstStepMovingLocalRow_tendsto_of_latticeFourier
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {ι : Type*} {l : Filter ι} (T : ι → RGTorusShape) (hT : ∀ i, T i ∈ A.tori)
    (hscale : Tendsto (fun i => ((T i).scale : ℝ)) l atTop)
    (f : HexCoord → ℂ) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : HexCoord, f z *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p)
    {a : ℝ} (ha : 0 < a)
    (hf : Summable (fun z => firstIntegrationSpatialWeight a z * ‖f z‖))
    (twist : ι → Fin 3 → ℂ) (x : HexCoord) :
    Tendsto (fun i => torusFirstStepMovingLocalRow (T i) (twist i) m x) l (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := torusFirstStep_movingGrid_uniformOnBall_of_latticeFourier A T hT hscale f m hfourier
    ha (momentumNorm_nonneg (x.1, x.2)) hf hε
  filter_upwards [h] with i hi
  rw [dist_eq_norm]
  exact hi (twist i) x le_rfl

/-- The signed ordered source tuple with specified fast and ordinary
external rows. The planar choice reproduces the original moving
cumulant, while the sampled choice uses the local mode gauge. -/
noncomputable def movingFirstSourceCombinedRowsCumulant
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (fast slow : HexCoord → ℂ) (scale c : ℝ) {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → FirstSourceCombinedInput) (coef : Fin (r + 1) → ℂ) : Algebra d :=
  let n v := (firstSourceCombinedData L M (p v)).1
  let S v := (firstSourceCombinedData L M (p v)).2.2
  let covariance : Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ :=
    fun i j => fast (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black
      (firstTreePatchEnum n j).2) - firstTreePatchRows S i)
  let ext (x : FirstTreePatchLabel n) : GeneratorSpace d :=
    if x.2 then firstTreeTwoColourVector
      (fun j => ((c * Real.sqrt scale : ℝ) : ℂ) *
        slow (selectedPatchFourierCoord (-(S x.1.1).white x.1.2) - site j))
      (fun _ => 0)
    else firstTreeTwoColourVector (fun _ => 0)
      (fun j => ((c / Real.sqrt scale : ℝ) : ℂ) *
        slow (selectedPatchFourierCoord (-(S x.1.1).black x.1.2) - site j))
  gaussianCovarianceJointCumulant covariance (fun v => coef v •
    ((firstSourceCombinedWord L M (p v)).map (fun x =>
      ExteriorAlgebra.ι ℂ (firstTreePatchFullVector ext (⟨v, x.1⟩, x.2)))).prod)

/-- The moving planar source tuple is obtained by its actual planar rows. -/
theorem movingFirstSourceCombinedRowsCumulant_eq_planar
    {κ : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData κ C) (q : κ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → FirstSourceCombinedInput) (coef : Fin (r + 1) → ℂ) :
    movingFirstSourceCombinedRowsCumulant L M (K.covariance.kernel q) (K.externalKernel q)
      C.scale c site p coef = movingFirstSourceCombinedCumulant L M K q c site p coef :=
  rfl

/-- The signed coordinate of a fixed moving tuple is continuous in the
fast and external rows, tested at its finitely many displacements. -/
theorem movingFirstSourceCombinedRowsCumulant_coord_continuous
    {ι : Type*} [TopologicalSpace ι] (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (fast slow : ι → HexCoord → ℂ)
    (hf : ∀ x, Continuous (fun i => fast i x))
    (hs : ∀ x, Continuous (fun i => slow i x))
    (scale c : ℝ) {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → FirstSourceCombinedInput) (coef : Fin (r + 1) → ℂ)
    (U : Finset (Fin (2 * d))) :
    Continuous fun i => (monomialBasis d).coord U
      (movingFirstSourceCombinedRowsCumulant L M (fast i) (slow i) scale c site p coef) := by
  let n v := (firstSourceCombinedData L M (p v)).1
  let S v := (firstSourceCombinedData L M (p v)).2.2
  let covariance (g : HexCoord → ℂ) :
      Matrix (Fin (Fintype.card (Σ v, Fin (n v)))) (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ :=
    fun i j => g (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black
      (firstTreePatchEnum n j).2) - firstTreePatchRows S i)
  let ext (e : HexCoord → ℂ) (x : FirstTreePatchLabel n) : GeneratorSpace d :=
    if x.2 then firstTreeTwoColourVector
      (fun j => ((c * Real.sqrt scale : ℝ) : ℂ) *
        e (selectedPatchFourierCoord (-(S x.1.1).white x.1.2) - site j))
      (fun _ => 0)
    else firstTreeTwoColourVector (fun _ => 0)
      (fun j => ((c / Real.sqrt scale : ℝ) : ℂ) *
        e (selectedPatchFourierCoord (-(S x.1.1).black x.1.2) - site j))
  have hext (x : FirstTreePatchLabel n) (j : Fin (2*d)) :
      Continuous (fun i => ext (slow i) x j) := by
    have happend (f g : ι → Fin d → ℂ)
        (hf' : ∀ j, Continuous (fun i => f i j))
        (hg' : ∀ j, Continuous (fun i => g i j)) (j' : Fin (d+d)) :
        Continuous (fun i => Fin.append (f i) (g i) j') := by
      refine Fin.addCases ?_ ?_ j'
      · intro k
        simpa only [Fin.append_left] using hf' k
      · intro k
        simpa only [Fin.append_right] using hg' k
    by_cases hx : x.2
    · simp only [ext, hx, ite_eq_left, firstTreeTwoColourVector]
      exact happend _ _
        (fun k => (hs (selectedPatchFourierCoord (-(S x.1.1).white x.1.2) - site k)).const_mul _)
        (fun _ => continuous_const) _
    · simp only [ext, hx]
      exact happend _ _ (fun _ => continuous_const)
        (fun k => (hs (selectedPatchFourierCoord (-(S x.1.1).black x.1.2) - site k)).const_mul _) _
  let w v := (firstSourceCombinedWord L M (p v)).map
    (fun x => ((⟨v, x.1⟩, x.2) : FirstTreePatchLabel n))
  have h := gaussianCovarianceJointCumulant_orderedWords_coordinate_continuous
    (fun i => covariance (fast i)) (fun i j => hf _)
    (fun _ x i => firstTreePatchFullVector (ext (slow i)) x)
    (fun _ _ _ => continuous_const) (fun _ x j => hext x j) w
    (fun v _ => coef v) (fun _ => continuous_const) U
  simpa only [w, List.map_map, Function.comp_def, movingFirstSourceCombinedRowsCumulant,
    n, S, covariance, ext] using h

private theorem movingRows_tendsto
    {ι : Type*} {l : Filter ι}
    (g : ((HexCoord → ℂ) × (HexCoord → ℂ)) → ℂ) (hg : Continuous g)
    (fast slow : ι → HexCoord → ℂ) (fast₀ slow₀ : HexCoord → ℂ)
    (hf : ∀ x, Tendsto (fun i => fast i x) l (𝓝 (fast₀ x)))
    (hs : ∀ x, Tendsto (fun i => slow i x) l (𝓝 (slow₀ x))) :
    Tendsto (fun i => g (fast i, slow i)) l (𝓝 (g (fast₀, slow₀))) := by
  have hf' : Tendsto fast l (𝓝 fast₀) := tendsto_pi_nhds.mpr hf
  have hs' : Tendsto slow l (𝓝 slow₀) := tendsto_pi_nhds.mpr hs
  exact (hg.tendsto (fast₀, slow₀)).comp (hf'.prodMk_nhds hs')

/-- Entrywise convergence of the two rows implies convergence of the
selected signed coefficient on the common lift. -/
theorem movingFirstSourceCombinedRowsCumulant_coord_tendsto
    {ι : Type*} {l : Filter ι} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (fast slow : ι → HexCoord → ℂ) (fast₀ slow₀ : HexCoord → ℂ)
    (hf : ∀ x, Tendsto (fun i => fast i x) l (𝓝 (fast₀ x)))
    (hs : ∀ x, Tendsto (fun i => slow i x) l (𝓝 (slow₀ x)))
    (scale c : ℝ) {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → FirstSourceCombinedInput) (coef : Fin (r + 1) → ℂ)
    (U : Finset (Fin (2 * d))) :
    Tendsto (fun i => (monomialBasis d).coord U
      (movingFirstSourceCombinedRowsCumulant L M (fast i) (slow i) scale c site p coef)) l
      (𝓝 ((monomialBasis d).coord U
        (movingFirstSourceCombinedRowsCumulant L M fast₀ slow₀ scale c site p coef))) := by
  let Y := (HexCoord → ℂ) × (HexCoord → ℂ)
  let read (rows : Y) : ℂ := (monomialBasis d).coord U
    (movingFirstSourceCombinedRowsCumulant L M rows.1 rows.2 scale c site p coef)
  change Tendsto (fun i => read (fast i, slow i)) l (𝓝 (read (fast₀, slow₀)))
  refine movingRows_tendsto read ?_ fast slow fast₀ slow₀ hf hs
  have hfast (x : HexCoord) : Continuous (fun rows : Y => rows.1 x) :=
    (continuous_apply x).comp continuous_fst
  have hslow (x : HexCoord) : Continuous (fun rows : Y => rows.2 x) :=
    (continuous_apply x).comp continuous_snd
  exact movingFirstSourceCombinedRowsCumulant_coord_continuous L M
    (Prod.fst : Y → HexCoord → ℂ) (Prod.snd : Y → HexCoord → ℂ)
    hfast hslow scale c site p coef U

/-- Substituting the actual moving fast and external samples into the
common lifted word gives its planar signed coefficient in the local limit.
The torus-to-chart reindexing of a finite projected tuple is a separate
use of the signed word and orientation-phase identities. -/
theorem movingFirstSourceCombinedRowsCumulant_grid_tendsto_of_movingClass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {ι : Type*} {l : Filter ι} (T : ι → RGTorusShape) (hT : ∀ i, T i ∈ A.tori)
    (hscale : Tendsto (fun i => ((T i).scale : ℝ)) l atTop)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (P : FirstParametersProfile)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k)
    (twist : ι → Fin 3 → ℂ) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord) (p : Fin (r + 1) → FirstSourceCombinedInput)
    (coef : Fin (r + 1) → ℂ) (U : Finset (Fin (2 * d))) :
    Tendsto (fun i => (monomialBasis d).coord U
      (movingFirstSourceCombinedRowsCumulant L M
        (torusFirstStepMovingLocalRow (T i) (twist i)
          (movingFastCovarianceSymbol (sourceFastSetup F q)))
        (torusFirstStepMovingLocalRow (T i) (twist i) (K.externalMultiplier q))
        C.scale c site p coef)) l
      (𝓝 ((monomialBasis d).coord U (movingFirstSourceCombinedCumulant L M K q c site p coef))) := by
  rw [← movingFirstSourceCombinedRowsCumulant_eq_planar K q L M c site p coef]
  apply movingFirstSourceCombinedRowsCumulant_coord_tendsto
  · intro x
    apply torusFirstStepMovingLocalRow_tendsto_of_latticeFourier A T hT hscale
      (K.covariance.kernel q) _ _ C.rowExponent_pos (K.fastSpatialWeightedMass q).1 twist x
    intro k _
    simp_rw [hfast]
    exact movingFastSpatialMatrixElement_latticeFourier F q k
  · intro x
    apply torusFirstStepMovingLocalRow_tendsto_of_latticeFourier A T hT hscale
      (K.externalKernel q) _ _ C.externalExponent_pos (K.external_summable q) twist x
    intro k hk
    simpa [FirstStepFamilyData.externalKernelOfOrder] using
      K.externalKernelOfOrder_latticeFourier_of_periodicExternal q 0 P hsmall hprofile k hk


end TiltedIsing.Impl.RG
