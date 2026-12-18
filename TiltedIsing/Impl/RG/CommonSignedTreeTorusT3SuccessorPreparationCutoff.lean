-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparationAtoms
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparationBoundary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorScalarArity
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell

/-! # Native emission at a finite formal shell cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Grassmann Lozenge Weak51
open scoped Topology

/-- A selected finite-shell word emits the native retained slots with
one contribution per compatible tree and deletion history. The weight
is the original Wick and deletion signs, contraction product and
grouped residual integral. -/
theorem bbfChoicePolynomial_eq_nativeHistorySum
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) :
    let σ := firstTreeBalancedRoleEnum role h
    let f := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    let a' := firstTreeOccurrenceRelabel a σ
    let b' := fun i : Fin q => b (σ (Fin.castAdd f (Fin.castAdd q i)))
    let w' := fun i : Fin q => w (σ (Fin.castAdd f (Fin.natAdd q i)))
    let K := C.submatrix b' w'
    finiteVolumeBBFChoicePolynomial C a role h b w e =
      ∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ H ∈ compatibleContractionHistories S.toList a'.blackVertex a'.whiteVertex,
          (((a'.wickSign * (contractionHistorySign H : ℂ)) * contractionCovarianceProduct K H) *
              ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix S a'.blackVertex a'.whiteVertex K u H).det) •
              ExteriorAlgebra.ιMulti ℂ f (fun i => e (σ (Fin.natAdd (q+q) i))) := by
  intro σ f q a' b' w' K
  have hExtract :
      (monomialBasis f).coord (renormalizedExternalMonomial f)
        (ExteriorAlgebra.ιMulti ℂ f (renormalizedExternalVectors f)) = 1 := by
    rw [renormalizedExternalVectors_monomial]
    simp [Module.Basis.coord_apply]
  change gaussianMarkedTreeCoefficient a' id id (renormalizedExternalVectors f) K
    (renormalizedExternalMonomial f) •
      ExteriorAlgebra.ιMulti ℂ f (fun i => e (σ (Fin.natAdd (q+q) i))) = _
  unfold gaussianMarkedTreeCoefficient
  simp only [Matrix.submatrix_id_id, map_smul, smul_eq_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro H _
  change (_ * (monomialBasis f).coord (renormalizedExternalMonomial f)
    (ExteriorAlgebra.ιMulti ℂ f (renormalizedExternalVectors f))) • _ = _
  rw [hExtract, mul_one]

/-- The independent fixed-order physical shell log, with the original
Gaussian and retained projector. Its argument is the lower polynomial
at the selected primitive cutoff. -/
@[expose] noncomputable def physicalShellLogOrder {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (W : Algebra G.modes) (r : ℕ) :
    Algebra G.modes :=
  let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
  let P := G.projection (physicalNativeShellChart A) (k+1)
  firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap) W) r

/-- At each finite lower-shell order, a finite input word presentation
gives the actual physical log polynomial, including its scalar before
the incoming normalization at the next shell. -/
theorem physicalShellLogOrder_eq_bbf_of_finiteModeWords {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (W : Algebra G.modes) {I : Type*} [Fintype I]
    (word : I → List (Fin G.modes × Bool)) (c : I → ℂ)
    (hEven : ∀ i, Even (word i).length)
    (hW : W = ∑ i, c i • ((word i).map fun t =>
      ExteriorAlgebra.ι ℂ (if t.2 then blackVector t.1 else whiteVector t.1)).prod)
    (r : ℕ) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let P := G.projection (physicalNativeShellChart A) (k+1)
    physicalShellLogOrder G A V k W (r+1) =
      finiteVolumeBBFOrderPolynomial C word c Prod.snd Prod.fst Prod.fst
        (fun t => P (if t.2 then blackVector t.1 else whiteVector t.1)) r := by
  intro C P
  exact (finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_wordSum C LinearMap.id P W word c
    (fun t => if t.2 then blackVector t.1 else whiteVector t.1) Prod.snd Prod.fst Prod.fst
    (fun _ => rfl) hEven hW r).symm

/-- The fixed-order physical logarithm can keep the incoming colour
labels, including quotient site and jet labels, throughout the
contraction. The integrated covariance is the pullback by the incoming
generator table and the surviving table has the outgoing projector. -/
theorem physicalShellLogOrder_eq_bbf_of_colourLinearWords
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ)
    {n : ℕ} (blackTable whiteTable : Fin n → Fin G.modes → ℂ)
    (U : Algebra n) {I X : Type*} [Fintype I] (word : I → List X) (c : I → ℂ)
    (black : X → Bool) (b w : X → Fin n)
    (hEven : ∀ i, Even (word i).length)
    (hU : U = ∑ i, c i • ((word i).map fun t =>
      ExteriorAlgebra.ι ℂ (if black t then blackVector (b t) else whiteVector (w t))).prod)
    (r : ℕ) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let P := G.projection (physicalNativeShellChart A) (k+1)
    let L := firstStepGaussianLinearGeneratorMap blackTable whiteTable
    let K : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => ∑ x, ∑ y, blackTable i x * C x y * whiteTable j y
    physicalShellLogOrder G A V k (ExteriorAlgebra.map L U) (r+1) =
      finiteVolumeBBFOrderPolynomial K word c black b w
        (fun t => P (L (if black t then blackVector (b t) else whiteVector (w t)))) r := by
  intro C P L K
  have hL : ((LinearMap.id.prod P).comp L) = L.prod (P.comp L) := by
    ext x <;> rfl
  let ε := externalCovarianceFunctional (d := G.modes) C
  have hSeries :
      firstSourceExternalMomentSeries (ε.comp (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap)
        (ExteriorAlgebra.map L U) =
      firstSourceExternalMomentSeries (ε.comp (ExteriorAlgebra.map (L.prod (P.comp L))).toLinearMap)
        U := by
    ext m
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, ← map_pow, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hL]
  unfold physicalShellLogOrder
  change firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (ε.comp (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap)
      (ExteriorAlgebra.map L U)) (r+1) = _
  rw [hSeries]
  exact (finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_colourLinearWordSum
    C blackTable whiteTable (P.comp L) U word c black b w hEven hU r).symm

/-- Truncate the independent shell logarithm at the specified positive
formal orders, remove its augmentation, and prepare in the next field
units. The subtraction uses precisely the next signed kinetic matrix. -/
@[expose] noncomputable def prepareAtShellLogCutoff {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (F : Finset ℕ)
    (W : CoefficientRgFiniteSource E → Algebra G.modes) (X : CoefficientRgFiniteSource E) :
    Algebra G.modes :=
  let L := ∑ r ∈ F, physicalShellLogOrder G A V k (W X) (r+1)
  fieldMap G A V (k+1)
    (L - grassmannScalarPart G.modes L • 1 + bilinearForm G.modes (kineticSubtraction G A V (k+1)))

/-- Preparation at the finite formal cutoff is the sum of the native
finite BBF order polynomials with their vacuum coordinates removed.
This equality uses just the finite incoming word sum and finite
formal orders. -/
theorem prepareAtShellLogCutoff_eq_bbf_of_finiteModeWords
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (F : Finset ℕ)
    (W : CoefficientRgFiniteSource E → Algebra G.modes) (X : CoefficientRgFiniteSource E)
    {I : Type*} [Fintype I] (word : I → List (Fin G.modes × Bool)) (c : I → ℂ)
    (hEven : ∀ i, Even (word i).length)
    (hW : W X = ∑ i, c i • ((word i).map fun t =>
      ExteriorAlgebra.ι ℂ (if t.2 then blackVector t.1 else whiteVector t.1)).prod) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let P := G.projection (physicalNativeShellChart A) (k+1)
    let B := finiteVolumeBBFOrderPolynomial C word c Prod.snd Prod.fst Prod.fst
      (fun t => P (if t.2 then blackVector t.1 else whiteVector t.1))
    let S := fieldMap G A V (k+1)
    prepareAtShellLogCutoff G A V k F W X =
      (∑ r ∈ F, S (B r - grassmannScalarPart G.modes (B r) • 1)) +
        S (bilinearForm G.modes (kineticSubtraction G A V (k+1))) := by
  intro C P B S
  unfold prepareAtShellLogCutoff
  simp_rw [physicalShellLogOrder_eq_bbf_of_finiteModeWords G A V k (W X) word c hEven hW]
  change S ((∑ r ∈ F, B r) - grassmannScalarPart G.modes (∑ r ∈ F, B r) • 1 + _) = _
  rw [map_add, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, map_sum]

/-- Read the prepared finite formal cutoff with the shared labelled
Taylor and exterior coordinate convention. The same cutoff applies to
each source value before differentiation. -/
theorem prepareAtShellLogCutoff_readout_eq_bbf_of_finiteModeWords
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (F : Finset ℕ)
    (W : CoefficientRgFiniteSource E → Algebra G.modes) {I : Type*} [Fintype I]
    (word : I → List (Fin G.modes × Bool)) (c : CoefficientRgFiniteSource E → I → ℂ)
    (hEven : ∀ i, Even (word i).length)
    (hW : ∀ X, W X = ∑ i, c X i • ((word i).map fun t =>
      ExteriorAlgebra.ι ℂ (if t.2 then blackVector t.1 else whiteVector t.1)).prod)
    {m : ℕ} (w : Fin m → E) (J : Finset (Fin (2 * G.modes))) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let P := G.projection (physicalNativeShellChart A) (k+1)
    let B X := finiteVolumeBBFOrderPolynomial C word (c X) Prod.snd Prod.fst Prod.fst
      (fun t => P (if t.2 then blackVector t.1 else whiteVector t.1))
    let S := fieldMap G A V (k+1)
    physicalT3PreparedInteractionReadout (prepareAtShellLogCutoff G A V k F W) w J =
      coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord J
        ((∑ r ∈ F, S (B X r - grassmannScalarPart G.modes (B X r) • 1)) +
          S (bilinearForm G.modes (kineticSubtraction G A V (k+1))))) w := by
  intro C P B S
  unfold physicalT3PreparedInteractionReadout
  congr 1
  funext X
  exact congrArg ((monomialBasis G.modes).coord J)
    (prepareAtShellLogCutoff_eq_bbf_of_finiteModeWords G A V k F W X word (c X) hEven (hW X))

/-- The scalar arity index may use the original colour words of a finite
prepared presentation. The incoming generator substitution pulls back
each covariance entry before the scalar BBF expansion. Every arity is
kept separately, including positive arities at zero source. -/
theorem scalarArity_hasSum_of_colourLinearWords
    {n m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (blackTable whiteTable : Fin n → Fin m → ℂ)
    {I : Type*} [Fintype I] (word : I → List (Fin n × Bool)) (c : I → ℂ)
    (hEven : ∀ i, Even (word i).length) (d : ℕ) :
    let L := firstStepGaussianLinearGeneratorMap blackTable whiteTable
    let K : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => ∑ x, ∑ y, blackTable i x * C x y * whiteTable j y
    HasSum (scalarArityRow K word c d)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional C)
        (ExteriorAlgebra.map L (∑ i, c i • scalarArityWord (word i)))) d) := by
  intro L K
  let U := ∑ i, c i • scalarArityWord (word i)
  have h := scalarArity_hasSum_of_finiteWordSum K word c hEven d
  have hC : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map L).toLinearMap =
      gaussianCovarianceFunctional K :=
    firstStepGaussianLinearFunctional_naturality C blackTable whiteTable
  have hSeries : firstSourceExternalMomentSeries (gaussianCovarianceFunctional C)
      (ExteriorAlgebra.map L U) = firstSourceExternalMomentSeries (gaussianCovarianceFunctional K) U := by
    ext r
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
    rw [← hC]
    rfl
  change HasSum (scalarArityRow K word c d)
    (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional C) (ExteriorAlgebra.map L U)) d)
  rw [hSeries]
  exact h

/-- On the finished two-shell base, the independent connected moment
agrees with the ordered T2 reconstruction on the same word. The
normalized contraction of the actual first prepared input therefore
has that readout on the incoming vacuum germ. -/
theorem firstBoundary_readout_eq_T2_of_prefix
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw)
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (selected : Fin 2 → Fin G.modes)
    {R : ℝ} (hR : 0 < R) (hEven : ∀ X, GrassmannEven (Z X))
    (hBase : RegularPrefix G A V K selected Z R 2)
    {m : ℕ} (w : Fin m → E) (I : Finset (Fin (2 * G.modes))) :
    let C := physicalTorusGridMatrix G A 1 (PhysicalT2BulkHistory.state A V 1).1
    let P := G.projection (physicalNativeShellChart A) 2
    let N X := finiteVolumeShellMoment C LinearMap.id P
      (IsNilpotent.exp (preparedInteraction G A V Z 1 X))
    physicalT3PreparedInteractionReadout (fun X => connected G (N X)) w I =
      physicalT3PreparedInteractionReadout
        (fun X => bulk G A V K m 2 X + defect G A V K Z m 2 X) w I := by
  intro C P N
  have hIncoming : ∀ᶠ X in 𝓝 (0 : CoefficientRgFiniteSource E),
      GrassmannEven (moment G A V Z 1 X) ∧
        grassmannScalarPart G.modes (moment G A V Z 1 X) ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) hR] with X hX
    refine ⟨?_, hBase.vacuum 1 (by decide) X ?_⟩
    · exact shellMoment_even _ _ _ (hEven X)
    · exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hX)
  refine (firstBoundary_orderedReadout G A V Z hIncoming w I).trans ?_
  exact ((hBase.ordered 1 (by decide)).2.2.2 m w I).symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
