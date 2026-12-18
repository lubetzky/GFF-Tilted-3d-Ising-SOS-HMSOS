-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingFullGridReadout
public import TiltedIsing.Impl.Transfer.WitnessEndpointCausalLiftedAtoms
public import TiltedIsing.Impl.Transfer.WitnessEndpointMovingInitialReadout
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedBBF
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletJetWords
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBalance
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # Signed quotient trees at the actual bare matching shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Ordered spatial monomials decorated with a flavour at each occurrence. -/
abbrev WitnessBareSiteWords (n : ℕ) :=
  Σ U : Finset (Fin (2 * n)), Fin U.card → Fin 2

/-- The reflected site and colour labels of a spatial monomial on the physical grid. -/
@[expose] noncomputable def witnessBareSiteWord {T : RGTorusShape} {n : ℕ}
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : WitnessBareSiteWords n) : List (JetLeg × Q[torusFirstStepModePeriodLattice T]) :=
  if Even i.1.card then
    List.ofFn fun j : Fin i.1.card =>
      let u := i.1.orderEmbOfFin rfl j
      ((if (out u).2 then jetBlackLabel (i.2 j) else jetWhiteLabel (i.2 j),
        JetMultiIndex.zero), -torusFirstStepModeQuotientEquiv T (out u).1)
  else []

/-- The coefficient of a flavour-decorated spatial monomial, with the
moving Fourier normalization and the representative field factors. -/
@[expose] noncomputable def witnessBareSiteCoefficient {T : RGTorusShape} {n : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (W : Algebra n) (i : WitnessBareSiteWords n) : ℂ :=
  let volume : ℂ := Fintype.card Q[torusFirstStepModePeriodLattice T]
  let sites : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  let scale j := if (out j).2 then volume * (f * (sites⁻¹ * (rB : ℂ)⁻¹))
    else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
  (monomialBasis n).coord i.1 W * ∏ j : Fin i.1.card, scale (i.1.orderEmbOfFin rfl j)

private theorem witnessBareSiteWord_even {T : RGTorusShape} {n : ℕ}
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : WitnessBareSiteWords n) : Even (witnessBareSiteWord out i).length := by
  unfold witnessBareSiteWord
  split_ifs with h
  · simpa only [List.length_ofFn] using h
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem witnessBareSiteWords_readout {T : RGTorusShape} {n d : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (W : Algebra n) (hW : GrassmannEven W) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let field (x : JetLeg × Q[Γ]) := ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2)
    ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) W =
      ∑ i : WitnessBareSiteWords n, witnessBareSiteCoefficient y rB rW out W i •
        ((witnessBareSiteWord out i).map field).prod := by
  intro Γ τ field
  have hre := congrArg (ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p))
    ((monomialBasis n).sum_repr W).symm
  rw [Fintype.sum_sigma]
  refine hre.trans ?_
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hU : Even U.card
  · let e := U.orderEmbOfFin rfl
    have hb : monomialBasis n U =
        ExteriorAlgebra.ιMulti ℂ U.card (fun i => (Pi.single (e i) 1 : GeneratorSpace n)) := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card)]
      simp only [← Pi.basisFun_apply]
      rfl
    rw [hb, lastModeSpatialGridMap_word y rB rW out grid p e, smul_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [witnessBareSiteWord, ite_eq_left hU, List.map_ofFn, witnessBareSiteCoefficient,
      Module.Basis.coord_apply, ExteriorAlgebra.ιMulti_apply]
    rfl
  · have hzero := hW U hU
    simp [witnessBareSiteCoefficient, Module.Basis.coord_apply, hzero]

set_option backward.isDefEq.respectTransparency false in
private theorem witnessBareSiteWords_signedBBF
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    {I : Type*} [Fintype I] (word : I → List (JetLeg × Q[Γ]))
    (ordinary marked : I → ℂ) (heven : ∀ i, Even (word i).length) (r : ℕ) :
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let field (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let idx := e.symm ∘ finiteVolumeBBFSiteLeg Γ
    let pairing := Matrix.of fun l m => finiteVolumeBBFGridPairing Γ τ g (e l) (e m)
    let K (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial pairing (firstTreeInputWordFamily words)
        (black ∘ label) (idx ∘ label) (idx ∘ label) (field ∘ label)
    let read (coeff : I → ℂ) : Algebra d :=
      ∑ i, coeff i • ((word i).map (fun l => ExteriorAlgebra.ι ℂ (field l))).prod
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid g) LinearMap.id (read ordinary + t • read marked) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ u : Fin (r + 1) → I, ∑ j : Fin (r + 1),
        (∏ i, if i = j then marked (u i) else ordinary (u i)) • K u) 0 := by
  intro black field idx pairing K read
  let F := firstStepGaussianLinearGeneratorMap
    (fun i j => finiteVolumeBBFGridBlack Γ τ (e i) (grid j))
    (fun i j => finiteVolumeBBFGridWhite Γ τ (e i) (grid j))
  let v (l : JetLeg × Q[Γ]) := if black l then blackVector (idx l) else whiteVector (idx l)
  have hf (l : JetLeg × Q[Γ]) : F (v l) = field l := by
    simpa only [F, field, v, black, decide_eq_true_eq, idx, Function.comp_apply] using
      finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid e l
  have hread (coeff : I → ℂ) :
      ExteriorAlgebra.map F (∑ i, coeff i • ((word i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod)
        = read coeff := by
    simp only [read, map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, hf]
  have H := witnessEndpoint_shellGridLogOrder_hasDerivAt_markedBBF Γ τ hτ g grid e
    LinearMap.id word ordinary marked black idx idx heven r
  dsimp only at H
  simp only [← hread]
  refine H.congr_deriv (congrArg (fun x : Algebra d => (((r + 1).factorial : ℂ)⁻¹) • x) ?_)
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro j _
  refine congrArg (fun x : Algebra d => (∏ i, if i = j then marked (u i) else ordinary (u i)) • x) ?_
  let words := word ∘ u
  let label := firstTreeInputSlotLabel words
  change finiteVolumeBBFWordPolynomial pairing (firstTreeInputWordFamily words) (black ∘ label)
    (idx ∘ label) (idx ∘ label) (fun i => F (v (label i))) = K u
  exact congrArg (finiteVolumeBBFWordPolynomial pairing (firstTreeInputWordFamily words)
    (black ∘ label) (idx ∘ label) (idx ∘ label)) (funext fun i => hf (label i))

set_option backward.isDefEq.respectTransparency false in
/-- The actual compensated ultraviolet polynomial and the physical
insertion form a single list of quotient words for the bare matching
annulus. The only marked words are the flavour-decorated monomials of
the insertion, with the coefficients used by the anchored lift. The
vacuum coefficient of the marked logarithm is included
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMatchedDispersion.bareMarkedLogOrder_hasDerivAt_signedBBF_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ξ : Ξ) (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (c : ℝ) {n k d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k)
    (hY : SpatialKernelColourBalanced outQ Y) (r : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let g := criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let a (i : FiniteVolumeBBFGrid Γ) := witnessMovingCompensatingJet
      (sourceFastSetup S.family S.member) (torusFirstStepActualModeMomentum y i.2⁻¹)
    let moment := firstSourceExternalMomentSeries
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
      (witnessSpatialInteraction D β ξ hT cut y c out)
    let U := firstSourceOrdinaryLogCoefficient moment
    (∀ B, Summable (fun j => ‖(monomialBasis n).coord B (U j)‖)) →
    let W := ∑' j, U j
    let W₀ := W - grassmannScalarPart n W • 1
    let V := ExteriorAlgebra.map
      (lastModeSpatialGridMap y (c / rW) (c * rW) out grid p) W₀ +
        bilinearForm d (Matrix.diagonal (a ∘ grid))
    let Qgrid := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW outQ grid p) Y
    let I := (WitnessBareSiteWords n ⊕ (FiniteVolumeBBFGrid Γ × Q[Γ] × Q[Γ])) ⊕
      WitnessBareSiteWords k
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim (Sum.elim (witnessBareSiteWord out) fun i =>
        [((jetBlackLabel i.1.1, JetMultiIndex.zero), i.2.1),
         ((jetWhiteLabel i.1.1, JetMultiIndex.zero), i.2.2)]) (witnessBareSiteWord outQ)
    let volume : ℂ := Fintype.card Q[Γ]
    let ordinary : I → ℂ := Sum.elim
      (Sum.elim (witnessBareSiteCoefficient y (c / rW) (c * rW) out W₀)
        (fun i => a i.1 / volume * ((i.1.2 i.2.1)⁻¹ * i.1.2 i.2.2))) (fun _ => 0)
    let marked : I → ℂ := Sum.elim (fun _ => 0) (witnessBareSiteCoefficient y rB rW outQ Y)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let field (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let e := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    let idx := e.symm ∘ finiteVolumeBBFSiteLeg Γ
    let pairing := Matrix.of fun l m => finiteVolumeBBFGridPairing Γ τ g (e l) (e m)
    let K (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial pairing (firstTreeInputWordFamily words)
        (black ∘ label) (idx ∘ label) (idx ∘ label) (field ∘ label)
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid g) LinearMap.id (V + t • Qgrid) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ u : Fin (r + 1) → I, ∑ j : Fin (r + 1),
        (∏ i, if i = j then marked (u i) else ordinary (u i)) • K u) 0 := by
  intro Γ p τ g rB rW a moment U hsum W W₀ V Qgrid I word volume ordinary marked
    black field e idx pairing K
  have hW : GrassmannEven W := by
    intro B hB
    let coeff := ((monomialBasis n).coord B).toContinuousLinearMap
    have hconverge := (firstSourceExternal_norm_summable_of_coordinates U hsum).of_norm.hasSum
    have hzero (j : ℕ) : coeff (U j) = 0 :=
      (witnessEndpoint_even_of_colourBalanced out (U j)
        (S.ultravioletLogCoefficient_colourBalanced β ξ hT cut c out j)) B hB
    change coeff W = 0
    have hm : HasSum (fun j => coeff (U j)) (coeff W) := hconverge.map coeff coeff.continuous
    exact hm.unique (by simp only [hzero, hasSum_zero])
  let read (coeff : I → ℂ) : Algebra d :=
    ∑ i, coeff i • ((word i).map (fun l => ExteriorAlgebra.ι ℂ (field l))).prod
  have hW₀ : GrassmannEven W₀ := by
    rw [show W₀ = W + (-grassmannScalarPart n W) • 1 by simp [W₀, sub_eq_add_neg]]
    have hone : GrassmannEven (1 : Algebra n) := by
      intro U hU
      have hne : U ≠ ∅ := fun he => hU (he.symm ▸ (show Even ((∅ : Finset (Fin (2 * n))).card) by simp))
      rw [← monomialBasis_empty n, Module.Basis.repr_self_apply, ite_eq_right hne.symm]
    exact hW.add (GrassmannEven.smul hone _)
  have hV : read ordinary = V := by
    simp only [read, I, Fintype.sum_sum_type, Fintype.sum_prod_type, ordinary, word, Sum.elim_inl,
      Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← witnessBareSiteWords_readout y (c / rW) (c * rW) out grid p W₀ hW₀]
    have hdiag := (lastModeGridDiagonal_eq_sitePairs Γ τ grid a).symm
    simp only [FiniteVolumeBBFGrid, Fintype.sum_prod_type] at hdiag
    exact congrArg (_ + ·) hdiag
  have hQ : read marked = Qgrid := by
    simp only [read, I, Fintype.sum_sum_type, marked, word, Sum.elim_inl, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero, zero_add]
    exact (witnessBareSiteWords_readout y rB rW outQ grid p Y
      (witnessEndpoint_even_of_colourBalanced outQ Y hY)).symm
  have heven (i : I) : Even (word i).length := by
    rcases i with (i | i) | i
    · exact witnessBareSiteWord_even out i
    · exact (show Even 2 from ⟨1, rfl⟩)
    · exact witnessBareSiteWord_even outQ i
  have hτ (ω : Fin 2) (x : ℤ × ℤ) : ‖τ ω x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ω) (p ω) x *
      (torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm,
      inv_one, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [← hV, ← hQ]
  exact witnessBareSiteWords_signedBBF Γ τ hτ g grid e word ordinary marked heven r

end TiltedIsing.Impl.Transfer
