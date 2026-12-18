-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalLocalCumulant
public import TiltedIsing.Impl.RG.TorusFirstTreesActualSpatialWords
import Mathlib.Tactic

/-! # Reindex actual torus words through their planar vertex chart -/

public section
open Classical Filter
namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped BigOperators Topology

private theorem list_paired_scale {I A : Type*} [Ring A] [Algebra ℂ A]
    (es : List I) (c : I → ℂ) (x : I → A) :
    (es.map (fun e => c e • x e)).prod = (es.map c).prod • (es.map x).prod := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

private theorem list_of_projected_pair_word {T : RGTorusShape} {n : ℕ}
    (site : Fin n → HexCoord) (e : Fin n × Fin n)
    (he : honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2))) :
    let ix (i : Fin n) := (rgBerezinCoordinateIndex T).symm
      (↑(site i) : HexCoord ⧸ rgPeriodLattice T.basis)
    torusFirstTreesPatternEdgeWord (rgPlanarEdgeOrbit T
      (blackVertex (site e.1),whiteVertex (site e.2))) =
      [(ix e.1,0),(ix e.2,1)] := by
  intro ix
  have hw : rgBerezinWhiteEndpoint (rgPlanarEdgeOrbit T
      (blackVertex (site e.1),whiteVertex (site e.2))) =
      quotientHex (rgPeriodLattice T.basis) (whiteVertex (site e.2)) := by
    unfold rgBerezinWhiteEndpoint rgTorusEdgeWhiteEndpoint rgPlanarEdgeOrbit
    change quotientNeighbor _ (quotientHex _ (blackVertex (site e.1))) _ = _
    rw [quotientNeighbor_mk, lozengeNeighbor_edgeOrientation he]
  unfold torusFirstTreesPatternEdgeWord
  rw [hw]
  rfl

private theorem exterior_paired_commute {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a b c d : M) :
    Commute (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b)
      (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) := by
  let u : Fin 2 → M := ![a,b]
  let v : Fin 2 → M := ![c,d]
  have hu : ExteriorAlgebra.ιMulti ℂ 2 u =
      ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b := by
    simp [u, ExteriorAlgebra.ιMulti_succ_apply]
  have hv : ExteriorAlgebra.ιMulti ℂ 2 v =
      ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d := by
    simp [v, ExteriorAlgebra.ιMulti_succ_apply]
  rw [← hu, ← hv]
  show ExteriorAlgebra.ιMulti ℂ 2 u * ExteriorAlgebra.ιMulti ℂ 2 v =
    ExteriorAlgebra.ιMulti ℂ 2 v * ExteriorAlgebra.ιMulti ℂ 2 u
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm]
  norm_num

/-- Permuting complete even pairs preserves their exterior product. -/
theorem torusFirstTrees_paired_list_perm {E M : Type*} [AddCommGroup M] [Module ℂ M]
    (b w : E → M) {s t : List E} (h : s.Perm t) :
    (s.map (fun e => ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e))).prod =
      (t.map (fun e => ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e))).prod := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [ih]
  | swap e f l =>
    simp only [List.map_cons, List.prod_cons]
    let x := ExteriorAlgebra.ι ℂ (b f) * ExteriorAlgebra.ι ℂ (w f)
    let y := ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e)
    change x * (y * _) = y * (x * _)
    have hxy : x * y = y * x := (exterior_paired_commute (b f) (w f) (b e) (w e)).eq
    rw [← mul_assoc x y, ← mul_assoc y x, hxy]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A chosen ordered lift of the original torus edge list gives the
same exterior-valued coefficient on the local chart. The covariance
restriction is exact even when several labels lift the same site. -/
theorem torusFirstTrees_physicalSiteCumulant_eq_localPeriodic_of_edges
    {T : RGTorusShape} {n d r : ℕ} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (P : Fin r → RGTorusPattern T)
    (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (hadj : ∀ v e, e ∈ edges v →
      honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)))
    (hproj : ∀ v, ((edges v).map (fun e => rgPlanarEdgeOrbit T
      (blackVertex (site e.1),whiteVertex (site e.2)))).Perm (P v).val.toList) :
    let Γ := rgPeriodLattice T.basis
    let V := torusFirstTreesLocalPeriodicField (T := T) D y site out rB rW
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        (↑(site i - site j) : HexCoord ⧸ Γ)
    let k e := rgBerezinEdgeCoefficient T D.cutoff.weights y
      (rgPlanarEdgeOrbit T (blackVertex (site e.1),whiteVertex (site e.2)))
    let X v : GaussianExternalAlgebra n d := coef v • ((edges v).map fun e =>
      k e • (ExteriorAlgebra.ι ℂ (V (e.1,true)) * ExteriorAlgebra.ι ℂ (V (e.2,false)))).prod
    gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
      (fun v => torusFirstTreesPhysicalSiteInput D y rB rW (quotientHex Γ ∘ out)
        (P v) (coef v * ∏ e ∈ (P v).val, rgBerezinEdgeCoefficient T D.cutoff.weights y e)) =
      gaussianCovarianceJointCumulant C X := by
  intro Γ V C k X
  let π := QuotientAddGroup.mk' Γ
  let ix (i : Fin n) := (rgBerezinCoordinateIndex T).symm (π (site i))
  let J := gaussianExternalGeneratorMap (d := d) ix ix
  let G := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
  have hC : G.submatrix ix ix = C := by
    ext i j
    simp only [Matrix.submatrix_apply, G, torusFirstTreesPhysicalSiteCovariance, Matrix.of_apply,
      ix, Equiv.apply_symm_apply]
    change torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        (π (site i) - π (site j)) =
      torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y (π (site i - site j))
    rw [map_sub]
  have hfield (i : Fin n) (b : Bool) : J (V (i,b)) =
      torusFirstTreesPhysicalSiteVector T D y rB rW (quotientHex Γ ∘ out)
        (ix i, if b then 0 else 1) := by
    let Γm := torusFirstStepModePeriodLattice T
    have hmode (x : HexCoord) : (torusFirstStepModeQuotientEquiv T) (↑x : HexCoord ⧸ Γ) =
        (↑(torusFirstStepModeCoordinates x) : HexCoord ⧸ Γm) :=
      torusFirstStepModeQuotientEquiv_mk T x
    have hsub (x z : HexCoord) : (↑(x-z) : HexCoord ⧸ Γm) = (↑x : HexCoord ⧸ Γm) - ↑z :=
      map_sub (QuotientAddGroup.mk' Γm) x z
    have hidx : rgBerezinCoordinateIndex T (ix i) = (↑(site i) : HexCoord ⧸ Γ) := Equiv.apply_symm_apply _ _
    cases b
    · apply Prod.ext
      · simp [V, torusFirstTreesLocalPeriodicField, torusFirstTreesPhysicalSiteVector,
          J, gaussianExternalGeneratorMap]
      · funext j
        simp only [V, torusFirstTreesLocalPeriodicField, torusFirstTreesPhysicalSiteVector, J,
          gaussianExternalGeneratorMap, LinearMap.prodMap_apply, Prod.snd, Bool.false_eq_true,
          ite_false, one_ne_zero, LinearMap.id_apply, Function.comp_apply, quotientHex, hidx]
        simp only [map_sub, hmode, hsub]
        cases (out j).2 <;> rfl
    · apply Prod.ext
      · simp [V, torusFirstTreesLocalPeriodicField, torusFirstTreesPhysicalSiteVector,
          J, gaussianExternalGeneratorMap]
      · funext j
        simp only [V, torusFirstTreesLocalPeriodicField, torusFirstTreesPhysicalSiteVector, J,
          gaussianExternalGeneratorMap, LinearMap.prodMap_apply, Prod.snd, ite_true,
          LinearMap.id_apply, Function.comp_apply, quotientHex, hidx]
        simp only [map_sub, hmode, hsub]
  have h := gaussianCovarianceJointCumulant_naturality G ix ix X
  rw [hC] at h
  refine Eq.trans ?_ h
  congr 1
  funext v
  let field := torusFirstTreesPhysicalSiteVector T D y rB rW (quotientHex Γ ∘ out)
  let orbit (e : Fin n × Fin n) := rgPlanarEdgeOrbit T
    (blackVertex (site e.1),whiteVertex (site e.2))
  let bfield (e : RGTorusEdgeOrbit T) :=
    field ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1, 0)
  let wfield (e : RGTorusEdgeOrbit T) :=
    field ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1, 1)
  let pairf (e : RGTorusEdgeOrbit T) :=
    ExteriorAlgebra.ι ℂ (bfield e) * ExteriorAlgebra.ι ℂ (wfield e)
  let val (e : Fin n × Fin n) :=
    ExteriorAlgebra.ι ℂ (field (ix e.1,0)) * ExteriorAlgebra.ι ℂ (field (ix e.2,1))
  have hpair (e : Fin n × Fin n) (he : e ∈ edges v) : pairf (orbit e) = val e := by
    have hp := list_of_projected_pair_word (T := T) site e (hadj v e he)
    dsimp only at hp
    have h := congrArg (fun l => (l.map fun i => ExteriorAlgebra.ι ℂ (field i)).prod) hp
    simpa [pairf, orbit, val, torusFirstTreesPatternEdgeWord, bfield, wfield, ix, π] using h
  have hword : ((torusFirstTreesPatternWord (P v)).map
      (fun p => ExteriorAlgebra.ι ℂ (field p))).prod =
      ((edges v).map val).prod := by
    unfold torusFirstTreesPatternWord
    have he (es : List (RGTorusEdgeOrbit T)) :
        ((es.flatMap torusFirstTreesPatternEdgeWord).map
          (fun p => ExteriorAlgebra.ι ℂ (field p))).prod = (es.map pairf).prod := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp [torusFirstTreesPatternEdgeWord, bfield, wfield, pairf, ← ih, mul_assoc]
    rw [he]
    refine (torusFirstTrees_paired_list_perm bfield wfield (hproj v).symm).trans ?_
    change (((edges v).map orbit).map pairf).prod = _
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left hpair)
  have hprod : (List.map k (edges v)).prod =
      ∏ e ∈ (P v).val, rgBerezinEdgeCoefficient T D.cutoff.weights y e := by
    let K := rgBerezinEdgeCoefficient T D.cutoff.weights y
    calc
      _ = (((edges v).map orbit).map K).prod := by rw [List.map_map]; rfl
      _ = _ := by rw [List.Perm.prod_eq ((hproj v).map K), Finset.prod_map_toList]
  unfold torusFirstTreesPhysicalSiteInput
  change _ • ((torusFirstTreesPatternWord (P v)).map
    (fun p => ExteriorAlgebra.ι ℂ (field p))).prod = ExteriorAlgebra.map J (X v)
  rw [hword]
  dsimp only [X]
  rw [map_smul, map_list_prod]
  simp only [List.map_map, Function.comp_def, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
  rw [list_paired_scale, hprod, smul_smul]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro e _
  have hb : J (V (e.1,true)) = field (ix e.1,0) := hfield e.1 true
  have hw : J (V (e.2,false)) = field (ix e.2,1) := hfield e.2 false
  rw [hb, hw]

/-- Removing the local output gauge preserves the coefficient norm, at
all twists and all output supports. -/
theorem torusFirstTrees_localOutputGauge_norm
    (y : Fin 3 → ℂ) (z : HexVertex) : ‖torusFirstTreesLocalOutputGauge y z‖ = 1 := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  unfold torusFirstTreesLocalOutputGauge
  split_ifs <;> simp [norm_mul, norm_inv, hg, torusFirstStepOrientationCharacter_norm]

/-- Uniform convergence on a fixed finite projected tuple, with the
actual original torus connected coefficient on the left. The exact
local lift is used to remove the twist factor on the output monomial.
The scalar stability input is discharged by admissibility on the
common rooted index. -/
theorem torusFirstTrees_projectedPairedCumulant_uniform_of_localChart
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    {n d r : ℕ} (D : TorusFirstStepCutoff)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (P : ∀ m, Fin r → RGTorusPattern (T m))
    (edges : Fin r → List (Fin n × Fin n)) (coef : ℕ → Fin r → ℂ) (limit : Fin r → ℂ)
    (hcoef : ∀ᶠ m : ℕ in atTop, coef m = limit)
    (hadj : ∀ v e, e ∈ edges v → honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)))
    (hproj : ∀ᶠ m : ℕ in atTop, ∀ v, ((edges v).map (fun e => rgPlanarEdgeOrbit (T m)
      (blackVertex (site e.1),whiteVertex (site e.2)))).Perm (P m v).val.toList)
    (U : Finset (Fin (2*d))) (ε : ℝ) (hε : 0 < ε) :
    let R := torusFirstStepModeCoordinates
    let word v := (edges v).flatMap fun e => [(e.1,true),(e.2,false)]
    let K v := ((edges v).map (fun e => (Dimers.planeEdgeWeight D.cutoff.weights (site e.1) (site e.2) : ℂ))).prod
    let g := firstIntegrationFastKernel D.cutoff
    let E := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) 0
    ∃ N : ℕ, ∀ m ≥ N, ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let Γ := rgPeriodLattice (T m).basis
      let C := torusFirstTreesPhysicalSiteCovariance (T m) D.cutoff y
      let X v := torusFirstTreesPhysicalSiteInput D y rB rW (quotientHex Γ ∘ out)
        (P m v) (coef m v * ∏ e ∈ (P m v).val, rgBerezinEdgeCoefficient (T m) D.cutoff.weights y e)
      let phase := ∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j)
      ‖phase⁻¹ * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X) -
        torusFirstTreesLocalConnectedPiece (R ∘ site) (fun i => (R (out i).1,(out i).2))
          rB rW word (fun v => limit v * K v) g E U‖ < ε := by
  intro R word K g E
  let family := torusFirstTreesAdmissibleModeTorusFamily A T hT hscale
  obtain ⟨N, hN⟩ := torusFirstTrees_localConnectedPiece_uniform D family
    (R ∘ site) (fun i => (R (out i).1,(out i).2)) rB rW word
    (fun m v => coef m v * K v) (fun v => limit v * K v)
    (hcoef.mono fun _ h => by rw [h]) U ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp hproj
  refine ⟨max N M, ?_⟩
  intro m hm y hy₀ hy₁ hy₂ Γ C X phase
  have he := torusFirstTrees_physicalSiteCumulant_eq_localPeriodic_of_edges D y site out rB rW
    (P m) edges (coef m) hadj (hM m ((le_max_right _ _).trans hm))
  have hg := torusFirstTrees_localPeriodicCumulant_eq (T := T m) D y hy₀ hy₁ hy₂
    site out rB rW edges (coef m) hadj U
  dsimp only at he hg
  have hphase : phase ≠ 0 := by
    have h : ‖phase‖ = 1 := by
      dsimp only [phase]
      simp only [norm_prod, torusFirstTrees_localOutputGauge_norm, Finset.prod_const_one]
    exact norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  rw [show gaussianCovarianceJointCumulant C X = _ from he, hg]
  rw [← mul_assoc, inv_mul_cancel₀ hphase, one_mul]
  let τ := torusFirstStepOrientationCharacter y
  let L := torusFirstStepModePeriodLattice (T m)
  let θ : AddChar (family.lattice m) ℂ := (τ⁻¹).compAddMonoidHom L.subtype
  have hθ (z : family.lattice m) : ‖θ z‖ = 1 := by
    change ‖τ (-z.val)‖ = 1
    exact torusFirstStepOrientationCharacter_norm y (-z.val)
  exact hN m ((le_max_left _ _).trans hm) θ hθ

end TiltedIsing.Impl.RG
