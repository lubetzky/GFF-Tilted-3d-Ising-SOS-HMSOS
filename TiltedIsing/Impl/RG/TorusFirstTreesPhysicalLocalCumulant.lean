-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLocalConnectedPiece
public import TiltedIsing.Impl.RG.TorusFirstTreesGaugeCumulant
import Mathlib.Tactic

/-! # Exact local gauge on original torus pairs -/

public section
open Classical
namespace TiltedIsing.Impl.RG

open Lozenge Grassmann Dimers

/-- The remaining external gauge after the two input phases cancel
the twist on each complete edge pair. -/
@[expose] noncomputable def torusFirstTreesLocalOutputGauge
    (y : Fin 3 → ℂ) (z : HexVertex) : ℂ :=
  let t := torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates z.1)
  if z.2 then t⁻¹ * (torusFirstStepModeGauge y)⁻¹ else t

/-- The actual original labels in a local finite chart, before the
vertex gauge is removed. Only the position of each occurrence is
projected, so the labelled pair order is unchanged. -/
@[expose] noncomputable def torusFirstTreesLocalPeriodicField {T : RGTorusShape} {n d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (p : Fin n × Bool) : GeneratorSpace n × GeneratorSpace d :=
  let Γ := torusFirstStepModePeriodLattice T
  let R := torusFirstStepModeCoordinates
  let E (z : HexCoord) := torusFirstStepActualExternalQuotientValue (T := T) D y 0
    (↑(R z) : HexCoord ⧸ Γ)
  if p.2 then (whiteVector p.1, fun j =>
    if (out j).2 then -(rB : ℂ) * E ((out j).1 - site p.1) else 0)
  else (blackVector p.1, fun j =>
    if (out j).2 then 0 else (rW : ℂ) * E (site p.1 - (out j).1))

private theorem localPeriodicField_gauge {T : RGTorusShape} {n d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (p : Fin n × Bool) :
    let R := torusFirstStepModeCoordinates
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    let b i := torusFirstTreesWhiteSiteGauge y (site i)
    let w i := torusFirstTreesBlackSiteGauge y (site i)
    let a j := torusFirstTreesLocalOutputGauge y (out j)
    let F := firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
      (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) 0)
    ((torusFirstTreesFastDiagonalGauge b w).prodMap LinearMap.id)
      (torusFirstTreesLocalPeriodicField (T := T) D y site out rB rW p) =
      (if p.2 then w p.1 else b p.1) •
        ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prodMap (gaussianDiagonalScale a))
          (torusFirstTreesLocalConnectedField (R ∘ site)
            (fun i => (R (out i).1,(out i).2)) rB rW F p) := by
  intro R Γ τ b w a F
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  have hE (x z : HexCoord) :
      torusFirstStepActualExternalQuotientValue (T := T) D y 0
        (↑(R (x-z)) : HexCoord ⧸ Γ) =
        (τ (R x))⁻¹ * τ (R z) * F (R x - R z) := by
    have h := torusFirstTrees_actualExternalPair_eq_gaugedLocalImage (T := T) D y 0 x z
    dsimp only at h
    rw [map_sub] at h
    simpa only [F, R, map_sub] using h
  rcases p with ⟨i,v⟩
  cases v
  · apply Prod.ext
    · simp [torusFirstTreesLocalPeriodicField, torusFirstTreesLocalConnectedField]
    · funext j
      by_cases h : (out j).2 = true
      · simp [torusFirstTreesLocalPeriodicField, torusFirstTreesLocalConnectedField,
          gaussianDiagonalScale, h]
      · simp only [torusFirstTreesLocalPeriodicField, torusFirstTreesLocalConnectedField,
          Bool.false_eq_true, ite_false, LinearMap.prodMap_apply, Prod.smul_snd,
          gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, h]
        simp only [LinearMap.id_apply, h, ite_false, Function.comp_apply]
        change (rW : ℂ) * torusFirstStepActualExternalQuotientValue D y 0
          (↑(R (site i-(out j).1)) : HexCoord ⧸ Γ) =
          b i * (a j * ((rW : ℂ) * F (R (site i)-R (out j).1)))
        rw [hE]
        have ha : a j = τ (R (out j).1) := by simp [a, torusFirstTreesLocalOutputGauge, h, τ, R]
        rw [ha]
        change (rW : ℂ) * _ = (τ (R (site i)))⁻¹ * _
        ring
  · apply Prod.ext
    · simp [torusFirstTreesLocalPeriodicField, torusFirstTreesLocalConnectedField]
    · funext j
      by_cases h : (out j).2 = true
      · simp only [torusFirstTreesLocalPeriodicField, torusFirstTreesLocalConnectedField,
          ite_true, LinearMap.prodMap_apply, Prod.smul_snd, gaussianDiagonalScale,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, h]
        simp only [LinearMap.id_apply, h, ite_true, Function.comp_apply]
        change -(rB : ℂ) * torusFirstStepActualExternalQuotientValue D y 0
          (↑(R ((out j).1-site i)) : HexCoord ⧸ Γ) =
          w i * (a j * (-(rB : ℂ) * F (R (out j).1-R (site i))))
        rw [hE]
        have ha : a j = (τ (R (out j).1))⁻¹ * (torusFirstStepModeGauge y)⁻¹ := by
          simp [a, torusFirstTreesLocalOutputGauge, h, τ, R]
        rw [ha]
        change _ = (torusFirstStepModeGauge y * τ (R (site i))) * _
        field_simp [hg]
      · simp [torusFirstTreesLocalPeriodicField, torusFirstTreesLocalConnectedField,
          gaussianDiagonalScale, h]

private theorem pairList_prod_flatMap {E V A : Type*} [Monoid A]
    (es : List E) (b w : E → V) (x : V → A) :
    (es.map (fun e => x (b e) * x (w e))).prod =
      ((es.flatMap fun e => [b e,w e]).map x).prod := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih, mul_assoc]

private theorem list_prod_scaled {E A : Type*} [Ring A] [Algebra ℂ A]
    (es : List E) (c : E → ℂ) (x : E → A) :
    (es.map (fun e => c e • x e)).prod = (es.map c).prod • (es.map x).prod := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- An actual locally reindexed connected piece is the common chart
piece with the twisted-image fast and slow kernels. The projection
affects neither the ordered tuple nor the ordered original pairs.
The displayed output gauge is the only phase left after all input
coefficients are put in the planar orientation convention. -/
theorem torusFirstTrees_localPeriodicCumulant_eq {T : RGTorusShape} {n d r : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (hadj : ∀ v e, e ∈ edges v →
      honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)))
    (U : Finset (Fin (2*d))) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let V := torusFirstTreesLocalPeriodicField (T := T) D y site out rB rW
    let k (e : Fin n × Fin n) := rgBerezinEdgeCoefficient T D.cutoff.weights y
      (rgPlanarEdgeOrbit T (blackVertex (site e.1),whiteVertex (site e.2)))
    let K (e : Fin n × Fin n) := (planeEdgeWeight D.cutoff.weights (site e.1) (site e.2) : ℂ)
    let X v : GaussianExternalAlgebra n d := coef v • ((edges v).map fun e =>
      k e • (ExteriorAlgebra.ι ℂ (V (e.1,true)) * ExteriorAlgebra.ι ℂ (V (e.2,false)))).prod
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        (↑(site i - site j) : HexCoord ⧸ rgPeriodLattice T.basis)
    let word v := (edges v).flatMap fun e => [(e.1,true),(e.2,false)]
    let coeff v := coef v * ((edges v).map K).prod
    let g := firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
      (firstIntegrationFastKernel D.cutoff)
    let E := firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
      (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) 0)
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X) =
      (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j)) *
        torusFirstTreesLocalConnectedPiece (R ∘ site) (fun i => (R (out i).1,(out i).2)) rB rW
          word coeff g E U := by
  intro Γ τ R V k K X C word coeff g E
  let b i := torusFirstTreesWhiteSiteGauge y (site i)
  let w i := torusFirstTreesBlackSiteGauge y (site i)
  let a j := torusFirstTreesLocalOutputGauge y (out j)
  let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => g (R (site i) - R (site j))
  let L := torusFirstTreesLocalConnectedField (R ∘ site)
    (fun i => (R (out i).1,(out i).2)) rB rW E
  have hC : C = Matrix.of (fun i j => b i * G i j * w j) := by
    ext i j
    have h := torusFirstTrees_actualFastPair_eq_gaugedLocalImage (T := T) D y (site j) (site i)
    dsimp only at h
    rw [map_sub] at h
    simpa only [C, Matrix.of_apply, b, w, G, g, R, mul_right_comm] using h
  have hK v (e : Fin n × Fin n) (he : e ∈ edges v) : k e * (w e.1 * b e.2) = K e := by
    obtain ⟨j,hj⟩ := (honeycomb_adj_black_iff (site e.1) _).mp (hadj v e he)
    have h := torusFirstTrees_projectedEdgeCoefficient_mul_siteGauges T D y hy₀ hy₁ hy₂ (site e.1) j
    dsimp only at h
    have hj' : site e.2 = honeycombNeighborCoord (site e.1) j := congrArg Prod.fst hj
    rw [← hj'] at h
    exact h
  let Y (v : Fin r) : GaussianExternalAlgebra n d := coef v • ((edges v).map fun e =>
    K e • (ExteriorAlgebra.ι ℂ (L (e.1,true)) * ExteriorAlgebra.ι ℂ (L (e.2,false)))).prod
  have h : (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (Matrix.of fun i j => b i * G i j * w j) X) =
      (∏ j ∈ U, a j) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant G Y) :=
    torusFirstTrees_localPairedCumulant_of_fieldGauges G b w a edges coef
      (fun e => V (e.1,true)) (fun e => V (e.2,false))
      (fun e => L (e.1,true)) (fun e => L (e.2,false))
      (fun e => w e.1) (fun e => b e.2) k K U
      (fun _ e _ => localPeriodicField_gauge (T := T) D y site out rB rW (e.1,true))
      (fun _ e _ => localPeriodicField_gauge (T := T) D y site out rB rW (e.2,false)) hK
  let Z (v : Fin r) : GaussianExternalAlgebra n d :=
    torusFirstTreesLocalConnectedInput (R ∘ site) (fun i => (R (out i).1,(out i).2))
      rB rW (word v) (coeff v) E
  have hYZ : Y = Z := by
    funext v
    change (coef v • ((edges v).map fun e => K e •
      (ExteriorAlgebra.ι ℂ (L (e.1,true)) * ExteriorAlgebra.ι ℂ (L (e.2,false)))).prod) =
      coeff v • ((word v).map fun e => ExteriorAlgebra.ι ℂ (L e)).prod
    rw [list_prod_scaled, smul_smul, pairList_prod_flatMap (edges v)
      (fun e => (e.1,true)) (fun e => (e.2,false)) (fun e => ExteriorAlgebra.ι ℂ (L e))]
  rw [← hC, hYZ] at h
  exact h

end TiltedIsing.Impl.RG
