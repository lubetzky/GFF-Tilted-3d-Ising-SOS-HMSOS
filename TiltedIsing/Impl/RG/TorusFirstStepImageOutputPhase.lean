-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointCoordinates
public import TiltedIsing.Impl.RG.FirstTreesExternalWords
public import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarChartCumulant
import Mathlib.Tactic

/-! # The output phases of a row and its lift (part of step (c))

The principal-image comparison of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) matches the torus row phase with the planar bulk row at every lift
of the output legs. On the torus side the row carries `torusFirstStepImageTorusRowPhase`
(colour signs, the local gauge at the coset representatives of the legs, the root
correction and the exterior sign of the row) and the zero external images carry
the inverse local gauge of each LIFTED leg and the planar output sign of its
window label (`torusFirstStep_externalZeroImagePhase_eq_slotPhase`,
`torusFirstStep_projectedSummand_planarLift`). On the planar side the bulk value
carries the boundary characters of the lift (`torusFirstStepImageTwist`) and the
ordering and support signs of the lifted occurrences.

* `monomialCoord_word_eq_sign`: the exterior word of distinct generators is a
  permutation sign times the basis monomial of its support.
* `initialEndpoint_orderingSign_window`: the ordering sign of the occurrences
  of window labels is the window coordinate sign times the support sign.
* `torusFirstStep_outputPhase_identity`: the torus row phase, the two exterior
  coordinate signs, the inverse gauges of the lifted legs and their planar
  output signs multiply to the boundary characters of the lift times the
  ordering and support signs of the lifted occurrences.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **Exterior words of distinct generators.** The exterior product of distinct
generators of `GeneratorSpace d` is a permutation sign times the monomial basis
element of their support. -/
theorem monomialCoord_word_eq_sign {d t : ℕ} (f : Fin t → Fin (2 * d))
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin t),
      ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin (2 * d))) ∘ f) =
        (σ.sign : ℂ) • monomialBasis d (Finset.univ.image f) := by
  classical
  have hcard : (Finset.univ.image f).card = t := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let σ : Equiv.Perm (Fin t) :=
    (Finset.orderIsoOfFin (Finset.univ.image f) hcard).toEquiv.trans
      ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective f hf).symm)
  have hs : ExteriorAlgebra.ιMulti ℂ t
      (((Pi.basisFun ℂ (Fin (2 * d))) ∘ f) ∘ σ) =
        monomialBasis d (Finset.univ.image f) := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ (Fin (2 * d))) hcard,
      ExteriorAlgebra.ιMulti_family, Function.comp_assoc]
    apply congrArg (fun v : Fin t → GeneratorSpace d => ExteriorAlgebra.ιMulti ℂ t v)
    funext i
    apply congrArg ((Pi.basisFun ℂ (Fin (2 * d))) : Fin (2 * d) → GeneratorSpace d)
    simp [σ, Equiv.apply_ofInjective_symm]
    try rfl
  rw [AlternatingMap.map_perm] at hs
  refine ⟨σ, ?_⟩
  have hsq : ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hs' : ((σ.sign : ℤ) : ℂ) •
      ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin (2 * d))) ∘ f) =
        monomialBasis d (Finset.univ.image f) := by
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using hs
  rw [← hs', smul_smul]
  change _ = (((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ)) • _
  rw [hsq, one_smul]

/-- The coordinate sign of the exterior word of distinct generators squares to one. -/
theorem monomialCoord_word_sq {d t : ℕ} (f : Fin t → Fin (2 * d)) (hf : Function.Injective f) :
    (monomialBasis d).coord (Finset.univ.image f)
        (ExteriorAlgebra.ιMulti ℂ t (fun i => Pi.single (f i) 1)) ^ 2 = 1 := by
  obtain ⟨σ, hσ⟩ := monomialCoord_word_eq_sign f hf
  have hb : (fun i => (Pi.single (f i) 1 : Fin (2 * d) → ℂ)) =
      (Pi.basisFun ℂ (Fin (2 * d))) ∘ f := by
    funext i
    simp [Pi.basisFun_apply]
  rw [hb, hσ, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

/-- The planar output sign of a window label of an occurrence of colour flag `b`. -/
theorem torusFirstTreesPlanarOutputSign_of_windowOutput (sites : ℕ ≃ (ℤ × ℤ)) {d : ℕ}
    (k : Fin (2 * d)) (x : HexVertex)
    (h : firstTreeWindowOutput sites d k = firstTreePlanarOccurrence x) :
    torusFirstTreesPlanarOutputSign k = if x.2 then 1 else -1 := by
  have h1 := congrArg Prod.fst h
  unfold firstTreeWindowOutput firstTreePlanarOccurrence at h1
  unfold torusFirstTreesPlanarOutputSign
  by_cases hlt : k.val < d <;> cases hc : x.2 <;> simp_all

variable [LinearOrder FieldOccurrence]

/-- **Ordering signs of window occurrences.** For distinct window labels `g`, the
ordering sign of their occurrences is the window coordinate sign of `g` times the
ordering sign of the increasing window tuple of their support. -/
theorem initialEndpoint_orderingSign_window (sites : ℕ ≃ (ℤ × ℤ)) {d t : ℕ}
    (g : Fin t → Fin (2 * d)) (hg : Function.Injective g) :
    initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ g) =
      (monomialBasis d).coord (Finset.univ.image g)
          (ExteriorAlgebra.ιMulti ℂ t (fun i => Pi.single (g i) 1)) *
        initialEndpoint_orderingSign
          (initialEndpoint_windowTuple sites d (Finset.univ.image g)) := by
  obtain ⟨σ, hσ⟩ := monomialCoord_word_eq_sign g hg
  have hb : (fun i => (Pi.single (g i) 1 : Fin (2 * d) → ℂ)) =
      (Pi.basisFun ℂ (Fin (2 * d))) ∘ g := by
    funext i
    simp [Pi.basisFun_apply]
  have hcoord : (monomialBasis d).coord (Finset.univ.image g)
      (ExteriorAlgebra.ιMulti ℂ t (fun i => Pi.single (g i) 1)) = (σ.sign : ℂ) := by
    rw [hb, hσ, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [hcoord]
  have hv : Function.Injective (firstTreeWindowOutput sites d ∘ g) :=
    (firstTreeWindowOutput_injective sites d).comp hg
  have hmap := congrArg (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d)) hσ
  rw [map_smul, initialEndpoint_windowMonomial, ExteriorAlgebra.map_apply_ιMulti, smul_smul] at hmap
  have hword : (⇑(initialEndpoint_windowGeneratorMap sites d) ∘
      ((Pi.basisFun ℂ (Fin (2 * d))) ∘ g)) =
      (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)) ∘
        (firstTreeWindowOutput sites d ∘ g) := by
    funext i
    simp only [Function.comp_apply, initialEndpoint_windowGeneratorMap,
      Module.Basis.constr_basis, Finsupp.coe_basisSingleOne]
  rw [hword] at hmap
  change initialEndpoint_word (firstTreeWindowOutput sites d ∘ g) = _ at hmap
  rw [initialEndpoint_word_eq_signedBasis _ hv] at hmap
  have himage : Finset.univ.image (firstTreeWindowOutput sites d ∘ g) =
      (Finset.univ.image g).image (firstTreeWindowOutput sites d) := by
    rw [Finset.image_image]
  rw [himage] at hmap
  have hc := congrArg (fun z => initialEndpoint_exteriorBasis.repr z
    ((Finset.univ.image g).image (firstTreeWindowOutput sites d))) hmap
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hc
  exact hc

/-- **The output phases of a row and its lift.** For an ordered row `q` with
distinct legs, a lift `xo` of its nonroot legs (the root at the origin), and
distinct window labels `genW` of the lifted planar occurrences (colours reversed,
as in `torusFirstStepImageBulkValue`), the torus row phase, the exterior
coordinate signs of the torus generators and of the window labels, and for every
leg the inverse local gauge of the lifted leg and the planar output sign of its
window label, multiply to the boundary characters of the lift times the ordering
sign of the lifted occurrences and the ordering sign of the window tuple. -/
theorem torusFirstStep_outputPhase_identity (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T n q))
    (xo : Fin (n + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : ℕ) (genW : Fin (n + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, xo)) i,
          !q.1 i)) :
    let Γ := rgPeriodLattice T.basis
    let xW : Fin (n + 2) → HexCoord :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, xo))
    let vT := torusFirstStepImageRowGenerator T n q
    let coordT := (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (vT i) 1))
    let coordW := (monomialBasis dW).coord (Finset.univ.image genW)
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (genW i) 1))
    torusFirstStepImageTorusRowPhase T y n q * (coordT * coordW) *
        ∏ i, ((torusFirstStepLocalGauge y (xW i, q.1 i))⁻¹ *
          torusFirstTreesPlanarOutputSign (genW i)) =
      (∏ j, torusFirstStepImageTwist T y n q.1 j (xo j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW))) := by
  intro Γ xW vT coordT coordW
  have hT2 : coordT ^ 2 = 1 := monomialCoord_word_sq vT hq
  have hW2 : coordW ^ 2 = 1 := monomialCoord_word_sq genW hgenW
  have hoS := initialEndpoint_orderingSign_window sites genW hgenW
  have hwtinj : Function.Injective
      (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)) :=
    (firstTreeWindowOutput_injective sites dW).comp
      ((Finset.univ.image genW).orderEmbOfFin rfl).injective
  obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ hwtinj
  set o := initialEndpoint_orderingSign
    (initialEndpoint_windowTuple sites dW (Finset.univ.image genW))
  have ho2 : o ^ 2 = 1 := by
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hpos (i : Fin (n + 2)) :
      torusFirstTreesPlanarOutputSign (genW i) = torusFirstStepImageColourSign (q.1 i) := by
    rw [torusFirstTreesPlanarOutputSign_of_windowOutput sites (genW i) _ (hk i)]
    unfold torusFirstStepImageColourSign
    cases q.1 i <;> simp
  set C := ∏ i, torusFirstStepImageColourSign (q.1 i)
  have hC2 : C * C = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    unfold torusFirstStepImageColourSign
    cases q.1 i <;> simp
  have hsucc (j : Fin (n + 1)) :
      torusFirstStepLocalGauge y (infraredTorusImageEquiv Γ (q.2 j, 0), q.1 j.succ) *
        (torusFirstStepLocalGauge y (xW j.succ, q.1 j.succ))⁻¹ =
        torusFirstStepImageTwist T y n q.1 j (xo j) := by
    have hx : xW j.succ = infraredTorusImageEquiv Γ (q.2 j, 0) + (xo j).val := by
      simp only [xW, Fin.cons_succ]
      exact infraredTorusImageEquiv_add Γ (q.2 j) (xo j)
    rw [hx, ← torusFirstStepLocalGauge_add_period T y _ (q.1 j.succ) (xo j)]
    have hne := torusFirstStepLocalGauge_ne_zero y
      (infraredTorusImageEquiv Γ (q.2 j, 0) + (xo j).val, q.1 j.succ)
    rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rfl
  set G := ∏ i, torusFirstStepLocalGauge y
    (infraredTorusImageEquiv Γ (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 i, 0), q.1 i)
  set A := ∏ i, (torusFirstStepLocalGauge y (xW i, q.1 i))⁻¹
  set ρ := torusFirstStepLocalGauge y (0, q.1 0) *
    (torusFirstStepLocalGauge y (infraredTorusImageEquiv Γ (0, 0), q.1 0))⁻¹
  set tw := ∏ j, torusFirstStepImageTwist T y n q.1 j (xo j)
  have hgauge : ρ * G * A = tw := by
    have h0 := torusFirstStepLocalGauge_ne_zero y (0, q.1 0)
    have h1 := torusFirstStepLocalGauge_ne_zero y (infraredTorusImageEquiv Γ (0, 0), q.1 0)
    have hG : G = torusFirstStepLocalGauge y (infraredTorusImageEquiv Γ (0, 0), q.1 0) *
        ∏ j : Fin (n + 1), torusFirstStepLocalGauge y
          (infraredTorusImageEquiv Γ (q.2 j, 0), q.1 j.succ) := by
      simp only [G, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hA : A = (torusFirstStepLocalGauge y (0, q.1 0))⁻¹ *
        ∏ j : Fin (n + 1), (torusFirstStepLocalGauge y (xW j.succ, q.1 j.succ))⁻¹ := by
      simp only [A, Fin.prod_univ_succ]
      rfl
    have htw : tw = (∏ j : Fin (n + 1), torusFirstStepLocalGauge y
          (infraredTorusImageEquiv Γ (q.2 j, 0), q.1 j.succ)) *
        ∏ j : Fin (n + 1), (torusFirstStepLocalGauge y (xW j.succ, q.1 j.succ))⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      exact (Finset.prod_congr rfl fun j _ => hsucc j).symm
    rw [hG, hA, htw]
    generalize (∏ j : Fin (n + 1), torusFirstStepLocalGauge y
      (infraredTorusImageEquiv Γ (q.2 j, 0), q.1 j.succ)) = P1
    generalize (∏ j : Fin (n + 1), (torusFirstStepLocalGauge y (xW j.succ, q.1 j.succ))⁻¹) = P2
    simp only [ρ]
    field_simp
  have hphase : torusFirstStepImageTorusRowPhase T y n q = C * ρ * (G * coordT) := rfl
  have hprod : ∏ i, ((torusFirstStepLocalGauge y (xW i, q.1 i))⁻¹ *
      torusFirstTreesPlanarOutputSign (genW i)) = A * C := by
    rw [Finset.prod_mul_distrib]
    simp only [hpos, A, C]
  rw [hphase, hprod, hoS]
  linear_combination (ρ * G * A * coordT ^ 2 * coordW) * hC2 + (coordT ^ 2 * coordW) * hgauge +
    (tw * coordW) * hT2 - (tw * coordW) * ho2

end TiltedIsing.Impl.RG

/-! ## Statements

Proof structure for the output phases of the principal-image comparison in
`lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Theorem 5.15 [`thm:torus-first-step`]). None is a source node; no premise of a source statement is involved.

* `monomialCoord_word_eq_sign` — `ι(e_{f 0}) ∧ … ∧ ι(e_{f (t-1)}) = sign(σ) · e_{image f}`
  for injective `f` (the same computation as `firstTreeExternalBasisWord_coord_norm`).
* `monomialCoord_word_sq` — its coordinate on `image f` squares to one.
* `initialEndpoint_orderingSign_window` — for injective window labels `g`:
  `orderingSign(windowOutput ∘ g) = coord_{image g}(ι-word of g) · orderingSign(windowTuple(image g))`
  (transport of the window monomial, `initialEndpoint_windowMonomial`).
* `torusFirstTreesPlanarOutputSign_of_windowOutput` — the planar output sign of a
  window label is `+1` on occurrences of colour flag `true`, `-1` otherwise.
* `torusFirstStep_outputPhase_identity` — premises: distinct legs of the row `q`
  (`hq`), distinct window labels `genW` (`hgenW`) of the lifted occurrences
  `planarOcc(xW i, !q.1 i)` with `xW = (0, relImage(q.2, xo))` (`hk`). Conclusion:
  `phase(q) · coordT · coordW · ∏_i LG(xW i, q.1 i)⁻¹ · pos(genW i)
     = ∏_j bc(q.1 j.succ)(xo j) · oS(windowOutput ∘ genW) · oS(windowTuple(image genW))`.
  Computation: `phase = C · ρ · G · coordT` with `C = ∏ colour signs`; `pos(genW i)`
  is the colour sign of leg `i`, so the colour signs square to one; the root
  correction `ρ` cancels the gauge of the root leg; at a nonroot leg the gauge at
  the coset representative over the gauge at the lifted leg is the boundary
  character of the lift (`torusFirstStepLocalGauge_add_period`); `coordT² = 1`; and
  `oS(windowOutput ∘ genW) = coordW · oS(windowTuple)` with `oS(windowTuple)² = 1`.
-/
