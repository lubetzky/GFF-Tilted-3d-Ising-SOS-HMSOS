-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedFibre
import all TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import all TiltedIsing.Impl.RG.TorusFirstStepImagePatternFibre
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift

/-! # Rooting the colliding part of a planar ultraviolet fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Every colliding member of a regular planar fibre has at least one
actual lifted input containing its root. Summing over all such input
choices bounds the original absolute mass without requiring the
physical root to belong to any prescribed lift (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_collidingFibre_le_sum_roots
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ A.tori) {m : ℕ} (p : Fin (m + 1) → RGPlanarPattern)
    (hsmall : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (x : HexCoord) (mass : FirstTreeInputTupleIndex FirstTreeCanonicalInput → ℝ≥0∞) :
    let G := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' G
    let P v := torusFirstTrees_projectPlanarPattern T (p v) (hi v)
    let E := torusFirstStep_canonicalTupleFibreEquiv T m (fun v => .inl (P v))
    let trans (Z : Fin (m + 1) → G) (b : Fin (m + 1) → Bool) :
        FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨m, fun i => firstBulkInputTranslation (Z i).val (p i, b i)⟩
    let cells i := (rgPlanarPatternSupportFinset (p i)).image Prod.fst
    let bad (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧ ¬ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    let Shift (root : Fin (m + 1)) :=
      {Z : Fin (m + 1) → G // x ∈ (cells root).image (fun v => v + (Z root).val) ∧
        ¬ Set.InjOn q (witnessFirstStepPlanarVacuumCells (trans Z (fun _ => false)) : Set HexCoord)}
    (∑' g : {g // bad (E g).val}, mass (E g.val).val) ≤
      ∑ root : Fin (m + 1), ∑ b : Fin (m + 1) → Bool, ∑' Z : Shift root, mass (trans Z.val b) := by
  intro G q P E trans cells bad Shift
  let Label := Fin (m + 1) → Bool
  let Fibre := (v : Fin (m + 1)) → {z : FirstTreeCanonicalInput //
    torusFirstStepCanonicalInputProjection T z = some (Sum.inl (P v))}
  have hp (v : Fin (m + 1)) : torusFirstStepPlanarPatternProjection T (p v) = some (P v) :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T (p v) (P v)).mpr ⟨hi v, rfl⟩
  let ePattern v := torusFirstStep_planarPatternFibre_equiv A T hT (p v) (hsmall v) (P v) (hp v)
  let eInput (v : Fin (m + 1)) :=
    ((Equiv.neg G).trans (ePattern v)).prodCongr (Equiv.refl Bool) |>.trans
      (torusFirstStep_canonicalInputFibreEquiv T (P v)).symm
  let e : (Fin (m + 1) → G) × Label ≃ Fibre :=
    (Equiv.arrowProdEquivProdArrow _ (fun _ => G) (fun _ => Bool)).symm.trans (Equiv.piCongrRight eInput)
  have he (u : (Fin (m + 1) → G) × Label) (v : Fin (m + 1)) :
      (e u v).val = firstBulkInputTranslation (u.1 v).val (p v, u.2 v) := by
    change (eInput v (u.1 v, u.2 v)).val = _
    unfold eInput torusFirstStep_canonicalInputFibreEquiv ePattern
      torusFirstStep_planarPatternFibre_equiv torusFirstStep_planarPatternFibreEquiv
    change (firstBulkTranslatePattern (-(-(u.1 v)).val) (p v), u.2 v) = _
    simp only [AddSubgroup.coe_neg, neg_neg]
    rfl
  have hE (g : Fibre) : (E g).val = ⟨m, fun v => (g v).val⟩ := by
    unfold E torusFirstStep_canonicalTupleFibreEquiv
    rfl
  have he' (u : (Fin (m + 1) → G) × Label) : (E (e u)).val = trans u.1 u.2 := by
    rw [hE]
    exact congrArg (Sigma.mk m) (funext (he u))
  have hcells (Z : Fin (m + 1) → G) (b : Label) :
      witnessFirstStepPlanarVacuumCells (trans Z b) =
        Finset.univ.biUnion (fun v => (cells v).image (fun w => w + (Z v).val)) :=
    lastMode_movingVacuumCells_independentTranslation (fun v => (p v, b v)) (fun v => (Z v).val)
  let Bad := {g : Fibre // bad (E g).val}
  let u (g : Bad) := e.symm g.val
  have hu (g : Bad) : (E g.val).val = trans (u g).1 (u g).2 := by
    rw [← he', show e (u g) = g.val from e.apply_symm_apply g.val]
  have hroot (g : Bad) : ∃ root, x ∈ (cells root).image (fun v => v + ((u g).1 root).val) := by
    have h := g.property.1
    rw [hu, hcells] at h
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using h
  choose root hroot using hroot
  have hbad (g : Bad) : ¬ Set.InjOn q
      (witnessFirstStepPlanarVacuumCells (trans (u g).1 (fun _ => false)) : Set HexCoord) := by
    have h := g.property.2
    rw [hu, hcells] at h
    rw [hcells]
    exact h
  let eCover (g : Bad) : Σ root : Fin (m + 1), Label × Shift root :=
    ⟨root g, (u g).2, ⟨(u g).1, hroot g, hbad g⟩⟩
  have hinj : Function.Injective eCover := by
    intro a b hab
    apply Subtype.ext
    apply e.symm.injective
    exact congrArg (fun u : Σ root : Fin (m + 1), Label × Shift root => (u.2.2.val, u.2.1)) hab
  let term (u : Σ root : Fin (m + 1), Label × Shift root) := mass (trans u.2.2.val u.2.1)
  calc
    _ = ∑' g : Bad, term (eCover g) := tsum_congr fun g => congrArg mass (hu g)
    _ ≤ ∑' u, term u := ENNReal.tsum_comp_le_tsum_of_injective hinj term
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      simp only [ENNReal.tsum_prod', tsum_fintype, term]
      rfl

end TiltedIsing.Impl.Transfer
