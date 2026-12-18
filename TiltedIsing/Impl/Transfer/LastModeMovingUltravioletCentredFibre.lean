-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkFibre
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReanchoredFibre
import all TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import all TiltedIsing.Impl.RG.TorusFirstStepImagePatternFibre
import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots
import Mathlib.Tactic

/-! # Translation of the actual projected moving bulk fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- Translating the planar lift preserves its number of matched edges. -/
theorem lastMode_bulkTranslatePattern_size (z : HexCoord) (P : RGPlanarPattern) :
    rgPlanarPatternSize (firstBulkTranslatePattern z P) = rgPlanarPatternSize P := by
  have hinj : Function.Injective (rgTranslatePlanarEdge z) := by
    intro e f h
    exact Prod.ext (translateHex_injective z (congrArg Prod.fst h))
      (translateHex_injective z (congrArg Prod.snd h))
  rw [← hmsosRgPlanarEdges_card, firstBulkTranslatePattern_edges,
    Finset.card_image_of_injective _ hinj, hmsosRgPlanarEdges_card]

/-- Translating a compact planar pattern does not change the
injectivity of quotient projection on its vertices. -/
theorem lastMode_bulkTranslatePattern_quotient_inj {Γ : AddSubgroup HexCoord}
    (z : HexCoord) (P : RGPlanarPattern)
    (h : Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset (firstBulkTranslatePattern z P) :
      Set HexVertex) := by
  rw [firstBulkPlanarSupport_translate P _ z (firstBulkTranslatePattern_set z P)]
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  apply congrArg (translateHex z)
  apply h hx hy
  apply Prod.ext
  · have he := congrArg Prod.fst hab
    change ((x.1 + z : HexCoord) : HexCoord ⧸ Γ) = ((y.1 + z : HexCoord) : HexCoord ⧸ Γ) at he
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, add_right_cancel_iff] at he
    exact he
  · have hs := congrArg (fun v : QuotientHexVertex Γ => v.2) hab
    exact hs

/-- On the signed regular bulk fibre all the planar lifts of the
recentered quotient tuple are obtained by translating each canonical
input by its period and the common change of origin. The thin/fat labels
are still summed independently (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkFibre_eq_tsum_centred
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (T : RGTorusShape) (hT : T ∈ A.tori)
    (y : Fin 3 → ℂ) (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    {m : ℕ} (p : Fin (m + 1) → RGPlanarPattern) (z : HexCoord)
    (hsmall : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex)) :
    let Γ := rgPeriodLattice T.basis
    let P v := torusFirstTrees_projectPlanarPattern T (firstBulkTranslatePattern z (p v))
      (lastMode_bulkTranslatePattern_quotient_inj z (p v) (hi v))
    let projected : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      ⟨m, fun v => .inl (P v)⟩
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    (∑' x : (Fin (n + 1) → Γ) ×
        {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
          ∃ h, torusFirstStepCanonicalTupleProject T i h = projected},
      f (x.1, x.2.val)) =
      ∑' x : (Fin (n + 1) → Γ) × ((Fin (m + 1) → Γ) × (Fin (m + 1) → Bool)),
        f (x.1, ⟨m, fun v => (firstBulkTranslatePattern ((x.2.1 v).val + z) (p v), x.2.2 v)⟩) := by
  intro Γ P projected f
  have hsmall' (v) :
      (rgPlanarPatternSize (firstBulkTranslatePattern z (p v)) : ℝ) <
        (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    rw [lastMode_bulkTranslatePattern_size]
    exact hsmall v
  rw [lastMode_movingPhysicalBulkFibre_eq_tsum_periods Q L M sites D member r T hT y n q
    (fun v => firstBulkTranslatePattern z (p v)) hsmall'
    (fun v => lastMode_bulkTranslatePattern_quotient_inj z (p v) (hi v))]
  apply tsum_congr
  intro x
  apply congrArg (fun i => f (x.1, i))
  apply congrArg (Sigma.mk (β := fun k => Fin (k + 1) → FirstTreeCanonicalInput) m)
  funext v
  apply Prod.ext
  · change firstBulkTranslatePattern (x.2.1 v).val (firstBulkTranslatePattern z (p v)) = _
    rw [translatePattern_translatePattern, add_comm z]
  · rfl

/-- Absolute convergence of the original bulk row allows its recentered
regular fibre to be summed by the finite thin/fat labels first. Each inner
series is the two-period sum occurring in the signed planar chart
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkFibre_eq_sum_labelled_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (T : RGTorusShape) (hT : T ∈ A.tori)
    (y : Fin 3 → ℂ) (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    {m : ℕ} (p : Fin (m + 1) → RGPlanarPattern) (z : HexCoord)
    (hsmall : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex)) :
    let Γ := rgPeriodLattice T.basis
    let P v := torusFirstTrees_projectPlanarPattern T (firstBulkTranslatePattern z (p v))
      (lastMode_bulkTranslatePattern_quotient_inj z (p v) (hi v))
    let projected : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      ⟨m, fun v => .inl (P v)⟩
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    (Summable fun x => ‖f x‖) →
    (∑' x : (Fin (n + 1) → Γ) ×
        {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
          ∃ h, torusFirstStepCanonicalTupleProject T i h = projected},
      f (x.1, x.2.val)) =
      ∑ b : Fin (m + 1) → Bool, ∑' x : (Fin (m + 1) → Γ) × (Fin (n + 1) → Γ),
        f (x.2, ⟨m, fun v => (firstBulkTranslatePattern ((x.1 v).val + z) (p v), b v)⟩) := by
  intro Γ P projected f hsum
  rw [lastMode_movingPhysicalBulkFibre_eq_tsum_centred Q L M sites D member r T hT y n q p z hsmall hi]
  let I := Fin (m + 1) → Γ
  let J := Fin (n + 1) → Γ
  let Label := Fin (m + 1) → Bool
  let lift (b : Label) (γ : I) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
    ⟨m, fun v => (firstBulkTranslatePattern ((γ v).val + z) (p v), b v)⟩
  let term (b : Label) (x : I × J) := f (x.2, lift b x.1)
  let E : Label × (I × J) ≃ J × (I × Label) :=
    { toFun := fun x => (x.2.2, x.2.1, x.1)
      invFun := fun x => (x.2.2, x.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' x : J × (I × Label), term x.2.2 (x.2.1, x.1)) = _
  rw [← E.tsum_eq]
  change (∑' x : Label × (I × J), term x.1 x.2) = _
  let emb (x : Label × (I × J)) := (x.2.2, lift x.1 x.2.1)
  have hemb : Function.Injective emb := by
    rintro ⟨b, γ, δ⟩ ⟨b', γ', δ'⟩ he
    have hbγ : (fun v => (firstBulkTranslatePattern ((γ v).val + z) (p v), b v)) =
        (fun v => (firstBulkTranslatePattern ((γ' v).val + z) (p v), b' v)) :=
      heq_iff_eq.mp (Sigma.mk.inj_iff.mp (congrArg Prod.snd he)).2
    have hδ : δ = δ' := congrArg Prod.fst he
    have hb : b = b' := funext fun v => congrArg Prod.snd (congrFun hbγ v)
    have hγ : γ = γ' := by
      funext v
      let p' := firstBulkTranslatePattern z (p v)
      have hp : (rgPlanarPatternSize p' : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
        dsimp only [p']
        rw [lastMode_bulkTranslatePattern_size]
        exact hsmall v
      have hP := (torusFirstStepPlanarPatternProjection_eq_some_iff T p' (P v)).mpr
        ⟨lastMode_bulkTranslatePattern_quotient_inj z (p v) (hi v), rfl⟩
      let F := torusFirstStep_planarPatternFibre_equiv A T hT p' hp (P v) hP
      apply neg_injective
      apply F.injective
      apply Subtype.ext
      change firstBulkTranslatePattern (-(-(γ v)).val) p' =
        firstBulkTranslatePattern (-(-(γ' v)).val) p'
      simp only [AddSubgroup.coe_neg, neg_neg, p', translatePattern_translatePattern]
      exact (add_comm z (γ v).val ▸ add_comm z (γ' v).val ▸ congrArg Prod.fst (congrFun hbγ v))
    exact Prod.ext hb (Prod.ext hγ hδ)
  have hs : Summable (fun x : Label × (I × J) => term x.1 x.2) :=
    hsum.of_norm.comp_injective hemb
  rw [hs.tsum_prod, tsum_fintype]

end TiltedIsing.Impl.Transfer
