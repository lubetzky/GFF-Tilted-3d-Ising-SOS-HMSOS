-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityPaste

/-! # Diagonal lift action on the local HMSOS carrier -/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos
open scoped Classical
attribute [local instance] Classical.propDecidable

private theorem hmsosSqStarAdj_sub_diagonal (x y : Square) (k : ℤ)
    (h : SqStarAdj x y) : SqStarAdj (x - (k, k)) (y - (k, k)) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro he
    apply hne
    ext <;> simp [Prod.sub_def] at he ⊢ <;> omega
  · simpa [SqStarAdj, Prod.sub_def] using hdist

private theorem hmsosSqStarAdj_add_diagonal (x y : Square) (k : ℤ)
    (h : SqStarAdj x y) : SqStarAdj (x + (k, k)) (y + (k, k)) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro he
    apply hne
    ext <;> simp [Prod.add_def] at he ⊢ <;> omega
  · simpa [SqStarAdj, Prod.add_def] using hdist

/-- Quotient star adjacency is invariant under a simultaneous diagonal relabeling. -/
theorem hmsosQuotientSqStarAdj_translate (Q : FiniteTransverseQuotient) (k : ℤ)
    (a b : TransverseQuotientSites Q) :
    quotientSqStarAdj Q (a + QuotientAddGroup.mk (k, k))
      (b + QuotientAddGroup.mk (k, k)) ↔ quotientSqStarAdj Q a b := by
  let t : Square := (k, k)
  change quotientSqStarAdj Q (a + QuotientAddGroup.mk t)
      (b + QuotientAddGroup.mk t) ↔ _
  unfold quotientSqStarAdj
  constructor
  · rintro (hab | ⟨x, y, hx, hy, hxy⟩)
    · exact Or.inl (by
        calc
          a = (a + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := by abel
          _ = (b + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z - QuotientAddGroup.mk t) hab
          _ = b := by abel)
    · right
      refine ⟨x - t, y - t, ?_, ?_, hmsosSqStarAdj_sub_diagonal x y k hxy⟩
      · calc
          QuotientAddGroup.mk (x - t) = QuotientAddGroup.mk x - QuotientAddGroup.mk t := by simp
          _ = (a + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z - QuotientAddGroup.mk t) hx
          _ = a := by simp
      · calc
          QuotientAddGroup.mk (y - t) = QuotientAddGroup.mk y - QuotientAddGroup.mk t := by simp
          _ = (b + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z - QuotientAddGroup.mk t) hy
          _ = b := by simp
  · rintro (hab | ⟨x, y, hx, hy, hxy⟩)
    · exact Or.inl (congrArg (fun z : TransverseQuotientSites Q => z + QuotientAddGroup.mk t) hab)
    · right
      refine ⟨x + t, y + t, ?_, ?_, hmsosSqStarAdj_add_diagonal x y k hxy⟩
      · calc
          QuotientAddGroup.mk (x + t) = QuotientAddGroup.mk x + QuotientAddGroup.mk t := by simp
          _ = a + QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z + QuotientAddGroup.mk t) hx
      · calc
          QuotientAddGroup.mk (y + t) = QuotientAddGroup.mk y + QuotientAddGroup.mk t := by simp
          _ = b + QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z + QuotientAddGroup.mk t) hy

private theorem hmsosComponentFinset_mem_iff {Q : FiniteTransverseQuotient}
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent)
    (v : TransverseQuotientSites Q) :
    v ∈ quotientSupportComponentFinset Q U c ↔
      ∃ hv : v ∈ U, (QuotientSupportGraphOn Q U).connectedComponentMk ⟨v, hv⟩ = c := by
  classical
  simp [quotientSupportComponentFinset]

/-- Translation is a graph automorphism of the quotient support graph. -/
def hmsosQuotientSupportGraphShiftIso (Q : FiniteTransverseQuotient) (k : ℤ) :
    quotientSupportGraph Q ≃g quotientSupportGraph Q := by
  let e : TransverseQuotientSites Q ≃ TransverseQuotientSites Q := {
    toFun := fun v => v + QuotientAddGroup.mk (k,k)
    invFun := fun v => v - QuotientAddGroup.mk (k,k)
    left_inv := by intro v; simp
    right_inv := by intro v; simp }
  refine {
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_rel_iff' := ?_ }
  intro a b
  change (e a ≠ e b ∧ quotientSqStarAdj _ (e a) (e b)) ↔
    (a ≠ b ∧ quotientSqStarAdj _ a b)
  constructor
  · rintro ⟨hne, hadj⟩
    exact ⟨fun h => hne (congrArg e h),
      (hmsosQuotientSqStarAdj_translate _ k a b).mp hadj⟩
  · rintro ⟨hne, hadj⟩
    exact ⟨fun h => hne (e.injective h),
      (hmsosQuotientSqStarAdj_translate _ k a b).mpr hadj⟩

/-- The induced support graphs are isomorphic when every quotient site is diagonally
translated. -/
noncomputable def hmsosQuotientSupportGraphOnShiftIso (Q : FiniteTransverseQuotient) (k : ℤ)
    (U : Finset (TransverseQuotientSites Q)) :
    QuotientSupportGraphOn Q U ≃g
      QuotientSupportGraphOn Q (U.image (fun v => v + QuotientAddGroup.mk (k, k))) := by
  classical
  let f : TransverseQuotientSites Q → TransverseQuotientSites Q :=
    fun v => v + QuotientAddGroup.mk (k, k)
  let U' := U.image f
  have hf_inj : Function.Injective f := by
    intro x y h
    exact add_right_cancel h
  have hbij : Set.BijOn f (U : Set _) (U' : Set _) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · intro x hx y hy hxy
      exact hf_inj hxy
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  exact (hmsosQuotientSupportGraphShiftIso Q k).induce hbij

/-- Connected-component carriers commute with a diagonal translation of a finite support. -/
theorem hmsosQuotientSupportComponentFinset_translate
    (Q : FiniteTransverseQuotient) (k : ℤ)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    (quotientSupportComponentFinset Q U c).image
        (fun v => v + QuotientAddGroup.mk (k, k)) =
      quotientSupportComponentFinset Q
        (U.image (fun v => v + QuotientAddGroup.mk (k, k)))
        ((hmsosQuotientSupportGraphOnShiftIso Q k U).connectedComponentEquiv c) := by
  classical
  let f : TransverseQuotientSites Q → TransverseQuotientSites Q :=
    fun v => v + QuotientAddGroup.mk (k, k)
  let U' := U.image f
  let e := hmsosQuotientSupportGraphOnShiftIso Q k U
  have he (x : TransverseQuotientSites Q) (hx : x ∈ U) :
      e ⟨x, hx⟩ = ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩ := rfl
  ext y
  rw [Finset.mem_image]
  rw [hmsosComponentFinset_mem_iff U' (e.connectedComponentEquiv c) y]
  constructor
  · rintro ⟨x, hxD, hxy⟩
    have hmem := (hmsosComponentFinset_mem_iff U c x).mp hxD
    have hxU : x ∈ U := hmem.choose
    have hxC : (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ = c :=
      hmem.choose_spec
    have hxU' : f x ∈ U' := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
    have hmap : e.connectedComponentEquiv
        ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩) =
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ := by
      change ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩).map
          (RelIso.toRelEmbedding e).toRelHom = _
      rw [SimpleGraph.ConnectedComponent.map_mk]
      have hvert : (RelIso.toRelEmbedding e).toRelHom ⟨x, hxU⟩ =
          ⟨f x, hxU'⟩ := by
        change e ⟨x, hxU⟩ = _
        exact he x hxU
      rw [hvert]
    refine ⟨?_, ?_⟩
    · exact hxy ▸ hxU'
    · calc
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨y, hxy ▸ hxU'⟩ =
            (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ := by
              congr 1
              exact Subtype.ext hxy.symm
        _ = e.connectedComponentEquiv c := by rw [← hmap, hxC]
  · rintro ⟨hyU, hyC⟩
    obtain ⟨x, hxU, hxy⟩ := Finset.mem_image.mp hyU
    have hxU' : f x ∈ U' := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
    have hmap : e.connectedComponentEquiv
        ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩) =
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ := by
      change ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩).map
          (RelIso.toRelEmbedding e).toRelHom = _
      rw [SimpleGraph.ConnectedComponent.map_mk]
      have hvert : (RelIso.toRelEmbedding e).toRelHom ⟨x, hxU⟩ =
          ⟨f x, hxU'⟩ := by
        change e ⟨x, hxU⟩ = _
        exact he x hxU
      rw [hvert]
    have hfy : (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ =
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨y, hyU⟩ := by
      congr 1
      exact Subtype.ext hxy
    have hxC : (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ = c := by
      apply e.connectedComponentEquiv.injective
      rw [hmap, hfy]
      exact hyC
    refine ⟨x, (hmsosComponentFinset_mem_iff U c x).mpr ⟨hxU, hxC⟩, hxy⟩

/-- The full finite family of support components is equivariant under diagonal translation. -/
theorem hmsosQuotientSupportComponentFamily_translate
    (Q : FiniteTransverseQuotient) (k : ℤ)
    (U : Finset (TransverseQuotientSites Q)) :
    (quotientSupportComponentFamily Q U).image
        (fun D => D.image (fun v => v + QuotientAddGroup.mk (k, k))) =
      quotientSupportComponentFamily Q
        (U.image (fun v => v + QuotientAddGroup.mk (k, k))) := by
  classical
  let e := hmsosQuotientSupportGraphOnShiftIso Q k U
  ext D
  simp only [Finset.mem_image, quotientSupportComponentFamily, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨D₀, ⟨c, hcD⟩, hD⟩
    subst D₀
    refine ⟨e.connectedComponentEquiv c, ?_⟩
    exact (hmsosQuotientSupportComponentFinset_translate Q k U c).symm.trans hD
  · rintro ⟨c', hD⟩
    refine ⟨quotientSupportComponentFinset Q U (e.connectedComponentEquiv.symm c'), ?_, ?_⟩
    · exact ⟨e.connectedComponentEquiv.symm c', rfl⟩
    · have hcomp := hmsosQuotientSupportComponentFinset_translate Q k U
        (e.connectedComponentEquiv.symm c')
      calc
        _ = quotientSupportComponentFinset Q (U.image (fun v => v + QuotientAddGroup.mk (k, k)))
            (e.connectedComponentEquiv (e.connectedComponentEquiv.symm c')) := hcomp
        _ = quotientSupportComponentFinset Q (U.image (fun v => v + QuotientAddGroup.mk (k, k))) c' := by
            simp
        _ = D := hD

/-- The finite defect support of a shifted fiber is the translated finite support. -/
private theorem hmsosDefectSupportFinset_coe (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    (quotientFiberDefectSupportFinset Q h σ : Set (TransverseQuotientSites Q)) =
      quotientFiberDefectSupport Q h σ := by
  ext v
  simp [quotientFiberDefectSupportFinset, quotientFiberDefectSupport]

private theorem hmsosFiberCast_val {Q : FiniteTransverseQuotient}
    {h g : QuotientPeriodicHeight Q} (e : h = g)
    (σ : QuotientOneStepFiber Q h) : (e ▸ σ).val = σ.val := by
  cases e
  rfl

private theorem hmsosFiberCast_supportFinset {Q : FiniteTransverseQuotient}
    {h g : QuotientPeriodicHeight Q} (e : h = g)
    (σ : QuotientOneStepFiber Q h) :
    quotientFiberDefectSupportFinset Q g (e ▸ σ) =
      quotientFiberDefectSupportFinset Q h σ := by
  cases e
  rfl

theorem hmsosQuotientFiberDefectSupportFinset_shift
    (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    quotientFiberDefectSupportFinset Q (quotientDiagonalShiftHeight Q k h)
        (quotientFiberDiagonalShift Q k h σ) =
      (quotientFiberDefectSupportFinset Q h σ).image
        (fun v => v - QuotientAddGroup.mk (k, k)) := by
  classical
  apply Finset.coe_injective
  rw [hmsosDefectSupportFinset_coe Q (quotientDiagonalShiftHeight Q k h)
    (quotientFiberDiagonalShift Q k h σ)]
  rw [Finset.coe_image, hmsosDefectSupportFinset_coe Q h σ]
  rw [quotientFiberDiagonalShift_support]
  ext v
  simp only [quotientDiagonalShiftSupport, Set.mem_setOf_eq, Set.mem_image,
    Finset.mem_coe]
  constructor
  · intro hv
    refine ⟨v + QuotientAddGroup.mk (k, k), hv, ?_⟩
    abel
  · rintro ⟨a, ha, h⟩
    have heq : a = v + QuotientAddGroup.mk (k, k) := by
      rw [← h]
      abel
    rw [← heq]
    exact ha

/-- Transport a quotient-fiber state to the shifted reference structure. -/
@[expose] noncomputable def hmsosDiagonalShiftFiberState
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
    QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂)
      (hmsosShiftReference φ k).quotientHeight :=
  (hmsosShiftReference_quotientHeight φ k).symm ▸
    quotientFiberDiagonalShift (periodicFootprintQuotient n Θ₁ Θ₂) k φ.quotientHeight σ

/-- Radius truncation is invariant under the common diagonal lift: supports and footprints
translate together, so each component retains the same reference ball. -/
theorem hmsosRadiusTruncatedState_diagonalShift
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HmsosRadiusTruncatedState φ o r σ) (k : ℤ) :
    HmsosRadiusTruncatedState (hmsosShiftReference φ k) o r
      (hmsosDiagonalShiftFiberState φ k σ) := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let τ := hmsosDiagonalShiftFiberState φ k σ
  have hq := hmsosShiftReference_quotientHeight φ k
  have hshiftSupport : quotientFiberDefectSupportFinset Q
      (hmsosShiftReference φ k).quotientHeight τ =
      (quotientFiberDefectSupportFinset Q φ.quotientHeight σ).image
        (fun v => v - QuotientAddGroup.mk (k, k)) := by
    change quotientFiberDefectSupportFinset Q
        (hmsosShiftReference φ k).quotientHeight
        (hq.symm ▸ quotientFiberDiagonalShift Q k φ.quotientHeight σ) = _
    rw [hmsosFiberCast_supportFinset hq.symm]
    exact hmsosQuotientFiberDefectSupportFinset_shift Q k φ.quotientHeight σ
  have hsupport : quotientFiberDefectSupportFinset Q
      (hmsosShiftReference φ k).quotientHeight τ =
      (quotientFiberDefectSupportFinset Q φ.quotientHeight σ).image
        (fun v => v - QuotientAddGroup.mk (k, k)) := by
    simpa [τ, hmsosDiagonalShiftFiberState] using hshiftSupport
  have hτval : τ.1 = diagonalShiftSpin k σ.1 := by
    calc
      τ.1 = (quotientFiberDiagonalShift Q k φ.quotientHeight σ).1 := by
        simpa [τ, hmsosDiagonalShiftFiberState] using
          hmsosFiberCast_val hq.symm (quotientFiberDiagonalShift Q k φ.quotientHeight σ)
      _ = diagonalShiftSpin k σ.1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hτval]
    exact (TiltedIsing.Impl.RG.diagonalShiftSpin_hmsos_iff k σ.1).2 hσ.1
  · intro D hD
    let U := quotientFiberDefectSupportFinset Q φ.quotientHeight σ
    let f : TransverseQuotientSites Q → TransverseQuotientSites Q :=
      fun v => v - QuotientAddGroup.mk (k, k)
    have hD' : D ∈ quotientSupportComponentFamily Q (U.image f) := by
      change D ∈ quotientSupportComponentFamily Q
        (quotientFiberDefectSupportFinset Q (hmsosShiftReference φ k).quotientHeight τ) at hD
      rw [hsupport] at hD
      simpa [U, f, sub_eq_add_neg] using hD
    have hfamily0 := hmsosQuotientSupportComponentFamily_translate Q (-k) U
    have hfamily : (quotientSupportComponentFamily Q U).image
        (fun D => D.image f) = quotientSupportComponentFamily Q (U.image f) := by
      simpa [f, sub_eq_add_neg, ← QuotientAddGroup.mk_neg] using hfamily0
    have hDsource : ∃ Dsrc ∈ quotientSupportComponentFamily Q U,
        Dsrc.image f = D := by
      rw [← hfamily] at hD'
      simpa [f, sub_eq_add_neg] using hD'
    obtain ⟨Dsrc, hDsrc, hDtrans⟩ := hDsource
    have hfoot := hσ.2 Dsrc hDsrc
    have hheight : ∀ x,
        QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ Dsrc →
          (hmsosShiftReference φ k).height (x + (-k, -k)) = φ.height x + (-k) := by
      intro x hx
      rw [hmsosShiftReference_height]
      simp [diagonalShiftHeight, Prod.add_def, sub_eq_add_neg]
    have hpattern := periodicReference_footprintPattern_translate_of_localHeight
      φ (hmsosShiftReference φ k) Dsrc (-k) hheight
    have htranslate : periodicLocalitySupportTranslation (-k) Dsrc = Dsrc.image f := by
      ext v
      simp [periodicLocalitySupportTranslation, finsetImageEquiv,
        periodicLocalityColumnTranslation, f, sub_eq_add_neg,
        ← QuotientAddGroup.mk_neg]
      exact Iff.rfl
    have hfoot' : hmsosFootprintContainedInBall (hmsosShiftReference φ k)
        (periodicLocalitySupportTranslation (-k) Dsrc) o r := by
      intro t ht
      rw [hpattern] at ht
      exact hfoot t ht
    rw [htranslate] at hfoot'
    have hDfinal : D = Dsrc.image f := by
      simpa [U, f, sub_eq_add_neg] using hDtrans.symm
    rw [hDfinal]
    exact hfoot'

end TiltedIsing.Impl.Hmsos

end
