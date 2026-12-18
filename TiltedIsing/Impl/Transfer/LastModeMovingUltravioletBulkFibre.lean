-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRow
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import all TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import all TiltedIsing.Impl.RG.TorusFirstStepImagePatternFibre

/-! # Projection fibres of the moving bulk row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- The regular moving bulk row reindexes over the actual torus input
tuples. Its fibre includes every planar input with that projection and
every relative exterior period, with the moving coefficient's original
sign. The threshold is the same one used by the matched regular chart
comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRegular_eq_tsum_torusTuples_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (T : RGTorusShape) (hT : T ∈ A.tori)
    (y : Fin 3 → ℂ) (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    let fib (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))) :=
      ∑' x : (Fin (n + 1) → rgPeriodLattice T.basis) ×
          {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
            ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        f (x.1, x.2.val)
    Summable f →
      Summable (fun p => if torusFirstStepImageTorusLarge T a p then 0 else fib p) ∧
      (∑' x, if torusFirstStepImageBulkLarge T a x then 0 else f x) =
        ∑' p, if torusFirstStepImageTorusLarge T a p then 0 else fib p := by
  intro f fib hs
  let Γ := rgPeriodLattice T.basis
  let IP := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let IT := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
  have hchart (P : RGPlanarPattern)
      (hP : (rgPlanarPatternSize P : ℝ) < a * (T.scale : ℝ)) :
      Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset P : Set HexVertex) :=
    (torusFirstStep_regularPlanar_supportInjective A T hT P
      (hP.trans_le (mul_le_mul_of_nonneg_right ha (by positivity)))).2
  let RP := {x : (Fin (n + 1) → Γ) × IP // ¬ torusFirstStepImageBulkLarge T a x}
  let RT := {p : IT // ¬ torusFirstStepImageTorusLarge T a p}
  let Fib (p : RT) := (Fin (n + 1) → Γ) ×
    {i : IP // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p.1}
  have hreg_inj (x : (Fin (n + 1) → Γ) × IP) (hx : ¬ torusFirstStepImageBulkLarge T a x) :
      ∀ j, Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset (x.2.2 j).1 : Set HexVertex) :=
    fun j => hchart _ (by
      by_contra h
      exact hx ⟨j, not_lt.mp h⟩)
  have hproj_reg (i : IP) (hi) (hx : ¬ ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (i.2 j).1 : ℝ)) :
      ¬ torusFirstStepImageTorusLarge T a (torusFirstStepCanonicalTupleProject T i hi) := by
    rintro ⟨v, P, hv, hP⟩
    simp only [torusFirstStepCanonicalTupleProject, Sum.inl.injEq] at hv
    rw [← hv, torusFirstStep_projectPlanarPattern_size] at hP
    exact hx ⟨v, hP⟩
  have hback (i : IP) (hi) (p : IT) (hp : ¬ torusFirstStepImageTorusLarge T a p)
      (hip : torusFirstStepCanonicalTupleProject T i hi = p) :
      ¬ ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (i.2 j).1 : ℝ) := by
    rintro ⟨j, hj⟩
    subst hip
    apply hp
    refine ⟨j, torusFirstTrees_projectPlanarPattern T (i.2 j).1 (hi j), rfl, ?_⟩
    rw [torusFirstStep_projectPlanarPattern_size]
    exact hj
  have hkey : ∀ z z' : Σ p : RT, Fib p, z.1 = z'.1 → z.2.1 = z'.2.1 → z.2.2.1 = z'.2.2.1 →
      z = z' := by
    rintro ⟨p, γ, i, hi⟩ ⟨p', γ', i', hi'⟩ h1 h2 h3
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  let E : RP ≃ Σ p : RT, Fib p :=
    { toFun := fun x => ⟨⟨torusFirstStepCanonicalTupleProject T x.1.2 (hreg_inj x.1 x.2),
          hproj_reg x.1.2 _ x.2⟩, x.1.1, ⟨x.1.2, hreg_inj x.1 x.2, rfl⟩⟩
      invFun := fun z => ⟨(z.2.1, z.2.2.1),
          hback z.2.2.1 z.2.2.2.choose z.1.1 z.1.2 z.2.2.2.choose_spec⟩
      left_inv := fun x => rfl
      right_inv := by
        rintro ⟨⟨p, hp⟩, γ, i, hex⟩
        apply hkey
        · apply Subtype.ext
          obtain ⟨hi, hip⟩ := hex
          exact hip
        · rfl
        · rfl }
  have hsub : (fun x : (Fin (n + 1) → Γ) × IP =>
      if torusFirstStepImageBulkLarge T a x then 0 else f x).support ⊆
        {x | ¬ torusFirstStepImageBulkLarge T a x} := by
    intro x hx
    by_contra h
    exact hx (if_pos (not_not.mp h))
  have hstep1 : (∑' x, if torusFirstStepImageBulkLarge T a x then 0 else f x) = ∑' x : RP, f x.1 := by
    rw [← tsum_subtype_eq_of_support_subset hsub]
    exact tsum_congr fun x => if_neg x.2
  have hsRP : Summable (fun x : RP => f x.1) := hs.comp_injective Subtype.val_injective
  have hsSig : Summable (fun z : Σ p : RT, Fib p => f (z.2.1, z.2.2.1)) := by
    have h := (E.symm.summable_iff (f := fun x : RP => f x.1)).mpr hsRP
    exact h
  have hstep2 : (∑' x : RP, f x.1) = ∑' p : RT, ∑' x : Fib p, f (x.1, x.2.1) := by
    rw [← E.symm.tsum_eq]
    exact hsSig.tsum_sigma
  have hind : (fun p : IT => if torusFirstStepImageTorusLarge T a p then 0 else fib p) =
      {p : IT | ¬ torusFirstStepImageTorusLarge T a p}.indicator fib := by
    funext p
    by_cases h : torusFirstStepImageTorusLarge T a p <;> simp [h, Set.indicator_apply]
  refine ⟨?_, ?_⟩
  · rw [hind]
    exact (summable_subtype_iff_indicator (s := {p : IT | ¬ torusFirstStepImageTorusLarge T a p})
      (f := fib)).mp hsSig.sigma
  have hsub2 : (fun p : IT => if torusFirstStepImageTorusLarge T a p then 0 else fib p).support ⊆
        {p | ¬ torusFirstStepImageTorusLarge T a p} := by
    intro p hp
    by_contra h
    exact hp (if_pos (not_not.mp h))
  rw [hstep1, hstep2, ← tsum_subtype_eq_of_support_subset hsub2]
  exact tsum_congr fun p => (if_neg p.2).symm

/-- On a regular projected tuple, the signed physical row fibre has
one free period per input and per nonroot output and one independent
thin/fat label per input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkFibre_eq_tsum_periods
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (T : RGTorusShape) (hT : T ∈ A.tori)
    (y : Fin 3 → ℂ) (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    {m : ℕ} (p : Fin (m + 1) → RGPlanarPattern)
    (hsmall : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex)) :
    let Γ := rgPeriodLattice T.basis
    let P v := torusFirstTrees_projectPlanarPattern T (p v) (hi v)
    let projected : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      ⟨m, fun v => .inl (P v)⟩
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    (∑' x : (Fin (n + 1) → Γ) ×
        {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
          ∃ h, torusFirstStepCanonicalTupleProject T i h = projected},
      f (x.1, x.2.val)) =
      ∑' x : (Fin (n + 1) → Γ) × ((Fin (m + 1) → Γ) × (Fin (m + 1) → Bool)),
        f (x.1, ⟨m, fun v => firstBulkInputTranslation (x.2.1 v).val (p v, x.2.2 v)⟩) := by
  intro Γ P projected f
  have hp (v) : torusFirstStepPlanarPatternProjection T (p v) = some (P v) :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T (p v) (P v)).mpr ⟨hi v, rfl⟩
  let ePattern v := torusFirstStep_planarPatternFibre_equiv A T hT (p v) (hsmall v) (P v) (hp v)
  let eInput (v : Fin (m + 1)) :=
    (((Equiv.neg Γ).trans (ePattern v)).prodCongr (Equiv.refl Bool)).trans
      (torusFirstStep_canonicalInputFibreEquiv T (P v)).symm
  let E := (Equiv.arrowProdEquivProdArrow _ (fun _ => Γ) (fun _ => Bool)).symm.trans
    ((Equiv.piCongrRight eInput).trans (torusFirstStep_canonicalTupleFibreEquiv T m (fun v => .inl (P v))))
  rw [← ((Equiv.refl (Fin (n + 1) → Γ)).prodCongr E).tsum_eq]
  refine tsum_congr fun x => congrArg (fun i => f (x.1, i)) ?_
  change (E x.2).val = _
  have hE : (E x.2).val = ⟨m, fun v => (eInput v (x.2.1 v, x.2.2 v)).val⟩ := by
    unfold E torusFirstStep_canonicalTupleFibreEquiv
    rfl
  rw [hE]
  refine congrArg (Sigma.mk (β := fun k => Fin (k + 1) → FirstTreeCanonicalInput) m) (funext fun v => ?_)
  unfold eInput torusFirstStep_canonicalInputFibreEquiv ePattern
    torusFirstStep_planarPatternFibre_equiv torusFirstStep_planarPatternFibreEquiv
  change (firstBulkTranslatePattern (-(-(x.2.1 v)).val) (p v), x.2.2 v) = _
  simp only [AddSubgroup.coe_neg, neg_neg]
  rfl

end TiltedIsing.Impl.Transfer
