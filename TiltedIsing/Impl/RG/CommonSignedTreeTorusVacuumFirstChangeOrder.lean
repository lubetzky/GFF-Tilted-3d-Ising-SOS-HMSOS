-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
import Mathlib.Tactic

/-! # Signed summation of the named vacuum changes at one connected order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

private abbrev RegularChanges
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :=
  Σ _ : Fin 2, Σ a : VacuumRegularAllocatedHistory D T (k := k+1) e, a.Lifts hT × a.Change

private abbrev ExceptionalChanges
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :=
  Σ i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0,
    (Σ _ : {owner : Fin (m+1) → Fin (k+1) //
        VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1},
      VacuumFirstExceptionalEndpoint D i.1 × PhysicalVacuumCovarianceChange i)

private theorem not_regular_of_firstExceptional
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {p : Fin k → TorusFirstTreesInput T J} (endpoint : VacuumFirstExceptionalEndpoint D p) :
    ¬ VacuumRegularInputs D p := by
  intro h
  obtain ⟨Q, hQ, hlarge⟩ := endpoint.property.1
  exact (not_lt_of_ge hlarge) (h endpoint.val Q hQ)

private def firstChangeEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :
    RegularChanges D hT e k ⊕
      (ExceptionalChanges D T e k ⊕
        (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner)) ≃
      PhysicalVacuumFirstChangeIndex D hT e k where
  toFun
    | .inl ⟨j, a, u, c⟩ => .regular j a u c
    | .inr (.inl ⟨i, owner, v, c⟩) => .exceptional i owner.val owner.property.1 v c
    | .inr (.inr ⟨owner, row⟩) => .omitted owner row
  invFun
    | .regular j a u c => .inl ⟨j,a,u,c⟩
    | .exceptional i owner h v c =>
      .inr (.inl ⟨i,⟨owner,h,not_regular_of_firstExceptional D v⟩,v,c⟩)
    | .omitted owner row => .inr (.inr ⟨owner,row⟩)
  left_inv := by rintro (⟨j,a,u,c⟩ | (⟨i,⟨owner,h⟩,v,c⟩ | ⟨owner,row⟩)) <;> rfl
  right_inv := by intro z; cases z <;> rfl

private theorem tsum_finite_sigma_of_norm
    {A : Type*} [Finite A] {I : A → Type*} (f : (a : A) → I a → ℂ)
    (h : ∀ a, Summable (fun i => ‖f a i‖)) :
    Summable (fun v : Σ a, I a => ‖f v.1 v.2‖) ∧
      (∑' v : Σ a, I a, f v.1 v.2) = ∑' a, ∑' i, f a i := by
  have hm : Summable (fun v : Σ a, I a => ‖f v.1 v.2‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨h, Summable.of_finite⟩
  exact ⟨hm, hm.of_norm.tsum_sigma⟩

private theorem exceptionalChanges_tsum_eq
    {I A : Type*} [Fintype I] [Fintype A] {M C : I → Type*}
    [∀ i, Finite (M i)] [∀ i, Fintype (C i)]
    (selected : I → A → Prop) (row : (i : I) → A → C i → ℂ) :
    (∑' z : Σ i : I, Σ _ : {a : A // selected i a}, M i × C i,
      row z.1 z.2.1.val z.2.2.2) =
      ∑ i : I, ∑ a : A, @ite ℂ (selected i a) (Classical.propDecidable _)
        (∑' _ : M i, ∑ c, row i a c) 0 := by
  have fibre (i : I) :
      (∑' z : Σ _ : {a : A // selected i a}, M i × C i, row i z.1.val z.2.2) =
        ∑ a : A, @ite ℂ (selected i a) (Classical.propDecidable _)
          (∑' _ : M i, ∑ c, row i a c) 0 := by
    let f (a : A) := ∑' _ : M i, ∑ c, row i a c
    have hm (a : {a : A // selected i a}) :
        (∑' z : M i × C i, row i a.val z.2) = f a.val := by
      rw [Summable.tsum_prod Summable.of_finite]
      simp only [f, tsum_fintype]
    rw [Summable.tsum_sigma Summable.of_finite]
    simp_rw [hm]
    calc
      (∑' a : {a : A // selected i a}, f a.val) =
          ∑' a, Set.indicator {a | selected i a} f a := tsum_subtype _ f
      _ = _ := by rw [tsum_fintype]; rfl
  rw [Summable.tsum_sigma Summable.of_finite, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => fibre i

private theorem hasSum_firstChange_of_parts
    {R H K J : Type*} (equiv : R ⊕ (H ⊕ K) ≃ J)
    (regular : R → ℂ) (exceptional : H → ℂ) (omitted : K → ℂ) (row : J → ℂ)
    (he : ∀ z, row (equiv z) = Sum.elim regular (Sum.elim exceptional omitted) z)
    {a b c : ℂ}
    (hr : Summable (fun z => ‖regular z‖)) (hs : Summable (fun z => ‖exceptional z‖))
    (ht : Summable (fun z => ‖omitted z‖))
    (ha : (∑' z, regular z) = a) (hb : (∑' z, exceptional z) = b)
    (hc : (∑' z, omitted z) = c) :
    Summable (fun z => ‖row z‖) ∧ HasSum row (a+b+c) := by
  have hOuter : Summable (fun z : H ⊕ K => ‖Sum.elim exceptional omitted z‖) :=
    Summable.sum _ hs ht
  have hSpl : Summable (fun z : R ⊕ (H ⊕ K) => ‖Sum.elim regular (Sum.elim exceptional omitted) z‖) :=
    Summable.sum _ hr hOuter
  have hrow : Summable (fun z => ‖row z‖) := by
    apply equiv.summable_iff.mp
    change Summable (fun z => ‖row (equiv z)‖)
    simp_rw [he]
    exact hSpl
  refine ⟨hrow, hrow.of_norm.hasSum_iff.mpr ?_⟩
  rw [← equiv.tsum_eq row]
  simp_rw [he]
  rw [Summable.tsum_sum (f := Sum.elim regular (Sum.elim exceptional omitted)) hr.of_norm hOuter.of_norm]
  change (∑' z, regular z) + (∑' z : H ⊕ K, Sum.elim exceptional omitted z) = _
  rw [Summable.tsum_sum (f := Sum.elim exceptional omitted) hs.of_norm ht.of_norm]
  change (∑' z, regular z) + ((∑' z, exceptional z) + ∑' z, omitted z) = _
  rw [ha,hb,hc,add_assoc]

private theorem firstChange_order_algebra (q₀ q₁ p₀ p₁ exception m₀ m₁ : ℂ) :
    (q₁-p₁ - (q₀-p₀)) + exception + (m₀-m₁) =
      (q₁-q₀+exception) - ((p₁+m₁) - (p₀+m₀)) := by ring

/-- At every positive connected order, the physical logarithm coefficient
minus the difference of the two bare planar cutoff coefficients is the
absolutely convergent sum of the named first-change rows. The omitted
planar mass is required at each cutoff. The regular planar summability
is a consequence of covariance periodization. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_hasSum_order_word_of_periodization_and_omittedMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ)
    (hOmitted : ∀ j : Fin 2,
      Summable (fun v : (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner) =>
        ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          v.1 v.2.1 v.2.2.1 j‖)) :
    let row := physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (k := k)
    let A := VacuumRegularAllocatedHistory D T (k := k+1) e
    let F (a : A) :=
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a.1 // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT e a.1 u = a.2.1}
    let bare (j : Fin 2) :=
      (∑' u : Σ a : A, F a,
        physicalVacuumPlanarCutoffRow D β ξ hT cut S O e u.1.1 u.1.2.1 u.1.2.2 u.2 j) +
      (∑' v : (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner),
        physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          v.1 v.2.1 v.2.2.1 j)
    let read := coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 (k+1)) e
    Summable (fun z => ‖row z‖) ∧ HasSum row (read - (bare 1 - bare 0)) := by
  intro row A F bare read
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites
  let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
  let P (j : Fin 2) (a : A) (u : F a) :=
    physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a.1 a.2.1 a.2.2 u j
  let Q (j : Fin 2) (a : A) :=
    physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist (C j) e a.outer a.1
  let R := RegularChanges D hT e k
  let H := ExceptionalChanges D T e k
  let K := (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner)
  let reg (j : Fin 2) (a : A) (v : a.Lifts hT × a.Change) :=
    physicalVacuumRegularFirstChange D β ξ hT G cut S O r e j a v.1 v.2
  let sign (j : Fin 2) : ℂ := if j = 1 then 1 else -1
  let regular (z : R) := sign z.1 * reg z.1 z.2.1 z.2.2
  let exc (i : I) owner c := physicalVacuumAllocatedChange D β ξ hT cut G.twist C e i owner c
  let exceptional (z : H) := exc z.1 z.2.1.val z.2.2.2
  let omitRow (j : Fin 2) (v : K) :=
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
      v.1 v.2.1 v.2.2.1 j
  let omitted (v : K) := omitRow 0 v - omitRow 1 v
  let torus : R ⊕ (H ⊕ K) ≃ PhysicalVacuumFirstChangeIndex D hT e k :=
    firstChangeEquiv D hT e k
  let planarSum (j : Fin 2) := ∑' z : Σ a : A, F a, P j z.1 z.2
  let torusSum (j : Fin 2) := ∑' a : A, Q j a
  have hLocal (j : Fin 2) (a : A) :
      Summable (fun v => ‖reg j a v‖) ∧ Summable (fun u => ‖P j a u‖) ∧
        HasSum (reg j a) (Q j a - ∑' u, P j a u) :=
    physicalVacuumFirstChange_regularFibre_hasSum_of_periodization
      D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r j (himage j) e a
  have hRegular (j : Fin 2) :
      Summable (fun z : Σ a : A, a.Lifts hT × a.Change => ‖sign j * reg j z.1 z.2‖) ∧
        (∑' z : Σ a : A, a.Lifts hT × a.Change, sign j * reg j z.1 z.2) =
          sign j * (torusSum j - planarSum j) := by
    have hr := tsum_finite_sigma_of_norm (reg j) (fun a => (hLocal j a).1)
    have hp := tsum_finite_sigma_of_norm (P j) (fun a => (hLocal j a).2.1)
    refine ⟨?_, ?_⟩
    · simpa only [norm_mul] using hr.1.mul_left ‖sign j‖
    · rw [tsum_mul_left, hr.2]
      unfold torusSum planarSum
      rw [hp.2, ← Summable.tsum_sub Summable.of_finite Summable.of_finite]
      congr 1
      exact tsum_congr fun a => (hLocal j a).2.2.tsum_eq
  have hReg : Summable (fun z => ‖regular z‖) :=
    (tsum_finite_sigma_of_norm (fun j (z : Σ a : A, a.Lifts hT × a.Change) =>
      sign j * reg j z.1 z.2) (fun j => (hRegular j).1)).1
  have hRS : (∑' z, regular z) = (torusSum 1 - planarSum 1) - (torusSum 0 - planarSum 0) := by
    rw [hReg.of_norm.tsum_sigma, tsum_fintype, Fin.sum_univ_two]
    change ((∑' z : Σ a : A, a.Lifts hT × a.Change, sign 0 * reg 0 z.1 z.2) +
      (∑' z : Σ a : A, a.Lifts hT × a.Change, sign 1 * reg 1 z.1 z.2)) = _
    rw [(hRegular 0).2, (hRegular 1).2]
    simp only [sign, Fin.zero_ne_one, ite_false, ite_true, neg_one_mul, one_mul]
    abel
  have hEx : Summable (fun z => ‖exceptional z‖) := Summable.of_finite
  have hOm : Summable (fun z => ‖omitted z‖) :=
    ((hOmitted 0).add (hOmitted 1)).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => norm_sub_le _ _
  have hSum (z : R ⊕ (H ⊕ K)) :
      row (torus z) = Sum.elim regular (Sum.elim exceptional omitted) z := by
    rcases z with ⟨j,a,u,c⟩ | (⟨i,owner,v,c⟩ | ⟨owner,z⟩) <;> rfl
  let excluded :=
    ∑ i : I, ∑ owner : Fin (m+1) → Fin (k+1),
      @ite ℂ (VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1)
        (Classical.propDecidable _) (∑' _mark : VacuumFirstExceptionalEndpoint D i.1,
          ∑ c, exc i owner c) 0
  have hES : (∑' z, exceptional z) = excluded :=
    exceptionalChanges_tsum_eq
      (M := fun i => VacuumFirstExceptionalEndpoint D i.1)
      (fun i owner => VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1) exc
  have hread : read = (torusSum 1 - torusSum 0) + excluded :=
    physicalTorusNativeVacuumOrder_readout_eq_regularCutoff_and_exceptional D β ξ hT G S O cut r G.sites e k
  have hb (j : Fin 2) : bare j = planarSum j + ∑' z, omitRow j z := rfl
  have ho : (∑' z, omitted z) = (∑' z, omitRow 0 z) - ∑' z, omitRow 1 z :=
    (hOmitted 0).of_norm.tsum_sub (hOmitted 1).of_norm
  rw [hread, hb 0, hb 1, ← firstChange_order_algebra]
  exact hasSum_firstChange_of_parts torus regular exceptional omitted row hSum hReg hEx hOm hRS hES ho

/-- The signed order identity at two labelled source slots, with the
bare sums on the cutoff-order carrier. The slots may repeat one
edge. -/
theorem physicalVacuumFirstChange_hasSum_order_of_periodization_and_omittedMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) (k : ℕ)
    (hOmitted : ∀ j : Fin 2,
      Summable (fun v : VacuumOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k =>
        ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          v.1 v.2.1 v.2.2.1 j‖)) :
    let row := physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (k := k)
    let bare (j : Fin 2) := physicalVacuumPlanarCutoffOrder D β ξ hT cut S O e j k
    let read := coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 (k+1)) e
    Summable (fun z => ‖row z‖) ∧ HasSum row (read - (bare 1 - bare 0)) := by
  exact physicalVacuumFirstChange_hasSum_order_word_of_periodization_and_omittedMass
    D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage e k hOmitted

end TiltedIsing.Impl.RG.Packet3

