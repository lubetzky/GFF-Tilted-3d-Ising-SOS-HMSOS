-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicBudgetFootprint
public import TiltedIsing.Impl.Interface.FirstFiberBudgetSumForm
public import TiltedIsing.Impl.RG.MixedSummandSplit

/-! # Actual periodic mixed coefficients fit the physical quotient budget

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Connectivity and
compatibility are transported using paths in the lifted support. The
sum comparison keeps the actual constrained periodic HMSOS activities.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
noncomputable section
open scoped Classical
attribute [local instance] Classical.propDecidable
local instance periodicMixedBudgetTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance periodicMixedBudgetSiteEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A walk inside the covering support projects to reachability inside
the induced quotient support; collapsed edges become length-zero paths. -/
theorem periodicSupportWalk_quotientReachable {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) {a b : periodicSupportLift D}
    (p : (sqStarGraph.induce (periodicSupportLift D)).Walk a b) :
    ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
      (D : Set (TransverseTorus n Θ₁ Θ₂))).Reachable
      ⟨QuotientAddGroup.mk a.val,a.property⟩ ⟨QuotientAddGroup.mk b.val,b.property⟩ := by
  induction p with
  | @nil a => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab p ih =>
    by_cases he : (QuotientAddGroup.mk a.val : TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk b.val
    · have he' : (⟨QuotientAddGroup.mk a.val,a.property⟩ : ↥(D : Set (TransverseTorus n Θ₁ Θ₂))) =
          ⟨QuotientAddGroup.mk b.val,b.property⟩ := Subtype.ext he
      rw [he']
      exact ih
    · have hadj : ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
          (D : Set (TransverseTorus n Θ₁ Θ₂))).Adj
          ⟨QuotientAddGroup.mk a.val,a.property⟩ ⟨QuotientAddGroup.mk b.val,b.property⟩ :=
        ⟨he,Or.inr ⟨a.val,b.val,rfl,rfl,hab⟩⟩
      exact hadj.reachable.trans ih

/-- The lifted-path connectivity implies connectedness of the
induced quotient support, with no path leaving D. -/
theorem PeriodicSupportConnected.quotientGraph {n Θ₁ Θ₂ : ℕ+}
    {D : Finset (TransverseTorus n Θ₁ Θ₂)} (hD : PeriodicSupportConnected D) :
    ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
      (D : Set (TransverseTorus n Θ₁ Θ₂))).Connected := by
  letI : Nonempty ↥(D : Set (TransverseTorus n Θ₁ Θ₂)) := by
    obtain ⟨a,ha⟩ := hD.1
    exact ⟨⟨a,ha⟩⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective a.val
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective b.val
  have hxD : x ∈ periodicSupportLift D := by change QuotientAddGroup.mk x ∈ D; simpa [hx] using a.property
  have hyD : y ∈ periodicSupportLift D := by change QuotientAddGroup.mk y ∈ D; simpa [hy] using b.property
  obtain ⟨z,hz,⟨p⟩⟩ := hD.2 ⟨x,hxD⟩ ⟨y,hyD⟩
  have hp := periodicSupportWalk_quotientReachable D p
  have ha : (⟨QuotientAddGroup.mk x,hxD⟩ : ↥(D : Set (TransverseTorus n Θ₁ Θ₂))) = a := Subtype.ext hx
  have hb : (⟨QuotientAddGroup.mk z.val,z.property⟩ : ↥(D : Set (TransverseTorus n Θ₁ Θ₂))) = b :=
    Subtype.ext (hz.trans hy)
  simpa only [ha,hb] using hp

/-- Covering-plane separation is precisely strong enough for the
actual quotient compatible-family budget. -/
theorem periodicMixedCompatible_quotient {n Θ₁ Θ₂ : ℕ+}
    {D E : Finset (TransverseTorus n Θ₁ Θ₂)} (h : periodicMixedCompatible D E)
    (v w : TransverseTorus n Θ₁ Θ₂) (hv : v ∈ D) (hw : w ∈ E) :
    ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w := by
  rintro (he | ⟨x,y,hx,hy,hxy⟩)
  · obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective v
    exact h x hv x (by change QuotientAddGroup.mk x ∈ E; exact he.symm ▸ hw) (Or.inl rfl)
  · apply h x (by change QuotientAddGroup.mk x ∈ D; exact hx.symm ▸ hv)
      y (by change QuotientAddGroup.mk y ∈ E; exact hy.symm ▸ hw)
    exact Or.inr hxy

/-- Every contributing periodic mixed family satisfies the actual
physical first-fiber patch budget test. -/
theorem periodicMixedSummand_mem_firstBudget {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hF : IsPeriodicMixedSummand φ B L R hR P F) :
    F ∈ interfaceFirstBudgetFamilies (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight (periodicPatternBudgetPatch φ P) := by
  apply interfaceFirstBudgetFamilies_of_supports (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight (periodicPatternBudgetPatch φ P) F
  · intro D hD
    have hconn := hF.1 D hD
    apply interfaceFirstBudgetSupports_of_footprint (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight (periodicPatternBudgetPatch φ P) D hconn.1 hconn.quotientGraph
    apply periodicFootprint_subset_budgetPatch φ P D
    intro q hq
    have he := hF.2.2.2
    rw [he]
    apply Finset.mem_biUnion.mpr
    refine ⟨D,hD,?_⟩
    exact periodicFootprintPattern_subset_enlarged φ D B L R hR hq
  · intro D hD E hE hne v hv w hw
    exact periodicMixedCompatible_quotient (hF.2.1 D hD E hE hne) v w hv hw

/-- The full actual periodic mixed coefficient is bounded by the
actual physical first-fiber gas on a patch of at most |P| faces. -/
theorem periodicMixedCoefficient_le_firstBudget {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B L R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β) B L R hR P ≤
      interfaceFirstBudgetSum β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight (periodicPatternBudgetPatch φ P) := by
  rw [interfaceFirstBudgetSum_eq_tsum]
  unfold periodicMixedCoefficient
  apply ENNReal.tsum_le_tsum
  intro F
  by_cases hF : IsPeriodicMixedSummand φ B L R hR P F
  · simp only [if_pos hF]
    split_ifs with hmem
    · apply Finset.prod_le_prod'
      intro D hD
      exact periodicHmsosDefectActivity_le φ β D
    · exact False.elim (hmem (periodicMixedSummand_mem_firstBudget φ B L R hR P F hF))
  · simp only [if_neg hF]
    exact bot_le

/-- The numerical fat estimate transfers to all periodic patterns with
actual constrained HMSOS activities, uniformly in the physical torus. -/
theorem mixedEnvelopes_torusFatBound :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) := by
  obtain ⟨C,β₀,hC,h⟩ := interfacePositiveBudget_uniformFirstFiber
  refine ⟨C,β₀,hC,?_⟩
  intro β hβ n Θ₁ Θ₂ φ B L R d hR P
  have hsub : periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P ≤
      periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β) B L R hR P := by
    apply ENNReal.tsum_le_tsum
    intro F
    split_ifs <;> simp_all
  apply hsub.trans ((periodicMixedCoefficient_le_firstBudget φ β B L R hR P).trans
    ((h β hβ (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight (periodicPatternBudgetPatch φ P)).trans ?_))
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast periodicPatternBudgetPatch_card_le φ P)
    (by positivity)

end
end TiltedIsing.Impl.Lozenge
