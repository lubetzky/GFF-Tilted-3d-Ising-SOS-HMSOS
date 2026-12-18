-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFiberExterior

/-! # Actual quotient fiber equivalence under local reference replacement

See the proof of Lemma 4.10 [`lem:periodic-locality`]: locality is an equivalence of configurations, with
an unchanged Boltzmann weight, including noncontractible supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

theorem periodicReplaceExterior_inverse (h g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (hsupport : PlaneDiffSupport σ h = D) :
    periodicReplaceExterior h D (periodicReplaceExterior g D σ) = σ := by
  funext c
  by_cases hc : squareOfCube c ∈ D
  · simp [periodicReplaceExterior, hc]
  · have hn : squareOfCube c ∉ PlaneDiffSupport σ h := by rwa [hsupport]
    simpa [periodicReplaceExterior, hc] using
      (eq_sosSpin_of_not_mem_diffSupport hn).symm

/-- An equivalence of the actual fixed-support quotient one-step fibers,
with no finiteness requirement on the lifted support; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def quotientFiberExteriorEquiv (Q : FiniteTransverseQuotient)
    (h g : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (heq : ∀ x ∈ nbhd1 (quotientSupportLift Q D), h.1 x = g.1 x) :
    {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D} ≃
      {s : QuotientOneStepFiber Q g // quotientFiberDefectSupport Q g s = D} where
  toFun := quotientFiberReplaceExterior Q h g D heq
  invFun := quotientFiberReplaceExterior Q g h D (fun x hx => (heq x hx).symm)
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    apply periodicReplaceExterior_inverse
    exact (quotientFiberDefectSupport_lift_set Q _ σ.val).trans
      (congrArg (quotientSupportLift Q) σ.property)
  right_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    apply periodicReplaceExterior_inverse
    exact (quotientFiberDefectSupport_lift_set Q _ σ.val).trans
      (congrArg (quotientSupportLift Q) σ.property)

private theorem nbhd1_of_dist {D : Set Square} {x y : Square}
    (hy : y ∈ D) (hd : sqStarDist x y ≤ 1) : x ∈ nbhd1 D := by
  change sInf ((fun v => (sqStarDist x v : WithTop ℕ)) '' D) ≤ 1
  exact (sInf_le (Set.mem_image_of_mem _ hy)).trans (by exact_mod_cast hd)

/-- Both columns of an incident geometric edge lie in the lifted unit
neighborhood, even when that edge is a quotient loop. -/
theorem quotientEdgeLift_mem_nbhd1 (Q : FiniteTransverseQuotient)
    (D : Set (TransverseQuotientSites Q)) (e : QuotientEdgeOrbit Q)
    (he : quotientEdgeTouchesSupport D e) :
    (quotientEdgeLift Q e).1 ∈ nbhd1 (quotientSupportLift Q D) ∧
      (quotientEdgeLift Q e).2 ∈ nbhd1 (quotientSupportLift Q D) := by
  have ht := (quotientEdgeLift_endpoints Q e).1
  have hh := (quotientEdgeLift_endpoints Q e).2
  have hd : sqStarDist (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 ≤ 1 := by
    rcases e with ⟨v, j⟩
    fin_cases j <;> simp [quotientEdgeLift, quotientDirectionVector, sqStarDist_eq_supDist,
      Prod.add_def]
  have hdr : sqStarDist (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1 ≤ 1 := by
    simpa only [sqStarDist, SimpleGraph.dist_comm] using hd
  rcases he with he | he
  · have hm : (quotientEdgeLift Q e).1 ∈ quotientSupportLift Q D := by
      change QuotientAddGroup.mk _ ∈ D
      rwa [ht]
    exact ⟨periodicSupport_mem_nbhd1 _ hm, nbhd1_of_dist hm hdr⟩
  · have hm : (quotientEdgeLift Q e).2 ∈ quotientSupportLift Q D := by
      change QuotientAddGroup.mk _ ∈ D
      rwa [hh]
    exact ⟨nbhd1_of_dist hm hd, periodicSupport_mem_nbhd1 _ hm⟩

/-- Quotient excess uses only the columns in the lifted unit neighborhood.
The edge labels and their multiplicities are retained; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem quotientPreimageExcessOn_eq_of_localColumns (Q : FiniteTransverseQuotient)
    (D : Set (TransverseQuotientSites Q)) (σ τ : Cube → Bool)
    (heq : ∀ x ∈ nbhd1 (quotientSupportLift Q D), column σ x = column τ x) :
    quotientPreimageExcessOn Q σ D = quotientPreimageExcessOn Q τ D := by
  classical
  unfold quotientPreimageExcessOn
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ D
    · have hm : quotientSiteRepresentative Q v ∈ quotientSupportLift Q D := by
        simpa [quotientSupportLift, quotientSiteRepresentative_spec] using hv
      simp only [if_pos hv, dots, dotLevels, heq _ (periodicSupport_mem_nbhd1 _ hm)]
    · simp [hv]
  · congr 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : quotientEdgeTouchesSupport D e
    · obtain ⟨hx, hy⟩ := quotientEdgeLift_mem_nbhd1 Q D e he
      simp only [if_pos he, arrMin, arrows, arrowLevels, heq _ hx, heq _ hy]
    · simp [he]


/-- The actual configuration equivalence preserves quotient excess exactly. -/
theorem quotientFiberExteriorEquiv_excess (Q : FiniteTransverseQuotient)
    (h g : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (heq : ∀ x ∈ nbhd1 (quotientSupportLift Q D), h.1 x = g.1 x)
    (σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D}) :
    quotientFiberExcess Q g (quotientFiberExteriorEquiv Q h g D heq σ).val =
      quotientFiberExcess Q h σ.val := by
  have hs := (quotientFiberDefectSupport_lift_set Q h σ.val).trans
    (congrArg (quotientSupportLift Q) σ.property)
  have hl := periodicReplaceExterior_agrees h.val g.val _ σ.val.val hs heq
  unfold quotientFiberExcess
  rw [(quotientFiberExteriorEquiv Q h g D heq σ).property, σ.property]
  apply quotientPreimageExcessOn_eq_of_localColumns
  intro x hx
  funext z
  exact (hl (x.1, x.2, z) hx).symm

/-- Actual quotient defect activities depend only on the local reference heights;
this is the equal-coordinate case of the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem quotientDefectActivity_eq_of_localHeight (β : ℝ) (Q : FiniteTransverseQuotient)
    (h g : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (heq : ∀ x ∈ nbhd1 (quotientSupportLift Q D), h.1 x = g.1 x) :
    quotientDefectActivity β Q h D = quotientDefectActivity β Q g D := by
  let e := quotientFiberExteriorEquiv Q h g D heq
  unfold quotientDefectActivity
  calc
    (∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ.val)) =
      ∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q g (e σ).val) := by
          apply tsum_congr
          intro σ
          unfold quotientFiberBoltzmannWeight
          rw [show quotientFiberExcess Q g (e σ).val = quotientFiberExcess Q h σ.val from
            quotientFiberExteriorEquiv_excess Q h g D heq σ]
    _ = _ := e.tsum_eq (fun σ =>
      ENNReal.ofReal (quotientFiberBoltzmannWeight β Q g σ.val))

end
end TiltedIsing.Impl.RG
