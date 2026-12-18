-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FirstFiberTruncation
public import TiltedIsing.Impl.Tetris.SortingIteration

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- The period-cell area of the inner reference, counted as its finite carrier of dots and arrow
plaquettes before projection. -/
noncomputable def sosInnerReferenceArea (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : ℕ :=
  (quotientReferenceWindowAll Q h).card

/-- The quotient reference carrier counts one dot per site and one arrow for every integer
height increment on every direction-labelled edge orbit. -/
theorem quotientReferenceWindowAll_card (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) [Fintype (QuotientEdgeOrbit Q)] :
    sosInnerReferenceArea Q h =
      Nat.card (TransverseQuotientSites Q) +
        ∑ e : QuotientEdgeOrbit Q,
          Int.natAbs (h.1 (quotientEdgeLift Q e).2 -
            h.1 (quotientEdgeLift Q e).1) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype (QuotientReferenceArrowOccurrence Q h) := inferInstance
  let dots := (Finset.univ : Finset (TransverseQuotientSites Q)).image
    (QuotientReferencePlaquette.dot (Q := Q) (h := h))
  let arrows := (Finset.univ : Finset (QuotientReferenceArrowOccurrence Q h)).image
    (QuotientReferencePlaquette.arrow (Q := Q) (h := h))
  have hdisj : Disjoint dots arrows := by
    apply Finset.disjoint_left.mpr
    intro q hqDot hqArrow
    rcases Finset.mem_image.mp hqDot with ⟨v, _, hv⟩
    rcases Finset.mem_image.mp hqArrow with ⟨a, _, ha⟩
    cases hv
    cases ha
  have hdot : dots.card = Fintype.card (TransverseQuotientSites Q) := by
    dsimp [dots]
    rw [Finset.card_image_of_injective]
    · simp
    · intro v w hvw
      exact QuotientReferencePlaquette.dot.inj hvw
  have harrow : arrows.card = Fintype.card (QuotientReferenceArrowOccurrence Q h) := by
    dsimp [arrows]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact QuotientReferencePlaquette.arrow.inj hab
  have hcardArrow : Fintype.card (QuotientReferenceArrowOccurrence Q h) =
      ∑ e : QuotientEdgeOrbit Q,
        Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) := by
    simp [QuotientReferenceArrowOccurrence, Fintype.card_sigma, Fintype.card_fin]
  have hresult : (dots ∪ arrows).card =
      Nat.card (TransverseQuotientSites Q) +
        ∑ e : QuotientEdgeOrbit Q,
          Int.natAbs (h.1 (quotientEdgeLift Q e).2 -
            h.1 (quotientEdgeLift Q e).1) := by
    calc
      (dots ∪ arrows).card = dots.card + arrows.card :=
        Finset.card_union_of_disjoint hdisj
      _ = _ := by rw [hdot, harrow, hcardArrow]
      _ = _ := by rw [← Nat.card_eq_fintype_card]
  have hcarrier : quotientReferenceWindowAll Q h = dots ∪ arrows := by
    ext q
    cases q with
    | dot v => simp [quotientReferenceWindowAll, dots]
    | arrow a => simp [quotientReferenceWindowAll, arrows]
  rw [sosInnerReferenceArea, hcarrier]
  exact hresult

/-- The two arrow orientations of a graph configuration count the absolute height increment. -/
theorem sosSpin_arrowPair_natAbs (f : Square → ℤ) (x y : Square) :
    arrows (sosSpin f) x y + arrows (sosSpin f) y x = Int.natAbs (f y - f x) := by
  rw [arrows_sosSpin, arrows_sosSpin]
  generalize hd : f y - f x = d
  cases d with
  | ofNat a =>
      have hrev : f x - f y = -(a : ℤ) := by
        calc
          f x - f y = -(f y - f x) := by ring
          _ = -(a : ℤ) := by rw [hd]; simp
      rw [hrev]
      simp
  | negSucc a =>
      have hrev : f x - f y = (a : ℤ) + 1 := by
        calc
          f x - f y = -(f y - f x) := by ring
          _ = -Int.negSucc a := by rw [hd]
          _ = (a : ℤ) + 1 := by simp
      rw [hrev]
      have hpos : 0 ≤ (a : ℤ) + 1 := by omega
      rw [max_eq_left hpos]
      simp [Int.toNat_of_nonneg hpos]

/-- The absolute height increment on a quotient edge is independent of its chosen lift. -/
theorem quotientHeight_edgeGradient_lift (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (e : QuotientEdgeOrbit Q) (x : Square)
    (hx : QuotientAddGroup.mk x = e.1) :
    Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) =
      Int.natAbs (h.1 (x + quotientDirectionVector e.2) - h.1 x) := by
  let r := quotientSiteRepresentative Q e.1
  have hr : QuotientAddGroup.mk r = e.1 := quotientSiteRepresentative_spec Q e.1
  have hxr : QuotientAddGroup.mk x = QuotientAddGroup.mk r := hx.trans hr.symm
  have hmem : x - r ∈ Q.periods := QuotientAddGroup.eq_iff_sub_mem.mp hxr
  let p : Q.periods := ⟨x - r, hmem⟩
  have hxEq : x = r + (p : Square) := by
    dsimp [p]
    abel
  have hhead : x + quotientDirectionVector e.2 =
      (r + quotientDirectionVector e.2) + (p : Square) := by
    rw [hxEq]
    abel
  have htailPeriod := h.2 r p
  have hheadPeriod := h.2 (r + quotientDirectionVector e.2) p
  rw [quotientEdgeLift]
  rw [hhead, hxEq, hheadPeriod, htailPeriod]
  congr 1
  ring

/-- The canonical inner energy edge is the coordinate-labelled quotient edge lift. -/
theorem sosInnerPositiveEdge_eq_canonical (n Θ₂ : ℕ+)
    (p : Fin n × Fin Θ₂) (j : Fin 2) :
    innerEnergyPositiveEdge p j =
      (innerEnergyCanonicalSquare p,
        innerEnergyCanonicalSquare p + quotientDirectionVector j) := by
  fin_cases j <;> simp [innerEnergyPositiveEdge, innerEnergyCanonicalSquare,
    quotientDirectionVector, Prod.add_def]

/-- The quotient reference plaquette count is the dot-and-arrow energy of its graph surface,
reindexed on the canonical inner rectangle. -/
theorem sosInnerReferenceArea_eq_innerGasOrbitEnergy
    (n Θ₁ Θ₂ : ℕ+) (h : QuotientPeriodicHeight (innerQuotientCarrier n Θ₁ Θ₂)) :
    sosInnerReferenceArea (innerQuotientCarrier n Θ₁ Θ₂) h =
      innerGasOrbitEnergy n Θ₂ (sosSpin h.1) := by
  classical
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  have harea := quotientReferenceWindowAll_card Q h
  let e := innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂
  have hsiteCard : Nat.card (TransverseQuotientSites Q) = Fintype.card (Fin n × Fin Θ₂) := by
    calc
      Nat.card (TransverseQuotientSites Q) = Nat.card (Fin n × Fin Θ₂) :=
        (Nat.card_congr e).symm
      _ = Fintype.card (Fin n × Fin Θ₂) := Nat.card_eq_fintype_card
  have hgrad :
      (∑ v : QuotientEdgeOrbit Q,
        Int.natAbs (h.1 (quotientEdgeLift Q v).2 - h.1 (quotientEdgeLift Q v).1)) =
      ∑ pj : (Fin n × Fin Θ₂) × Fin 2,
        (arrows (sosSpin h.1) (innerEnergyPositiveEdge pj.1 pj.2).1
            (innerEnergyPositiveEdge pj.1 pj.2).2 +
          arrows (sosSpin h.1) (innerEnergyPositiveEdge pj.1 pj.2).2
            (innerEnergyPositiveEdge pj.1 pj.2).1) := by
    let E := e.prodCongr (Equiv.refl (Fin 2))
    symm
    exact Fintype.sum_equiv E
      (fun pj : (Fin n × Fin Θ₂) × Fin 2 =>
        arrows (sosSpin h.1) (innerEnergyPositiveEdge pj.1 pj.2).1
            (innerEnergyPositiveEdge pj.1 pj.2).2 +
          arrows (sosSpin h.1) (innerEnergyPositiveEdge pj.1 pj.2).2
            (innerEnergyPositiveEdge pj.1 pj.2).1)
      (fun v : QuotientEdgeOrbit Q =>
        Int.natAbs (h.1 (quotientEdgeLift Q v).2 - h.1 (quotientEdgeLift Q v).1))
      (by
        intro pj
        rcases pj with ⟨p, j⟩
        let x := innerEnergyCanonicalSquare p
        have hx : QuotientAddGroup.mk x = (e p) := rfl
        have hlift := quotientHeight_edgeGradient_lift Q h (e p, j) x hx
        have hEpj : E (p, j) = (e p, j) := by rfl
        rw [hEpj, sosInnerPositiveEdge_eq_canonical n Θ₂ p j]
        calc
          _ = Int.natAbs (h.1 (x + quotientDirectionVector j) - h.1 x) :=
            sosSpin_arrowPair_natAbs h.1 x (x + quotientDirectionVector j)
          _ = Int.natAbs (h.1 (quotientEdgeLift Q (e p, j)).2 -
                h.1 (quotientEdgeLift Q (e p, j)).1) := hlift.symm)
  unfold innerGasOrbitEnergy
  rw [harea, hsiteCard]
  have hdots : (∑ p : Fin n × Fin Θ₂, dots (sosSpin h.1)
      (innerEnergyCanonicalSquare p)) = Fintype.card (Fin n × Fin Θ₂) := by
    simp [dots_sosSpin]
  rw [hdots]
  rw [hgrad]
  simp only [Fintype.sum_prod_type]

/-- The quotient reference carrier has exactly the frozen Ising energy of the HMSOS period cell. -/
theorem sosInnerReferenceArea_eq_isingEnergy (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    sosInnerReferenceArea (innerQuotientCarrier n Θ₁ Θ₂)
      (innerReferenceHeight n Θ₁ Θ₂ M H) = TiltedIsing.isingEnergy n H.1 := by
  have hgraph : innerGasCoordinateSwap H.1 =
      sosSpin (innerReferenceHeight n Θ₁ Θ₂ M H).1 := by
    rw [innerH_coordinateSwap_eq_graph n Θ₁ Θ₂ M H]
    rfl
  calc
    sosInnerReferenceArea (innerQuotientCarrier n Θ₁ Θ₂)
        (innerReferenceHeight n Θ₁ Θ₂ M H) =
      innerGasOrbitEnergy n Θ₂
        (sosSpin (innerReferenceHeight n Θ₁ Θ₂ M H).1) :=
          sosInnerReferenceArea_eq_innerGasOrbitEnergy n Θ₁ Θ₂ _
    _ = innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap H.1) := by rw [← hgraph]
    _ = TiltedIsing.isingEnergy n H.1 :=
      (isingEnergy_eq_innerGasOrbitEnergy n Θ₁ Θ₂ M H.1 H.2.1).symm

/-- Empty quotient disagreement support forces the reference graph. -/
theorem quotientFiberDefectSupport_empty_eq_reference
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (q : QuotientOneStepFiber Q h)
    (hq : quotientFiberDefectSupport Q h q = ∅) :
    q = quotientGraphFiberState Q h := by
  have hfin : quotientFiberDefectSupportFinset Q h q = ∅ := by
    apply Finset.coe_injective
    simpa [quotientFiberDefectSupportFinset] using hq
  have hlift := quotientFiberDefectSupport_lift Q h q
  have hdiff : PlaneDiffSupport q.1 h.1 = ∅ := by
    rw [hlift, hfin]
    simp [quotientSupportLift]
  have hspin : q.1 = sosSpin h.1 := by
    funext c
    apply eq_sosSpin_of_not_mem_diffSupport
    rw [hdiff]
    simp
  apply Subtype.ext
  exact hspin.trans (by rfl)

/-- The exact-support quotient activity of the empty support is the reference state of weight one.
-/
theorem quotientDefectActivity_empty_eq_one (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :
    quotientDefectActivity β Q h (∅ : Set (TransverseQuotientSites Q)) = 1 := by
  classical
  let q₀ := quotientGraphFiberState Q h
  have hq₀ : quotientFiberDefectSupport Q h q₀ = ∅ := by
    ext v
    simp [q₀, quotientFiberDefectSupport, quotientGraphFiberState, PlaneDiffSupport]
  let A := {q : QuotientOneStepFiber Q h //
    quotientFiberDefectSupport Q h q = (∅ : Set (TransverseQuotientSites Q))}
  let e : A ≃ PUnit.{1} := {
    toFun := fun _ => PUnit.unit
    invFun := fun _ => ⟨q₀, hq₀⟩
    left_inv := fun q => Subtype.ext
      (quotientFiberDefectSupport_empty_eq_reference Q h q.1 q.2).symm
    right_inv := fun u => by cases u; rfl
  }
  have henergy : quotientFiberExcess Q h q₀ = 0 := by
    simp [quotientFiberExcess, q₀, quotientFiberDefectSupport,
      quotientGraphFiberState, quotientPreimageExcessOn, quotientEdgeTouchesSupport,
      PlaneDiffSupport]
  rw [quotientDefectActivity]
  have hsymm : e.symm PUnit.unit = ⟨q₀, hq₀⟩ := by
    apply Subtype.ext
    rfl
  calc
    (∑' q : A, ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h q.1)) =
        ∑' u : PUnit,
          ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h (e.symm u).1) :=
      (e.symm.tsum_eq (fun q : A =>
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h q.1))).symm
    _ = 1 := by
      rw [tsum_fintype]
      simp only [Finset.univ_unique, Finset.sum_singleton, hsymm,
        quotientFiberBoltzmannWeight, henergy]
      simp

/-- The number of reference arrows incident to a support is at most the complete reference
plaquette area. -/
theorem quotientReferenceArrowCount_le_innerArea (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :
    quotientReferenceArrowCount Q h D ≤ sosInnerReferenceArea Q h := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype (QuotientReferenceArrowOccurrence Q h) := inferInstance
  let allArrows := (Finset.univ : Finset (QuotientReferenceArrowOccurrence Q h)).image
    (QuotientReferencePlaquette.arrow (Q := Q) (h := h))
  have himage : allArrows.card = Fintype.card (QuotientReferenceArrowOccurrence Q h) := by
    dsimp [allArrows]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      cases hab
      rfl
  have hsubset : allArrows ⊆ quotientReferenceWindowAll Q h := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    simp [quotientReferenceWindowAll]
  have htotal :
      (∑ e : QuotientEdgeOrbit Q,
        Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1)) =
        Fintype.card (QuotientReferenceArrowOccurrence Q h) := by
    simp [QuotientReferenceArrowOccurrence, Fintype.card_sigma, Fintype.card_fin]
  have hle : quotientReferenceArrowCount Q h D ≤
      ∑ e : QuotientEdgeOrbit Q,
        Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) := by
    unfold quotientReferenceArrowCount
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  calc
    quotientReferenceArrowCount Q h D ≤ Fintype.card (QuotientReferenceArrowOccurrence Q h) := by
      rw [← htotal]
      exact hle
    _ = allArrows.card := himage.symm
    _ ≤ (quotientReferenceWindowAll Q h).card := Finset.card_le_card hsubset
    _ = sosInnerReferenceArea Q h := rfl

/-- A quotient state has a small pressure bound in the number of reference plaquettes. The
finite support sum is expanded over all quotient supports; its empty support contributes one. -/
theorem quotientFiberBoltzmannENNReal_le_exp_innerArea :
    ∃ t₀ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q), t₀ ≤ t →
      (∑' q : QuotientOneStepFiber Q h,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q)) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
          (sosInnerReferenceArea Q h : ℝ))) := by
  obtain ⟨tₐ, hactivity⟩ := quotientActivities_allSupports
  refine ⟨max 320 tₐ, 6, by norm_num, ?_⟩
  intro t Q h ht
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (Finset (TransverseQuotientSites Q)) := inferInstance
  have ht320 : 320 ≤ t := (le_max_left _ _).trans ht
  have hta : tₐ ≤ t := (le_max_right _ _).trans ht
  let V : Finset (TransverseQuotientSites Q) := Finset.univ
  let N : ℕ := V.card
  let A : ℝ := (sosInnerReferenceArea Q h : ℝ)
  let q : ℝ := Real.exp (-t)
  let c : ℝ := 2 * Real.exp (-t / 64)
  have hdot : N ≤ sosInnerReferenceArea Q h := by
    let dots := V.image (QuotientReferencePlaquette.dot (Q := Q) (h := h))
    have hcard : dots.card = N := by
      dsimp [dots, N, V]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        cases hab
        rfl
    have hsub : dots ⊆ quotientReferenceWindowAll Q h := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      simp [quotientReferenceWindowAll]
    dsimp [sosInnerReferenceArea]
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hNle : (N : ℝ) ≤ A := by
    dsimp [A]
    exact_mod_cast hdot
  have hApos : 0 ≤ A := by dsimp [A]; positivity
  have hqpos : 0 ≤ q := by dsimp [q]; positivity
  have hcpos : 0 ≤ c := by dsimp [c]; positivity
  have hactivity' (D : Finset (TransverseQuotientSites Q)) :
      quotientDefectActivity t Q h (D : Set (TransverseQuotientSites Q)) ≤
        ENNReal.ofReal (2 * Real.exp (c * A - t * (D.card : ℝ))) := by
    have hbase := hactivity t Q h D hta
    have hgrad : 2 * Real.exp (-t / 64) *
        (quotientReferenceArrowCount Q h D : ℝ) ≤ c * A := by
      dsimp [c, A]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast quotientReferenceArrowCount_le_innerArea Q h D)
        (by positivity)
    have hexp : Real.exp (2 * Real.exp (-t / 64) *
        (quotientReferenceArrowCount Q h D : ℝ) - t * (D.card : ℝ)) ≤
        Real.exp (c * A - t * (D.card : ℝ)) :=
      Real.exp_le_exp.mpr (sub_le_sub_right hgrad _)
    exact hbase.trans
      (ENNReal.ofReal_le_ofReal (by
        exact mul_le_mul_of_nonneg_left hexp (by norm_num)))
  let S : Finset (Finset (TransverseQuotientSites Q)) := V.powerset
  have hAll : (Finset.univ : Finset (Finset (TransverseQuotientSites Q))) = S := by
    ext D
    simp [S, V]
  have hempty : (∅ : Finset (TransverseQuotientSites Q)) ∈ S := by simp [S]
  have hpow :
      (∑ D ∈ S, q ^ D.card) = (1 + q) ^ N := by
    have hbin := Finset.sum_pow_mul_eq_add_pow q 1 V
    simpa [S, N, one_pow, add_comm] using hbin
  have hpowErase :
      (∑ D ∈ S.erase ∅, q ^ D.card) + 1 = (1 + q) ^ N := by
    have hsplit := Finset.sum_erase_add S (fun D => q ^ D.card) hempty
    simpa [hpow] using hsplit
  have hpowExp : (1 + q) ^ N ≤ Real.exp (q * A) := by
    have hpowN : ∀ m : ℕ, (1 + q) ^ m ≤ Real.exp (q * (m : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have hsum : 1 + q ≤ Real.exp q := by
            simpa [add_comm] using Real.add_one_le_exp q
          rw [pow_succ]
          calc
            (1 + q) ^ m * (1 + q) ≤ Real.exp (q * (m : ℝ)) * Real.exp q :=
              mul_le_mul ih hsum (by positivity) (by positivity)
            _ = Real.exp (q * (m : ℝ) + q) := (Real.exp_add _ _).symm
            _ = Real.exp (q * ((m + 1 : ℕ) : ℝ)) := by congr 1 <;> push_cast <;> ring
    exact (hpowN N).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hNle hqpos))
  have hnonemptySum_nonneg : 0 ≤ ∑ D ∈ S.erase ∅, q ^ D.card :=
    Finset.sum_nonneg (fun D _ => by positivity)
  have hnonemptySum :
      (∑ D ∈ S.erase ∅, q ^ D.card) ≤ Real.exp (q * A) - 1 := by
    have hpowErase' := hpowErase
    linarith
  have hsumExp :
      (∑ D ∈ S.erase ∅, 2 * Real.exp (c * A - t * (D.card : ℝ))) ≤
        2 * (Real.exp ((c + q) * A) - 1) := by
    have hfactor :
        (∑ D ∈ S.erase ∅, 2 * Real.exp (c * A - t * (D.card : ℝ))) =
          2 * Real.exp (c * A) * (∑ D ∈ S.erase ∅, q ^ D.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      have he : Real.exp (c * A - t * (D.card : ℝ)) =
          Real.exp (c * A) * q ^ D.card := by
        rw [Real.exp_sub]
        have hq : 1 / Real.exp (t * (D.card : ℝ)) = q ^ D.card := by
          rw [show t * (D.card : ℝ) = (D.card : ℝ) * t by ring,
            Real.exp_nat_mul]
          simp [q, Real.exp_neg]
        calc
          Real.exp (c * A) / Real.exp (t * (D.card : ℝ)) =
              Real.exp (c * A) * (1 / Real.exp (t * (D.card : ℝ))) := by ring
          _ = Real.exp (c * A) * q ^ D.card := by rw [hq]
      rw [he]
      ring
    rw [hfactor]
    have hcA : 0 ≤ c * A := mul_nonneg hcpos hApos
    have hmul := mul_le_mul_of_nonneg_left hnonemptySum (Real.exp_nonneg (c * A))
    calc
      2 * Real.exp (c * A) * (∑ D ∈ S.erase ∅, q ^ D.card) ≤
          2 * Real.exp (c * A) * (Real.exp (q * A) - 1) := by nlinarith
      _ = 2 * (Real.exp ((c + q) * A) - Real.exp (c * A)) := by
          calc
            _ = 2 * (Real.exp (c * A) * Real.exp (q * A) - Real.exp (c * A)) := by ring
            _ = 2 * (Real.exp ((c + q) * A) - Real.exp (c * A)) := by
              congr 1
              rw [← Real.exp_add]
              congr 1
              ring_nf
      _ ≤ 2 * (Real.exp ((c + q) * A) - 1) := by
          have hle : 1 ≤ Real.exp (c * A) := Real.one_le_exp hcA
          nlinarith
  have hsumActivity :
      (∑ D ∈ S.erase ∅,
        quotientDefectActivity t Q h (D : Set (TransverseQuotientSites Q))) ≤
        ENNReal.ofReal (2 * (Real.exp ((c + q) * A) - 1)) := by
    calc
      _ ≤ ENNReal.ofReal
          (∑ D ∈ S.erase ∅, 2 * Real.exp (c * A - t * (D.card : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun D _ => by positivity)]
            apply Finset.sum_le_sum
            intro D hD
            exact hactivity' D
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsumExp
  let x : ℝ := (c + q) * A
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hargNonneg : 0 ≤ 2 * (Real.exp x - 1) := by
    have he : 1 ≤ Real.exp x := Real.one_le_exp hx
    positivity
  have htotal :
      (∑' q : QuotientOneStepFiber Q h,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q)) ≤
        ENNReal.ofReal (1 + 2 * (Real.exp ((c + q) * A) - 1)) := by
    rw [quotientFiberBoltzmannENNReal_eq_support_sum]
    rw [tsum_fintype]
    rw [hAll]
    rw [← Finset.sum_erase_add S
      (fun D => quotientDefectActivity t Q h (D : Set (TransverseQuotientSites Q))) hempty]
    have hActivityEmpty : quotientDefectActivity t Q h
        ((∅ : Finset (TransverseQuotientSites Q)) : Set _) = 1 := by
      simpa using quotientDefectActivity_empty_eq_one t Q h
    rw [hActivityEmpty]
    calc
      (∑ D ∈ S.erase ∅,
        quotientDefectActivity t Q h (D : Set (TransverseQuotientSites Q))) + 1 ≤
          ENNReal.ofReal (2 * (Real.exp ((c + q) * A) - 1)) + 1 :=
            by simpa [add_comm] using add_le_add_left hsumActivity (1 : ENNReal)
      _ = ENNReal.ofReal (1 + 2 * (Real.exp ((c + q) * A) - 1)) := by
            rw [ENNReal.ofReal_add (by norm_num) (by simpa [x] using hargNonneg)]
            simp [add_comm]
  have hdouble : 1 + 2 * (Real.exp ((c + q) * A) - 1) ≤
      Real.exp (2 * (c + q) * A) := by
    have he : 1 ≤ Real.exp x := Real.one_le_exp hx
    have he2 : Real.exp (2 * (c + q) * A) = Real.exp x * Real.exp x := by
      calc
        Real.exp (2 * (c + q) * A) = Real.exp (x + x) := by
          congr 1
          dsimp [x]
          ring
        _ = Real.exp x * Real.exp x := by rw [Real.exp_add]
    dsimp [x] at he he2 ⊢
    nlinarith [sq_nonneg (Real.exp ((c + q) * A) - 1), he2]
  have hrate : 2 * (c + q) ≤ 6 * Real.exp (-t / 64) := by
    dsimp [c, q]
    have htpos : 0 ≤ t := by linarith
    have hexp : Real.exp (-t) ≤ Real.exp (-t / 64) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hfinal : Real.exp (2 * (c + q) * A) ≤
      Real.exp (6 * Real.exp (-t / 64) * A) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hrate hApos
  exact htotal.trans (ENNReal.ofReal_le_ofReal (hdouble.trans hfinal))

/-- The finite-volume inner SOS fiber partition with its source `E₂` Boltzmann weights. The
finite torus carrier is retained in the summation type (§3.2.2 [`sec:sos-exact-fiber`]). -/
noncomputable def sosInnerFiberBoltzmannENN (t : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) : ENNReal :=
  ENNReal.ofReal (Real.exp (-t *
    ((stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 : ℝ)))

/-- The physical finite-volume inner SOS fiber injects into the unrestricted quotient fiber with
exactly the source `E₂` weight (Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem sosInnerFiber_partition_le_quotient (t : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (φ : Cube → Bool) (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (hH : tetris 0 H.1 = φ) :
    (∑' S : SosInnerFiber n Θ₁ Θ₂ M H,
      sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S) ≤
    ∑' q : QuotientOneStepFiber (innerQuotientCarrier n Θ₁ Θ₂)
        (innerReferenceHeight n Θ₁ Θ₂ M H),
      ENNReal.ofReal (quotientFiberBoltzmannWeight t
        (innerQuotientCarrier n Θ₁ Θ₂) (innerReferenceHeight n Θ₁ Θ₂ M H) q) := by
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let h := innerReferenceHeight n Θ₁ Θ₂ M H
  let f := innerGasCoordinateSwap_embedding n Θ₁ Θ₂ M φ H hH
  let g : SosInnerFiber n Θ₁ Θ₂ M H → QuotientOneStepFiber Q h := fun S => (f S).1
  have hinj : Function.Injective g := by
    intro S T hST
    apply f.injective
    exact Subtype.ext hST
  have hweight (S : SosInnerFiber n Θ₁ Θ₂ M H) :
      sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S =
        ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h (g S)) := by
    have henergy : quotientFiberExcess Q h (g S) =
        (stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 := by
      change quotientPreimageExcessOn Q (innerGasCoordinateSwap S.1.1)
          (quotientFiberDefectSupport Q h
            (innerGasCoordinateSwap_toQuotientOneStepFiber n Θ₁ Θ₂ M φ H hH S)) = _
      exact (innerGas_stepExcess_eq_quotientPreimageExcessOn
        n Θ₁ Θ₂ M φ H hH S).symm
    have hcast : (quotientFiberExcess Q h (g S) : ℝ) =
        ((stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 : ℝ) := by
      exact_mod_cast henergy
    change ENNReal.ofReal (Real.exp (-t *
        ((stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 : ℝ))) =
      ENNReal.ofReal (Real.exp (-t * ((quotientFiberExcess Q h (g S) : ℕ) : ℝ)))
    rw [hcast]
  calc
    _ = ∑' S : SosInnerFiber n Θ₁ Θ₂ M H,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h (g S)) :=
          tsum_congr hweight
    _ ≤ ∑' q : QuotientOneStepFiber Q h,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q))

/-- The actual SOS-to-HMSOS partition over the untruncated finite torus fiber obeys the pressure
bound from the full quotient fiber; the reference area is counted before diagonal projection. -/
theorem sosInnerFiber_partition_upper :
    ∃ t₀ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (φ : Cube → Bool) (H : HmsosTorusSurface n Θ₁ Θ₂ M)
      (hH : tetris 0 H.1 = φ), t₀ ≤ t →
      (∑' S : SosInnerFiber n Θ₁ Θ₂ M H,
        sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
          (sosInnerReferenceArea (innerQuotientCarrier n Θ₁ Θ₂)
            (innerReferenceHeight n Θ₁ Θ₂ M H) : ℝ))) := by
  obtain ⟨t₀, C, hC, hbound⟩ := quotientFiberBoltzmannENNReal_le_exp_innerArea
  refine ⟨t₀, C, hC, ?_⟩
  intro t n Θ₁ Θ₂ M φ H hH ht
  exact (sosInnerFiber_partition_le_quotient t n Θ₁ Θ₂ M φ H hH).trans
    (hbound t (innerQuotientCarrier n Θ₁ Θ₂)
      (innerReferenceHeight n Θ₁ Θ₂ M H) ht)

/-- HMSOS column heights make the reference surface antitone in its second coordinate. -/
theorem sosInnerHmsos_antitone_one (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    AntitoneIn 1 H.1 := by
  intro c
  rcases c with ⟨x, y, z⟩
  change H.1 (x, y + 1, z) ≤ H.1 (x, y, z)
  rw [H.2.2.1 (x, y + 1) z, H.2.2.1 (x, y) z]
  by_cases hz : z < TiltedIsing.columnHeight H.1 (x, y + 1)
  · have hz' : z < TiltedIsing.columnHeight H.1 (x, y) :=
      lt_of_lt_of_le hz (H.2.2.2 x y)
    simp [hz, hz']
  · simp [hz]

/-- A graph configuration is antitone in the vertical coordinate. -/
theorem sosInnerHmsos_antitone_two (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    AntitoneIn 2 H.1 := by
  intro c
  rcases c with ⟨x, y, z⟩
  change H.1 (x, y, z + 1) ≤ H.1 (x, y, z)
  rw [H.2.2.1 (x, y) (z + 1), H.2.2.1 (x, y) z]
  by_cases hz : z + 1 < TiltedIsing.columnHeight H.1 (x, y)
  · have hz' : z < TiltedIsing.columnHeight H.1 (x, y) := by omega
    simp [hz, hz']
  · by_cases hz' : z < TiltedIsing.columnHeight H.1 (x, y) <;> simp [hz, hz']

/-- The reference HMSOS surface is the zero-excess element of its own second-step SOS fiber. -/
noncomputable def sosInnerReferenceFiberState (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) : SosInnerFiber n Θ₁ Θ₂ M H := by
  let hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M H.1 H.2.1
  have hfix : tetris 1 H.1 = H.1 :=
    tetris_eq_self_of_antitone 1 H.1 (hends 1) (sosInnerHmsos_antitone_one n Θ₁ Θ₂ M H)
  exact ⟨⟨H.1, ⟨H.2.1, sosInnerHmsos_antitone_two n Θ₁ Θ₂ M H⟩⟩, hfix⟩

/-- The finite-volume SOS-to-HMSOS fiber partition has at least its unit-weight reference state.
-/
theorem sosInnerFiber_partition_lower (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    1 ≤ ∑' S : SosInnerFiber n Θ₁ Θ₂ M H,
      sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S := by
  let S₀ := sosInnerReferenceFiberState n Θ₁ Θ₂ M H
  have hzero : (stepExcess n Θ₁ Θ₂ M S₀.1.1 S₀.1.2.1 1).1 = 0 := by
    change TiltedIsing.isingEnergy n H.1 -
      TiltedIsing.isingEnergy n (tetris 1 H.1) = 0
    have hfix : tetris 1 H.1 = H.1 :=
      (sosInnerReferenceFiberState n Θ₁ Θ₂ M H).2
    rw [hfix]
    simp
  have hweight : sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S₀ = 1 := by
    simp [sosInnerFiberBoltzmannENN, hzero]
  calc
    1 = sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S₀ := hweight.symm
    _ ≤ ∑' S : SosInnerFiber n Θ₁ Θ₂ M H,
        sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S := ENNReal.le_tsum S₀

/-- The actual finite-volume first-fiber partition obeys the source pressure bound, with its
area identified with the frozen Ising energy. -/
theorem sosInnerFiber_pressure_node :
    ∃ t₀ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (φ : Cube → Bool) (H : HmsosTorusSurface n Θ₁ Θ₂ M)
      (hH : tetris 0 H.1 = φ), t₀ ≤ t →
      1 ≤ (∑' S : SosInnerFiber n Θ₁ Θ₂ M H,
        sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S) ∧
      (∑' S : SosInnerFiber n Θ₁ Θ₂ M H,
        sosInnerFiberBoltzmannENN t n Θ₁ Θ₂ M H S) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
          (TiltedIsing.isingEnergy n H.1 : ℝ))) := by
  obtain ⟨t₀, C, hC, hupper⟩ := sosInnerFiber_partition_upper
  refine ⟨t₀, C, hC, ?_⟩
  intro t n Θ₁ Θ₂ M φ H hH ht
  have hU := hupper t n Θ₁ Θ₂ M φ H hH ht
  rw [sosInnerReferenceArea_eq_isingEnergy n Θ₁ Θ₂ M H] at hU
  exact ⟨sosInnerFiber_partition_lower t n Θ₁ Θ₂ M H, hU⟩

end TiltedIsing.Impl.Sos

end
