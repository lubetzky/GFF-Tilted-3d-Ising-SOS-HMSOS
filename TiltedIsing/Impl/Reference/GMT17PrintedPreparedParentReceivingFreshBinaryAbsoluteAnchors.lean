-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryPrintedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryMatching
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledRetained
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopFastColors
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import Mathlib.Tactic

/-! # Translate the two printed vertices to their absolute physical starts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem freshBinary_covariance_translate (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (t : Position) (F G : PlaneField) :
    planeFieldCovariance (chartNativeFourierLine j z)
        (printedFieldTranslate t F) (printedFieldTranslate t G) =
      planeFieldCovariance (chartNativeFourierLine j z) F G := by
  let C := planeFieldCovariance (chartNativeFourierLine j z)
  let T := printedFieldTranslate t
  have he : C.compl₁₂ T T = C := by
    apply Finsupp.basisSingleOne.ext
    intro a
    apply Finsupp.basisSingleOne.ext
    intro b
    change C (T (planeFieldAt a)) (T (planeFieldAt b)) = C (planeFieldAt a) (planeFieldAt b)
    rw [show T (planeFieldAt a) = _ from printedFieldTranslate_at t a,
      show T (planeFieldAt b) = _ from printedFieldTranslate_at t b]
    simp only [C, map_smul, LinearMap.smul_apply, smul_eq_mul, planeFieldCovariance_at,
      chartNativeFourierLine_eq_of_norm_lt_one j hz]
    rcases a with ⟨a, α⟩
    rcases b with ⟨b, β⟩
    by_cases h : α = β
    · subst β
      simp only [planeCovariance, add_sub_add_right_eq_sub, ite_true]
      rw [← mul_assoc, ← pow_two, fermiPhase_sq, one_mul]
    · simp [planeCovariance, h]
  exact LinearMap.congr_fun (LinearMap.congr_fun he F) G

private theorem freshBinary_grouped_translate (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (fast : List PrintedFreshBinarySlot) (t : Position) (F : PrintedFreshBinarySlot → PlaneField) :
    planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst fast
        (fun v => printedFieldTranslate t (F v)) =
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst fast F := by
  simp only [planeGroupedConnectedPfaffian, freshBinary_covariance_translate j z hz t]

private theorem freshBinary_phases_product {d : ℕ}
    (r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot) (t : Position) :
    let P : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
    let a (v : PrintedFreshBinarySlot) :=
      fermiPhase (chartFirstMajorana (infraredLabelFlavor v.2)) t
    ((planeInternalSlots P).map a).prod * (∏ i, a (r i)) = 1 := by
  intro P a
  let fast := planeInternalSlots P
  have hf : fast.Nodup := planeInternalSlots_nodup P
  have hr : (List.ofFn r).Nodup := List.nodup_ofFn.mpr r.injective
  have hp : (fast ++ List.ofFn r).Perm (planeSlots P.degree) := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append'.mpr ⟨hf, hr, by
        intro v hv hc
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
        exact (planeInternalSlots_mem P v).mp hv ⟨i, hi⟩⟩)
      (planeSlots_nodup P.degree)).mpr
    intro v
    rw [iff_true_intro (planeSlots_mem v), iff_true, List.mem_append, planeInternalSlots_mem]
    by_cases h : v ∈ Set.range r
    · obtain ⟨i, rfl⟩ := h
      exact Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · exact Or.inl h
  have hset : (planeSlots P.degree).toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, planeSlots_mem, Finset.mem_univ]
  have he := (hp.map a).prod_eq
  simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn] at he
  change (fast.map a).prod * (∏ i, a (r i)) = 1
  change (fast.map a).prod * (∏ i, a (r i)) = ((planeSlots P.degree).map a).prod at he
  rw [he, ← List.prod_toFinset a (planeSlots_nodup P.degree), hset]
  change (∏ v : PrintedFreshBinarySlot, a v) = 1
  rw [Fintype.prod_sigma]
  have ha (i : Fin 2) : (∏ k : Fin 4, a ⟨i, k⟩) = 1 := by
    simp only [Fin.prod_univ_four, a]
    change fermiPhase 0 t * fermiPhase 0 t * fermiPhase 1 t * fermiPhase 1 t = 1
    calc
      _ = fermiPhase 0 t ^ 2 * fermiPhase 1 t ^ 2 := by ring
      _ = 1 := by rw [fermiPhase_sq, fermiPhase_sq, one_mul]
  exact (Finset.prod_congr rfl fun i _ => ha i).trans Finset.prod_const_one

private theorem freshBinary_anchorCharge_sign (s : Fin 2) :
    Equiv.Perm.sign (preparedParentAnchorCharge s) = 1 := by
  by_cases h : s = 0
  · simp [preparedParentAnchorCharge, h]
  · simp [preparedParentAnchorCharge, h, Equiv.Perm.sign_trans]

/-- Moving the common physical anchor into each original vertex
restores its phases and changes the charge order at an odd start.
After the complete even permutations of the two words, the total
row uses the two absolute physical positions with the same test. -/
theorem printedPreparedFreshBinaryCellAnchor_eq_absolute
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (w : Fin 2 → ℝ) (x : Fin 2 → Position) {l d : ℕ}
    (q : Probe l (2 * (d + 1))) (t : Position) :
    printedPreparedFreshBinaryCellAnchor D j z w x q t =
      printedPreparedFreshBinaryCellAnchor D j z w (fun i => x i + t) q 0 := by
  let s := (preparedParentCellAnchorEquiv.symm t).1
  let u := (preparedParentCellAnchorEquiv.symm t).2
  have ht : preparedParentCellAnchorEquiv (s, u) = t := Equiv.apply_symm_apply _ _
  let I := Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot
  let T : Equiv.Perm PrintedFreshBinarySlot :=
    Equiv.sigmaCongrRight (fun _ : Fin 2 => preparedParentAnchorCharge s)
  let L (i : Fin (2 * (d + 1))) := preparedParentRestoredCellFieldTest D q 0 i
  let F (a : PrintedFreshBinarySlot) := preparedParentPhysicalCharge a.2 (x a.1)
  let G (a : PrintedFreshBinarySlot) := preparedParentPhysicalCharge a.2 (x a.1 + t)
  let H (a : PrintedFreshBinarySlot) := G (T a)
  let v (a : PrintedFreshBinarySlot) := (x a.1 + t, a.2)
  let phase (a : PrintedFreshBinarySlot) := fermiPhase (chartFirstMajorana (infraredLabelFlavor a.2)) t
  let C := chartNativeFourierLine j (z : ℂ)
  let K (p q : Leg) := chartChargeFourierLine j z p.2 q.2 p.1 q.1
  have hK (p q : Leg) : K p q = -K q p :=
    freshBinary_pairing_skew j z _ _ _ _
  have hF (a : PrintedFreshBinarySlot) : printedFieldTranslate t (F a) = phase a • H a := by
    have he := preparedParentPhysicalCharge_translate a.2 (x a.1) s u
    dsimp only at he
    rw [ht] at he
    exact he
  let shifted (r : I) := r.trans T.toEmbedding
  let e : I ≃ I :=
    ⟨shifted, fun r => r.trans T.symm.toEmbedding,
      fun r => Function.Embedding.ext fun i => T.symm_apply_apply (r i),
      fun r => Function.Embedding.ext fun i => T.apply_symm_apply (r i)⟩
  let row (G : PrintedFreshBinarySlot → PlaneField)
      (L : Fin (2 * (d + 1)) → PlaneField →ₗ[ℂ] ℂ) (r : I) :=
    let P : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
    let fast := planeInternalSlots P
    if fast.isEmpty then 0 else
      planeExternalSign P * planeGroupedConnectedPfaffian C Sigma.fst fast G *
        ∏ i, L i (G (r i))
  have hrow (r : I) : row F (preparedParentRestoredCellFieldTest D q t) r =
      row G L (shifted r) := by
    let P : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
    let P' : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, shifted r, fun _ => 0⟩
    let fast := planeInternalSlots P
    let fast' := planeInternalSlots P'
    have hperm := printedPreparedBareBranch_complement_perm
      (children := fun _ : Fin 2 => BareEndpoint.plaquette) r T
    have hlen : fast.length = fast'.length :=
      (List.length_map _).symm.trans hperm.length_eq
    have he : fast.isEmpty = fast'.isEmpty := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hlen]
    change (if fast.isEmpty then 0 else _) = (if fast'.isEmpty then 0 else _)
    rw [← he]
    split_ifs with hempty
    · rfl
    · have hL (i) : preparedParentRestoredCellFieldTest D q t i (F (r i)) =
          phase (r i) * L i (H (r i)) := by
        rw [restoredCellFieldTest_translate, hF, map_smul, smul_eq_mul]
      have hPf := freshBinary_grouped_translate j z hz fast t F
      simp only [hF] at hPf
      rw [groupedPfaffian_smul_slots] at hPf
      change (fast.map phase).prod * planeGroupedConnectedPfaffian C Sigma.fst fast H =
        planeGroupedConnectedPfaffian C Sigma.fst fast F at hPf
      change planeExternalSign P * planeGroupedConnectedPfaffian C Sigma.fst fast F *
        (∏ i, preparedParentRestoredCellFieldTest D q t i (F (r i))) =
        planeExternalSign P' * planeGroupedConnectedPfaffian C Sigma.fst fast' G *
          (∏ i, L i (G (shifted r i)))
      simp only [hL, Finset.prod_mul_distrib]
      rw [← hPf]
      have hp := freshBinary_phases_product r t
      change (fast.map phase).prod * (∏ i, phase (r i)) = 1 at hp
      have hControl :
          planeExternalSign P * planeGroupedConnectedPfaffian C Sigma.fst fast H =
            planeExternalSign P' * planeGroupedConnectedPfaffian C Sigma.fst fast' G := by
        let color (i : Fin (2 * (d + 1))) : Fin 4 := (v (T (r i))).2
        let σ : Fin 2 → Equiv.Perm (Fin 4) := fun _ => preparedParentAnchorCharge s
        have hsign : (∏ i : Fin 2, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) = 1 := by
          simp [σ, freshBinary_anchorCharge_sign]
        have hp := parentOrderedSymbol_permute_inputs K hK v σ r color (fun _ => 0)
        have hp' : parentOrderedSymbol K (fun a => planeFieldAt (v (T a))) r color (fun _ => 0) =
            (∏ i : Fin 2, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
              parentOrderedSymbol K (fun a => planeFieldAt (v a)) (shifted r) color (fun _ => 0) := hp
        rw [hsign, one_mul] at hp'
        have hEval (r₀ : I) (J : PrintedFreshBinarySlot → PrintedFreshBinarySlot)
            (hc : ∀ i, (v (J (r₀ i))).2 = color i) :
            let U : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r₀, fun _ => 0⟩
            parentOrderedSymbol K (fun a => planeFieldAt (v (J a))) r₀ color (fun _ => 0) =
              if (planeInternalSlots U).isEmpty then 0 else
                planeExternalSign U * planeGroupedConnectedPfaffian C Sigma.fst
                  (planeInternalSlots U) (G ∘ J) := by
          intro U
          have ha (a b : PrintedFreshBinarySlot) :
              planeFieldCovariance K (planeFieldAt (v (J a))) (planeFieldAt (v (J b))) =
                planeFieldCovariance C ((G ∘ J) a) ((G ∘ J) b) :=
            (planeFieldCovariance_at K _ _).trans
              (preparedParentPhysicalCharge_pairing j z hz _ _ _ _).symm
          change (if (planeInternalSlots U).isEmpty then 0 else
            (planeExternalSign U * planeGroupedConnectedPfaffian K Sigma.fst
              (planeInternalSlots U) (fun a => planeFieldAt (v (J a)))) *
                ∏ i, fieldSymbol (color i) 0 (planeFieldAt (v (J (r₀ i))))) = _
          have htest (i : Fin (2 * (d + 1))) :
              fieldSymbol (color i) 0 (planeFieldAt (v (J (r₀ i)))) = 1 := by
            have h := fieldSymbol_at (color i) (0 : Momentum) (v (J (r₀ i))).1 (v (J (r₀ i))).2
            change fieldSymbol (color i) 0 (planeFieldAt (v (J (r₀ i)))) = _ at h
            rw [h, hc]
            exact (ite_eq_left (rfl : color i = color i)).trans (by simp [positionCharacter])
          simp only [htest, Finset.prod_const_one, mul_one, planeGroupedConnectedPfaffian, ha]
        have hLeft := hEval r T (fun _ => rfl)
        have hRight := hEval (shifted r) id (fun _ => rfl)
        dsimp only at hLeft hRight
        change _ = (if fast.isEmpty then 0 else
          planeExternalSign P * planeGroupedConnectedPfaffian C Sigma.fst fast H) at hLeft
        change _ = (if fast'.isEmpty then 0 else
          planeExternalSign P' * planeGroupedConnectedPfaffian C Sigma.fst fast' G) at hRight
        exact (hLeft.trans (ite_eq_right hempty)).symm.trans
          (hp'.trans (hRight.trans (ite_eq_right (fun h => hempty (he.trans h)))))
      calc
        _ = ((fast.map phase).prod * (∏ i, phase (r i))) *
            (planeExternalSign P * planeGroupedConnectedPfaffian C Sigma.fst fast H) *
              (∏ i, L i (H (r i))) := by ring
        _ = _ := by rw [hp, one_mul, hControl]; rfl
  unfold printedPreparedFreshBinaryCellAnchor
  dsimp only
  refine congrArg (fun y : ℂ => (((w 0 : ℂ) / 4 * ((w 1 : ℂ) / 4)) / 2) * y) ?_
  change (∑ r : I, row F (preparedParentRestoredCellFieldTest D q t) r) = ∑ r : I, row G L r
  exact Fintype.sum_equiv e _ _ hrow

end TiltedIsing.Impl.Reference.GMT17Printed
