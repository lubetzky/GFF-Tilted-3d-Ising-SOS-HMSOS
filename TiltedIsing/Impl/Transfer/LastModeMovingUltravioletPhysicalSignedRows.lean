-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarTransport
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarTransport
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import Mathlib.Tactic

/-! # Physical and colour-exchanged ultraviolet site rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

private theorem ultravioletWordLabels_eq_iff {I J : Type*} {k : ℕ}
    (e : Fin k → I) (b : I → Bool) (e' : Fin k → J) (b' : J → Bool)
    (w w' : Fin k → Fin 2) :
    ultravioletWordLabels e b w = ultravioletWordLabels e' b' w' ↔
      b ∘ e = b' ∘ e' ∧ w = w' := by
  let lab : Bool × Fin 2 ≃ Fin 4 :=
    { toFun := fun u => if u.1 then jetBlackLabel u.2 else jetWhiteLabel u.2
      invFun := fun a => (decide (a.val % 2 = 0), infraredLabelFlavor a)
      left_inv := by rintro ⟨b, w⟩; cases b <;> fin_cases w <;> rfl
      right_inv := by intro a; fin_cases a <;> rfl }
  constructor
  · intro h
    have he (i : Fin k) : (b (e i), w i) = (b' (e' i), w' i) :=
      lab.injective (congrArg Prod.fst (congrFun h i))
    exact ⟨funext fun i => congrArg Prod.fst (he i), funext fun i => congrArg Prod.snd (he i)⟩
  · rintro ⟨hb, rfl⟩
    funext i
    exact congrArg (fun x => (lab (x, w i), JetMultiIndex.zero)) (congrFun hb i)

private theorem ultraviolet_physicalSignedWord_weight
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (r : {x : ℝ // 0 < x}) {k : ℕ} (b : Fin k → Bool)
    (hbal : (Finset.univ.filter (fun j => b j = true)).card =
      (Finset.univ.filter (fun j => b j = false)).card) :
    let Γ := torusFirstStepModePeriodLattice T
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (a : Bool) := if a then volume * (f * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let m := (Finset.univ.filter fun j => b j = true).card
    (∏ j, if !b j then (1 : ℂ) else -torusFirstStepModeGauge y) * (r.val : ℂ)⁻¹ ^ k =
      (-1 : ℂ) ^ m * (∏ j, weight (b j)) := by
  intro Γ volume nsite f rB rW weight m
  let G := torusFirstStepModeGauge y
  have hsign : (∏ j, if !b j then (1 : ℂ) else -G) = (-G) ^ m := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => b j = true)]
    have hb : (∏ j ∈ Finset.univ.filter (fun j => b j = true), if !b j then (1 : ℂ) else -G) =
        (-G) ^ m := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; rfl
    have hw : (∏ j ∈ Finset.univ.filter (fun j => ¬ b j = true), if !b j then (1 : ℂ) else -G) =
        1 := by
      apply Finset.prod_eq_one
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      cases he : b i <;> simp_all
    rw [hb, hw, mul_one]
  have hweight := physicalPlanar_weight_phase T y cut r b hbal
  change (∏ j, weight (b j)) * (r.val : ℂ) ^ k = G ^ m at hweight
  have hr : (r.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.property.ne'
  change (∏ j, if !b j then (1 : ℂ) else -G) * (r.val : ℂ)⁻¹ ^ k = _
  rw [hsign, neg_eq_neg_one_mul G, mul_pow, mul_assoc, ← hweight, mul_assoc (∏ j, weight (b j)),
    ← mul_pow, mul_inv_cancel₀ hr, one_pow, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- The balanced site row has the same signed colour exchange as the
planar periodization. The sign is determined by the black degree and
is unchanged under permutation of the slots (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletSameGridMeanRows_eq_physical
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (r : {x : ℝ // 0 < x}) {d : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (actual : Finset (Fin (2 * d)) → ℂ)
    (n : ℕ) (colour : Fin (n + 2) → Bool) (w : Fin (n + 2) → Fin 2)
    (z : Fin (n + 2) → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (hbal : (Finset.univ.filter (fun j => colour j = true)).card =
      (Finset.univ.filter (fun j => colour j = false)).card) :
    let Γ := torusFirstStepModePeriodLattice T
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (a : Bool) := if a then volume * (f * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let physical (U : Finset (Fin (2 * d))) :=
      actual U * ∏ j, weight (b (U.orderEmbOfFin rfl j))
    let reflected (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if !b j then (1 : ℂ) else -torusFirstStepModeGauge y) *
        ((r.val : ℂ)⁻¹ ^ U.card * actual U)
    let α := ultravioletWordLabels id colour w
    let α' := ultravioletWordLabels id (fun j => !colour j) w
    let m := (Finset.univ.filter (fun j => colour j = true)).card
    lastModeUltravioletMeanRows Γ
      (lastMode_ultravioletGroupedSiteRows (fun j => !b j) (fun j => -x j) reflected)
      n α' (fun j => -z j) =
        (-1 : ℂ) ^ m * lastModeUltravioletMeanRows Γ
          (lastMode_ultravioletGroupedSiteRows b x physical) n α z := by
  intro Γ volume nsite f rB rW weight physical reflected α α' m
  have hgroup (z' : Fin (n + 2) → HexCoord ⧸ Γ) :
      lastMode_ultravioletGroupedSiteRows (fun j => !b j) (fun j => -x j) reflected
          n α' (fun j => -z' j) =
        (-1 : ℂ) ^ m * lastMode_ultravioletGroupedSiteRows b x physical n α z' := by
    unfold lastMode_ultravioletGroupedSiteRows
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hU : U.card = n + 2
    swap
    · simp only [dite_eq_right hU, mul_zero]
    simp only [dite_eq_left hU]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w' _
    let e := U.orderEmbOfFin hU
    have hmatch : ultravioletWordLabels e (fun j => !b j) w' = α' ↔
        ultravioletWordLabels e b w' = α := by
      rw [ultravioletWordLabels_eq_iff, ultravioletWordLabels_eq_iff]
      constructor
      · rintro ⟨hb, hw⟩
        refine ⟨funext fun j => ?_, hw⟩
        have hh : (!b (e j)) = (!colour j) := congrFun hb j
        exact Bool.not_injective hh
      · rintro ⟨hb, hw⟩
        exact ⟨funext fun j => congrArg Bool.not (congrFun hb j), hw⟩
    change (if ultravioletWordLabels e (fun j => !b j) w' = α' ∧
        (fun j => -x (e j)) = (fun j => -z' j) then reflected U else 0) =
      (-1 : ℂ) ^ m * (if ultravioletWordLabels e b w' = α ∧ x ∘ e = z' then physical U else 0)
    have hx : ((fun j => -x (e j)) = (fun j => -z' j)) ↔ x ∘ e = z' :=
      ⟨fun h => funext fun j => neg_injective (congrFun h j),
        fun h => funext fun j => congrArg Neg.neg (congrFun h j)⟩
    simp only [hx]
    by_cases he : ultravioletWordLabels e b w' = α ∧ x ∘ e = z'
    swap
    · have he' : ¬ (ultravioletWordLabels e (fun j => !b j) w' = α' ∧ x ∘ e = z') :=
        fun h => he ⟨hmatch.mp h.1, h.2⟩
      rw [ite_eq_right he', ite_eq_right he, mul_zero]
    rw [ite_eq_left (show ultravioletWordLabels e (fun j => !b j) w' = α' ∧ x ∘ e = z'
      from ⟨hmatch.mpr he.1, he.2⟩), ite_eq_left he]
    have hc : b ∘ e = colour := (ultravioletWordLabels_eq_iff _ _ _ _ _ _).mp he.1 |>.1
    have hwords (j : Fin (n + 2)) : b (e j) = colour j := congrFun hc j
    have hphysical : physical U = actual U * ∏ j, weight (colour j) := by
      unfold physical
      congr 1
      calc
        (∏ j : Fin U.card, weight (b (U.orderEmbOfFin rfl j))) =
            ∏ i ∈ U, weight (b i) := by
          calc
            _ = ∏ i ∈ Finset.univ.map (U.orderEmbOfFin rfl).toEmbedding, weight (b i) :=
              (Finset.prod_map _ _ _).symm
            _ = _ := by rw [Finset.map_orderEmbOfFin_univ]
        _ = ∏ j, weight (colour j) := by
          calc
            _ = ∏ j, weight (b (e j)) := by
              change _ = ∏ j, weight (b (U.orderEmbOfFin hU j))
              calc
                _ = ∏ i ∈ Finset.univ.map (U.orderEmbOfFin hU).toEmbedding, weight (b i) := by
                  rw [Finset.map_orderEmbOfFin_univ]
                _ = _ := Finset.prod_map _ _ _
            _ = _ := Finset.prod_congr rfl fun j _ => congrArg weight (hwords j)
    have hreflected : reflected U =
        (∏ j, if !colour j then (1 : ℂ) else -torusFirstStepModeGauge y) *
          ((r.val : ℂ)⁻¹ ^ (n + 2) * actual U) := by
      let sign (v : Bool) := if !v then (1 : ℂ) else -torusFirstStepModeGauge y
      have hprod : (∏ j ∈ U, sign (b j)) = ∏ j, sign (colour j) := by
        calc
          _ = ∏ j, sign (b (e j)) := by
            change _ = ∏ j, sign (b (U.orderEmbOfFin hU j))
            calc
              _ = ∏ i ∈ Finset.univ.map (U.orderEmbOfFin hU).toEmbedding, sign (b i) := by
                rw [Finset.map_orderEmbOfFin_univ]
              _ = _ := Finset.prod_map _ _ _
          _ = _ := Finset.prod_congr rfl fun j _ => congrArg sign (hwords j)
      change (∏ j ∈ U, sign (b j)) * ((r.val : ℂ)⁻¹ ^ U.card * actual U) = _
      rw [hprod, hU]
    rw [hphysical, hreflected, ← mul_assoc]
    have hh := ultraviolet_physicalSignedWord_weight T y cut r colour hbal
    change _ = (-1 : ℂ) ^ m * (∏ j, weight (colour j)) at hh
    rw [hh]
    ring
  unfold lastModeUltravioletMeanRows
  rw [← Equiv.sum_comp (Equiv.neg (HexCoord ⧸ Γ)) (fun t =>
    lastMode_ultravioletGroupedSiteRows (fun j => !b j) (fun j => -x j) reflected
      n α' (fun j => -z j + t))]
  simp_rw [Equiv.neg_apply, ← neg_add, hgroup, ← Finset.mul_sum]
  ring

private theorem ultravioletAlternating_meanRows
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ : Fin 2 → AddChar HexCoord ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (F : LastModeUltravioletSiteRows Γ) (n : ℕ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → HexCoord ⧸ Γ) :
    let G (a : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → HexCoord ⧸ Γ) :=
      ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (z j)
    G α x * finiteVolumeBBFAlternatingRow Γ τ (lastModeUltravioletRelativeRows Γ τ F n) α x =
      ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℂ) *
        F n (α ∘ σ) (Fin.cons 0 (finiteVolumeBBFReanchorPermutation σ x)) := by
  intro G
  have hG (a : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → HexCoord ⧸ Γ) : G a z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp only [G, norm_prod, finiteVolumeBBFLegGauge_norm Γ τ hτ, Finset.prod_const_one]
    exact one_ne_zero
  let f : ℂ := (n + 2).factorial
  have hf : f ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change G α x * (f⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℂ) *
    (G α x)⁻¹ * (G (α ∘ σ) (finiteVolumeBBFReanchorPermutation σ x) *
      (f * F n (α ∘ σ) (Fin.cons 0 (finiteVolumeBBFReanchorPermutation σ x)) /
        G (α ∘ σ) (finiteVolumeBBFReanchorPermutation σ x)))) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  field_simp [hG, hf]

private theorem ultravioletAlternating_meanRows_reflect
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ : Fin 2 → AddChar HexCoord ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (F : LastModeUltravioletSiteRows Γ) (n : ℕ)
    (α : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → HexCoord ⧸ Γ) :
    let x j := -z j
    let G := ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j)
    G * finiteVolumeBBFAlternatingRow Γ τ (lastModeUltravioletRelativeRows Γ τ F n) α x =
      ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℂ) *
        F n (α ∘ σ) (fun j => -(Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0
          (finiteVolumeBBFReanchorPermutation σ z)) j) := by
  have hreanchor (σ : Equiv.Perm (Fin (n + 2))) :
      Fin.cons 0 (finiteVolumeBBFReanchorPermutation σ (fun j => -z j)) =
        fun j => -(Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 (finiteVolumeBBFReanchorPermutation σ z)) j := by
    have hcons : (Fin.cons 0 (fun j => -z j) : Fin (n + 2) → HexCoord ⧸ Γ) =
        fun j => -(Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 z) j := by
      funext j
      refine Fin.cases (by simp) (fun _ => rfl) j
    funext j
    refine Fin.cases (by simp) (fun i => ?_) j
    simp only [Fin.cons_succ, finiteVolumeBBFReanchorPermutation, Equiv.coe_fn_mk, hcons]
    abel
  intro x G
  have h := ultravioletAlternating_meanRows Γ τ hτ F n α x
  dsimp only at h
  simp only [x, hreanchor] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- In the two alternating Fourier charts the same actual ultraviolet
row differs by exactly the sign and the relative gauge ratio of its
balanced planar row. This matches the physical and reflected
normalizations before the affine compensation is added (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletSameGridAlternatingRows_eq_physical
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (r : {x : ℝ // 0 < x}) {d : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (actual : Finset (Fin (2 * d)) → ℂ)
    (τ τ' : Fin 2 → AddChar HexCoord ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (hτ' : ∀ w z, ‖τ' w z‖ = 1)
    (n : ℕ) (colour : Fin (n + 2) → Bool) (w : Fin (n + 2) → Fin 2)
    (z : Fin (n + 1) → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (hbal : (Finset.univ.filter (fun j => colour j = true)).card =
      (Finset.univ.filter (fun j => colour j = false)).card) :
    let Γ := torusFirstStepModePeriodLattice T
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (a : Bool) := if a then volume * (f * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let physical (U : Finset (Fin (2 * d))) :=
      actual U * ∏ j, weight (b (U.orderEmbOfFin rfl j))
    let reflected (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if !b j then (1 : ℂ) else -torusFirstStepModeGauge y) *
        ((r.val : ℂ)⁻¹ ^ U.card * actual U)
    let α := ultravioletWordLabels id colour w
    let α' := ultravioletWordLabels id (fun j => !colour j) w
    let G := ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (z j)
    let G' := ∏ j, finiteVolumeBBFLegGauge Γ τ' (α' j.succ).1 (-z j)
    let sign := (-1 : ℂ) ^ (Finset.univ.filter (fun j => colour j = true)).card
    let M := lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x physical)
    let M' := lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows (fun j => !b j) (fun j => -x j) reflected)
    let R := finiteVolumeBBFAlternatingRow Γ τ (lastModeUltravioletRelativeRows Γ τ M n) α z
    let R' := finiteVolumeBBFAlternatingRow Γ τ' (lastModeUltravioletRelativeRows Γ τ' M' n) α' (fun j => -z j)
    R = sign * (G⁻¹ * G') * R' := by
  intro Γ volume nsite f rB rW weight physical reflected α α' G G' sign M M' R R'
  have hPerm (σ : Equiv.Perm (Fin (n + 2))) (v : Bool) :
      (Finset.univ.filter (fun j => colour (σ j) = v)).card =
        (Finset.univ.filter (fun j => colour j = v)).card := by
    simp only [Finset.card_filter]
    exact Equiv.sum_comp σ (fun j => if colour j = v then (1 : ℕ) else 0)
  have hM (σ : Equiv.Perm (Fin (n + 2))) (x' : Fin (n + 2) → HexCoord ⧸ Γ) :
      M' n (α' ∘ σ) (fun j => -x' j) = sign * M n (α ∘ σ) x' := by
    have h := lastMode_ultravioletSameGridMeanRows_eq_physical T y cut r b x actual
      n (colour ∘ σ) (w ∘ σ) x' (by
        change (Finset.univ.filter (fun j => colour (σ j) = true)).card =
          (Finset.univ.filter (fun j => colour (σ j) = false)).card
        rw [hPerm, hPerm, hbal])
    dsimp only at h
    change M' n (α' ∘ σ) (fun j => -x' j) =
      (-1 : ℂ) ^ (Finset.univ.filter (fun j => colour (σ j) = true)).card * M n (α ∘ σ) x' at h
    rw [hPerm] at h
    exact h
  have hR : G * R = ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℂ) *
      M n (α ∘ σ) (Fin.cons 0 (finiteVolumeBBFReanchorPermutation σ z)) :=
    ultravioletAlternating_meanRows Γ τ hτ M n α z
  have hR' : G' * R' = ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℂ) *
      M' n (α' ∘ σ) (fun j => -(Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 (finiteVolumeBBFReanchorPermutation σ z)) j) :=
    ultravioletAlternating_meanRows_reflect Γ τ' hτ' M' n α' z
  have hg : G ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp only [G, norm_prod, finiteVolumeBBFLegGauge_norm Γ τ hτ, Finset.prod_const_one]
    exact one_ne_zero
  have hs : sign * sign = 1 := by
    dsimp only [sign]
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hsum : G' * R' = sign * (G * R) := by
    rw [hR', hR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [hM, mul_left_comm]
  calc
    _ = (G⁻¹ * G) * R := by rw [inv_mul_cancel₀ hg, one_mul]
    _ = sign * (G⁻¹ * (sign * (G * R))) := by
      rw [show sign * (G⁻¹ * (sign * (G * R))) = (sign * sign) * ((G⁻¹ * G) * R) by ring, hs, one_mul]
    _ = _ := by rw [← hsum]; ring

end TiltedIsing.Impl.Transfer
