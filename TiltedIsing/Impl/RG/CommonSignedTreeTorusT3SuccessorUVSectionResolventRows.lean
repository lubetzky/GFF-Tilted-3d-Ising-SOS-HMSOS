-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetAbsorbedWords
import Mathlib.Tactic

/-! # Row sums of the section resolvent of the native receiving layer

The receiving coefficient `uvFieldNativeSection_receive` is a row of `(1 + C Jᵀ)⁻¹` on the black
slots and of `((1 + Jᵀ C)ᵀ)⁻¹` on the white slots. If the covariance matrix `C` has row and column
sums at most `c` and the onsite compensator `J` has row and column sums at most `b`, with
`c b < 1`, then every row of the receiving coefficient has `ℓ¹` norm at most `(1 - c b)⁻¹`, uniformly
in the volume. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51
open scoped Matrix

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The `ℓ¹` norm of the rows of `(1 + A)⁻¹` for a matrix `A` of row sums at most `q < 1`. The
bound is by `(1 - q)⁻¹`; for a singular `1 + A` the inverse is zero. -/
theorem uvResolvent_rowSum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {q : ℝ}
    (hq : q < 1) (hA : ∀ u, ∑ v, ‖A u v‖ ≤ q) (u : ι) :
    ∑ v, ‖(1 + A)⁻¹ u v‖ ≤ (1 - q)⁻¹ := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  by_cases hdet : IsUnit (1 + A).det
  · have hR : (1 + A)⁻¹ * (1 + A) = 1 := Matrix.nonsing_inv_mul _ hdet
    generalize (1 + A)⁻¹ = R at hR ⊢
    have h1 (v : ι) : R u v = (1 : Matrix ι ι ℂ) u v - (R * A) u v := by
      have h := congrFun (congrFun hR u) v
      rw [mul_add, mul_one, Matrix.add_apply] at h
      linear_combination h
    have hone : ∑ v, ‖(1 : Matrix ι ι ℂ) u v‖ = 1 := by
      simp [Matrix.one_apply, apply_ite]
    have h2 : ∑ v, ‖R u v‖ ≤ 1 + q * ∑ w, ‖R u w‖ := by
      calc ∑ v, ‖R u v‖
          ≤ ∑ v, (‖(1 : Matrix ι ι ℂ) u v‖ + ∑ w, ‖R u w‖ * ‖A w v‖) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h1 v]
            refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
            rw [Matrix.mul_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_mul _ _).le)
        _ = ∑ v, ‖(1 : Matrix ι ι ℂ) u v‖ + ∑ w, ‖R u w‖ * ∑ v, ‖A w v‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            simp_rw [Finset.mul_sum]
        _ ≤ 1 + q * ∑ w, ‖R u w‖ := by
            rw [hone]
            refine add_le_add le_rfl ?_
            calc ∑ w, ‖R u w‖ * ∑ v, ‖A w v‖ ≤ ∑ w, ‖R u w‖ * q :=
                  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hA w) (norm_nonneg _)
              _ = q * ∑ w, ‖R u w‖ := by rw [← Finset.sum_mul, mul_comm]
    have h3 : (∑ v, ‖R u v‖) * (1 - q) ≤ 1 := by nlinarith [h2]
    rw [inv_eq_one_div, le_div_iff₀ hq']
    exact h3
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]
    simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
    exact inv_nonneg.mpr hq'.le

/-- The row sums of a product are at most the row sums of the left factor times the row-sum bound
of the right factor. -/
theorem uvMatrix_mul_rowSum_le {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) {a b : ℝ}
    (hb : 0 ≤ b) (hM : ∀ u, ∑ w, ‖M u w‖ ≤ a) (hN : ∀ w, ∑ v, ‖N w v‖ ≤ b) (u : ι) :
    ∑ v, ‖(M * N) u v‖ ≤ a * b := by
  calc ∑ v, ‖(M * N) u v‖ ≤ ∑ v, ∑ w, ‖M u w‖ * ‖N w v‖ := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_mul _ _).le)
    _ = ∑ w, ‖M u w‖ * ∑ v, ‖N w v‖ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ w, ‖M u w‖ * b :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hN w) (norm_nonneg _)
    _ = (∑ w, ‖M u w‖) * b := by rw [Finset.sum_mul]
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hM u) hb

/-- Every row of the receiving coefficient of the native section has `ℓ¹` norm at most
`(1 - c b)⁻¹`, when the covariance has row and column sums at most `c` and the compensator has row
and column sums at most `b`, with `c b < 1`. -/
theorem uvFieldNativeSection_receive_rowSum_le
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    {c b : ℝ} (hb : 0 ≤ b)
    (hCr : ∀ u, ∑ v, ‖C u v‖ ≤ c) (hCc : ∀ v, ∑ u, ‖C u v‖ ≤ c)
    (hJr : ∀ u, ∑ v, ‖J u v‖ ≤ b) (hJc : ∀ v, ∑ u, ‖J u v‖ ≤ b)
    (hcb : c * b < 1) (u : JetLeg × Q[T]) :
    ∑ l, ‖uvFieldNativeSection_receive ix C J u l‖ ≤ (1 - c * b)⁻¹ := by
  rw [← ix.sum_comp]
  by_cases hu : u.1.1.val % 2 = 0
  · simp only [uvFieldNativeSection_receive, hu, ite_true, Equiv.symm_apply_apply]
    exact uvResolvent_rowSum_le (C * J.transpose) hcb
      (fun a => uvMatrix_mul_rowSum_le C J.transpose hb hCr (fun w => by
        simpa only [Matrix.transpose_apply] using hJc w) a) _
  · simp only [uvFieldNativeSection_receive, hu, ite_false, Equiv.symm_apply_apply]
    have hT : (1 + J.transpose * C).transpose = 1 + C.transpose * J := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [hT]
    exact uvResolvent_rowSum_le (C.transpose * J) hcb
      (fun a => uvMatrix_mul_rowSum_le C.transpose J hb (fun a' => by
        simpa only [Matrix.transpose_apply] using hCc a') hJr a) _

/-- Row and column sums of a finite sum of matrix units. -/
theorem uvSingleSum_sums_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (r c : κ → ι) (k : κ → ℂ) :
    (∀ u, ∑ v, ‖(∑ t, Matrix.single (r t) (c t) (k t)) u v‖ ≤
      ∑ t, if r t = u then ‖k t‖ else 0) ∧
    (∀ v, ∑ u, ‖(∑ t, Matrix.single (r t) (c t) (k t)) u v‖ ≤
      ∑ t, if c t = v then ‖k t‖ else 0) := by
  constructor
  · intro u
    calc ∑ v, ‖(∑ t, Matrix.single (r t) (c t) (k t)) u v‖
        ≤ ∑ v, ∑ t, ‖Matrix.single (r t) (c t) (k t) u v‖ := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Matrix.sum_apply]
          exact norm_sum_le _ _
      _ = ∑ t, ∑ v, ‖Matrix.single (r t) (c t) (k t) u v‖ := Finset.sum_comm
      _ = ∑ t, if r t = u then ‖k t‖ else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hn (x : ι) : ‖(if c t = x then k t else 0)‖ = if c t = x then ‖k t‖ else 0 := by
            split_ifs <;> simp
          by_cases h : r t = u
          · simp [Matrix.single_apply, h, hn]
          · simp [Matrix.single_apply, h]
  · intro v
    calc ∑ u, ‖(∑ t, Matrix.single (r t) (c t) (k t)) u v‖
        ≤ ∑ u, ∑ t, ‖Matrix.single (r t) (c t) (k t) u v‖ := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Matrix.sum_apply]
          exact norm_sum_le _ _
      _ = ∑ t, ∑ u, ‖Matrix.single (r t) (c t) (k t) u v‖ := Finset.sum_comm
      _ = ∑ t, if c t = v then ‖k t‖ else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hn (x : ι) : ‖(if r t = x then k t else 0)‖ = if r t = x then ‖k t‖ else 0 := by
            split_ifs <;> simp
          by_cases h : c t = v
          · simp [Matrix.single_apply, h, hn]
          · simp [Matrix.single_apply, h]

theorem uvSum_ite_inj_le_one {κ ι : Type*} [Fintype κ] [DecidableEq ι] (f : κ → ι)
    (hf : Function.Injective f) (u : ι) : ∑ t, (if f t = u then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun t => f t = u)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hf (ha.trans hb.symm)
  exact_mod_cast this

private theorem uvJetUnit_ne_zero (a : Fin 2) : JetMultiIndex.unit a ≠ JetMultiIndex.zero := by
  intro h
  have := congrArg (fun m : JetMultiIndex => m.val a) h
  simp [JetMultiIndex.unit, JetMultiIndex.zero] at this

private theorem uvJetUnit_injective : Function.Injective JetMultiIndex.unit := by
  intro a a' h
  by_contra hne
  have := congrArg (fun m : JetMultiIndex => m.val a) h
  simp [JetMultiIndex.unit, hne] at this

private theorem uvJetWhiteLabel_injective : Function.Injective jetWhiteLabel := by
  intro w w' h
  have := congrArg Fin.val h
  simp only [jetWhiteLabel] at this
  exact Fin.ext (by omega)

private theorem uvJetBlackLabel_injective : Function.Injective jetBlackLabel := by
  intro w w' h
  have := congrArg Fin.val h
  simp only [jetBlackLabel] at this
  exact Fin.ext (by omega)

/-- Row and column sums of the onsite compensator on the quotient section: each row and each
column carries at most the three coefficients of one flavour. -/
theorem uvFieldNativeSectionCompensator_sums_le {T : RGTorusShape} {m : ℕ}
    (P : PhysicalDispersionSetup) (ix : Fin m ≃ JetLeg × Q[T]) {b : ℝ}
    (hk : ∀ w : Fin 2, ∑ a : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w a‖ ≤ b) :
    (∀ u, ∑ v, ‖uvFieldNativeSectionCompensator P ix u v‖ ≤ b) ∧
    (∀ v, ∑ u, ‖uvFieldNativeSectionCompensator P ix u v‖ ≤ b) := by
  classical
  let r (t : Fin 2 × Option (Fin 2) × Q[T]) : Fin m :=
    ix.symm ((jetBlackLabel t.1, JetMultiIndex.zero), t.2.2)
  let c (t : Fin 2 × Option (Fin 2) × Q[T]) : Fin m :=
    ix.symm ((jetWhiteLabel t.1, t.2.1.elim JetMultiIndex.zero JetMultiIndex.unit), t.2.2)
  let k (t : Fin 2 × Option (Fin 2) × Q[T]) : ℂ := lastMode_compensatingJetCoefficient P t.1 t.2.1
  have hJ : uvFieldNativeSectionCompensator P ix = ∑ t, Matrix.single (r t) (c t) (k t) := by
    simp only [uvFieldNativeSectionCompensator, Fintype.sum_prod_type, r, c, k]
  have hb : 0 ≤ b := by
    have := hk 0
    exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans this
  obtain ⟨hrow, hcol⟩ := uvSingleSum_sums_le r c k
  rw [hJ]
  constructor
  · intro u
    refine (hrow u).trans ?_
    rw [Fintype.sum_prod_type]
    calc ∑ w, ∑ ax : Option (Fin 2) × Q[T], (if r (w, ax) = u then ‖k (w, ax)‖ else 0)
        = ∑ w, ∑ x : Q[T], ∑ a : Option (Fin 2), (if r (w, a, x) = u then ‖k (w, a, x)‖ else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ ≤ ∑ w, ∑ x : Q[T], (if r (w, none, x) = u then b else 0) := by
          refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x _ => ?_
          by_cases h : r (w, none, x) = u
          · simp only [r] at h
            simpa [r, k, h] using hk w
          · simp [r, h]
      _ ≤ b := by
          have h1 := uvSum_ite_inj_le_one (fun t : Fin 2 × Q[T] => ix.symm
            ((jetBlackLabel t.1, JetMultiIndex.zero), t.2)) (by
              intro t t' h
              have h' := ix.symm.injective h
              simp only [Prod.mk.injEq] at h'
              exact Prod.ext (uvJetBlackLabel_injective h'.1.1) h'.2) u
          rw [Fintype.sum_prod_type] at h1
          calc _ = b * ∑ w, ∑ x : Q[T], (if r (w, none, x) = u then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                split_ifs <;> simp
            _ ≤ b * 1 := mul_le_mul_of_nonneg_left h1 hb
            _ = b := mul_one b
  · intro v
    refine (hcol v).trans ?_
    have hc : Function.Injective c := by
      rintro ⟨w1, a1, x1⟩ ⟨w2, a2, x2⟩ h
      have h' := ix.symm.injective h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨⟨hl, hm⟩, hx⟩ := h'
      have hw := uvJetWhiteLabel_injective hl
      have ha : a1 = a2 := by
        cases a1 with
        | none =>
          cases a2 with
          | none => rfl
          | some a' => exact absurd hm.symm (uvJetUnit_ne_zero a')
        | some a =>
          cases a2 with
          | none => exact absurd hm (uvJetUnit_ne_zero a)
          | some a' => rw [uvJetUnit_injective hm]
      subst hw ha hx
      rfl
    calc ∑ t, (if c t = v then ‖k t‖ else 0) ≤ ∑ t, (if c t = v then b else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases h : c t = v
          · simp only [h, ite_true]
            exact (Finset.single_le_sum (f := fun a => ‖lastMode_compensatingJetCoefficient P t.1 a‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ t.2.1)).trans (hk t.1)
          · simp [h]
      _ = b * ∑ t, (if c t = v then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs <;> simp
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left (uvSum_ite_inj_le_one c hc v) hb
      _ = b := mul_one b

/-- The column sums of a product are at most the column-sum bound of the left factor times
the column sums of the right factor. -/
theorem uvMatrix_mul_colSum_le {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hM : ∀ w, ∑ u, ‖M u w‖ ≤ a) (hN : ∀ v, ∑ w, ‖N w v‖ ≤ b) (v : ι) :
    ∑ u, ‖(M * N) u v‖ ≤ a * b := by
  calc ∑ u, ‖(M * N) u v‖ ≤ ∑ u, ∑ w, ‖M u w‖ * ‖N w v‖ := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_mul _ _).le)
    _ = ∑ w, (∑ u, ‖M u w‖) * ‖N w v‖ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ ∑ w, a * ‖N w v‖ :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hM w) (norm_nonneg _)
    _ = a * ∑ w, ‖N w v‖ := by rw [Finset.mul_sum]
    _ ≤ a * b := mul_le_mul_of_nonneg_left (hN v) ha

/-- The `ℓ¹` norm of the columns of `(1 + A)⁻¹` for a matrix `A` of column sums at most `q < 1`. -/
theorem uvResolvent_colSum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {q : ℝ}
    (hq : q < 1) (hA : ∀ v, ∑ u, ‖A u v‖ ≤ q) (v : ι) :
    ∑ u, ‖(1 + A)⁻¹ u v‖ ≤ (1 - q)⁻¹ := by
  have h := uvResolvent_rowSum_le A.transpose hq
    (fun v => by simpa only [Matrix.transpose_apply] using hA v) v
  have e1 : (1 : Matrix ι ι ℂ) + A.transpose = (1 + A).transpose := by
    rw [Matrix.transpose_add, Matrix.transpose_one]
  have e : (1 + A.transpose)⁻¹ = ((1 + A)⁻¹).transpose := by
    rw [e1, Matrix.transpose_nonsing_inv]
  rw [e] at h
  simpa only [Matrix.transpose_apply] using h

/-- Rows of the white receiving coefficient: the push-through identity
`(1 + Jᵀ C)⁻¹ = 1 - Jᵀ (1 + C Jᵀ)⁻¹ C` reduces them to the column sums of the black resolvent. -/
theorem uvWhiteResolvent_rowSum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (C J : Matrix ι ι ℂ)
    {q bJ ccol : ℝ} (hq : q < 1) (hbJ : 0 ≤ bJ)
    (hcolA : ∀ v, ∑ u, ‖(C * J.transpose) u v‖ ≤ q) (hrowJ : ∀ w, ∑ l, ‖J w l‖ ≤ bJ)
    (hcolC : ∀ u, ∑ w, ‖C w u‖ ≤ ccol) (u : ι) :
    ∑ l, ‖((1 + J.transpose * C).transpose)⁻¹ u l‖ ≤ 1 + ccol * bJ * (1 - q)⁻¹ := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hccol : 0 ≤ ccol := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hcolC u)
  have hinv : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr hq'.le
  rw [← Matrix.transpose_nonsing_inv]
  simp only [Matrix.transpose_apply]
  by_cases hdet : IsUnit (1 + C * J.transpose).det
  · have hR : (1 + C * J.transpose) * (1 + C * J.transpose)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    generalize hRdef : (1 + C * J.transpose)⁻¹ = R at hR
    have hid : (1 + J.transpose * C) * (1 - J.transpose * R * C) = 1 := by
      calc (1 + J.transpose * C) * (1 - J.transpose * R * C)
          = 1 + J.transpose * C - J.transpose * ((1 + C * J.transpose) * R) * C := by noncomm_ring
        _ = 1 := by rw [hR]; noncomm_ring
    rw [Matrix.inv_eq_right_inv hid]
    have hRcol (v : ι) : ∑ w, ‖R w v‖ ≤ (1 - q)⁻¹ := by
      rw [← hRdef]; exact uvResolvent_colSum_le _ hq hcolA v
    have hJR (w : ι) : ∑ l, ‖(J.transpose * R) l w‖ ≤ bJ * (1 - q)⁻¹ :=
      uvMatrix_mul_colSum_le J.transpose R hbJ (fun w => by
        simpa only [Matrix.transpose_apply] using hrowJ w) hRcol w
    have hX := uvMatrix_mul_colSum_le (J.transpose * R) C (mul_nonneg hbJ hinv) hJR hcolC u
    calc ∑ l, ‖(1 - J.transpose * R * C) l u‖
        ≤ ∑ l, (‖(1 : Matrix ι ι ℂ) l u‖ + ‖(J.transpose * R * C) l u‖) :=
          Finset.sum_le_sum fun l _ => by
            rw [Matrix.sub_apply]; exact norm_sub_le _ _
      _ = 1 + ∑ l, ‖(J.transpose * R * C) l u‖ := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp [Matrix.one_apply, apply_ite]
      _ ≤ 1 + bJ * (1 - q)⁻¹ * ccol := by
          rw [mul_assoc] at hX ⊢
          exact add_le_add le_rfl hX
      _ = 1 + ccol * bJ * (1 - q)⁻¹ := by ring
  · have hdet' : ¬ IsUnit (1 + J.transpose * C).det := by
      rwa [← Matrix.det_one_add_mul_comm]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet']
    simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity

/-- Every row of the receiving coefficient has `ℓ¹` norm at most `(1 + c_col b_J) (1 - q)⁻¹`,
when `C Jᵀ` has row and column sums at most `q < 1`, `J` has row sums at most `b_J` and `C` has
column sums at most `c_col`. -/
theorem uvFieldNativeSection_receive_rowSum_le_of_products
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    {q bJ ccol : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hbJ : 0 ≤ bJ)
    (hrowA : ∀ u, ∑ v, ‖(C * J.transpose) u v‖ ≤ q)
    (hcolA : ∀ v, ∑ u, ‖(C * J.transpose) u v‖ ≤ q) (hrowJ : ∀ w, ∑ l, ‖J w l‖ ≤ bJ)
    (hcolC : ∀ u, ∑ w, ‖C w u‖ ≤ ccol) (u : JetLeg × Q[T]) :
    ∑ l, ‖uvFieldNativeSection_receive ix C J u l‖ ≤ (1 + ccol * bJ) * (1 - q)⁻¹ := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hinv : 1 ≤ (1 - q)⁻¹ := by
    rw [le_inv_comm₀ one_pos hq']; simpa using hq0
  have hccol : 0 ≤ ccol := by
    refine le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hcolC (ix.symm u))
  rw [← ix.sum_comp]
  by_cases hu : u.1.1.val % 2 = 0
  · simp only [uvFieldNativeSection_receive, hu, ite_true, Equiv.symm_apply_apply]
    refine (uvResolvent_rowSum_le (C * J.transpose) hq hrowA _).trans ?_
    have : 0 ≤ ccol * bJ := mul_nonneg hccol hbJ
    nlinarith [inv_nonneg.mpr hq'.le]
  · simp only [uvFieldNativeSection_receive, hu, ite_false, Equiv.symm_apply_apply]
    refine (uvWhiteResolvent_rowSum_le C J hq hbJ hcolA hrowJ hcolC _).trans ?_
    nlinarith [mul_nonneg hccol hbJ]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
