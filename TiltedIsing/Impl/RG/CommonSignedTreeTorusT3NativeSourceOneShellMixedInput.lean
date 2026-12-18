-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedTree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSourceGauge
import Mathlib.Tactic

/-! # Combining the relative bulk and absolute sourced input rows -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Translate a bulk row at its fixed quotient pivot to an absolute
representative of that pivot. Extending by zero to all absolute lifts
keeps the original signed sum. -/
theorem bulkRow_anchored_lifts_hasSum {ι : Type*} (Γ : AddSubgroup (ℤ × ℤ))
    (K : (ι → ℤ × ℤ) → ℂ) (hK : ∀ t y, K (fun i => y i + t) = K y)
    (x : ι → Q[Γ]) (pivot : ι) (U : ℂ) :
    let Y := {y : ι → ℤ × ℤ // y pivot = 0 ∧ ∀ i, (y i : Q[Γ]) = x i - x pivot}
    let Z := {z : ι → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
    let base := infraredTorusImageEquiv Γ (x pivot, 0)
    let F (z : Z) := if z.val pivot = base then K z.val else 0
    Summable (fun y : Y => ‖K y.val‖) → HasSum (fun y : Y => K y.val) U →
    Summable (fun z : Z => ‖F z‖) ∧ HasSum F U := by
  intro Y Z base F habs hsum
  let S : Set Z := {z | z.val pivot = base}
  have hbase : (base : Q[Γ]) = x pivot := infraredTorusImageEquiv_quotient Γ _ _
  let e : Y ≃ S :=
    { toFun := fun y => ⟨⟨fun i => y.val i + base, fun i => by
          rw [QuotientAddGroup.mk_add, y.property.2 i, hbase, sub_add_cancel]⟩, by
          change y.val pivot + base = base
          rw [y.property.1, zero_add]⟩
      invFun := fun z => ⟨fun i => z.val.val i - base, by
          change z.val.val pivot - base = 0
          rw [show z.val.val pivot = base from z.property, sub_self], fun i => by
          rw [QuotientAddGroup.mk_sub, z.val.property i, hbase]⟩
      left_inv := by
        intro y
        apply Subtype.ext
        funext i
        exact add_sub_cancel_right _ _
      right_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        funext i
        exact sub_add_cancel _ _ }
  have hF (y : Y) : F (e y).val = K y.val := by
    change (if (e y).val.val pivot = base then K (fun i => y.val i + base) else 0) = _
    have hp : (e y).val.val pivot = base := (e y).property
    rw [if_pos hp, hK]
  have hsF : Function.support F ⊆ S := by
    intro z hz
    by_contra h
    exact hz (if_neg h)
  have hsN : Function.support (fun z => ‖F z‖) ⊆ S := by
    intro z hz
    exact hsF (fun h => hz (by simp only [h, norm_zero]))
  have hn : Summable (fun z : S => ‖F z.val‖) :=
    e.summable_iff.mp (habs.congr (fun y => (congrArg norm (hF y)).symm))
  have hsign : HasSum (fun z : S => F z.val) U :=
    e.hasSum_iff.mp (hsum.congr_fun hF)
  exact ⟨⟨_, (hasSum_subtype_iff_of_support_subset hsN).mp hn.hasSum⟩,
    (hasSum_subtype_iff_of_support_subset hsF).mp hsign⟩

/-- Scaling the gauged sourced row to unit BBF coordinates agrees with the
input read from the sourced quotient chart. Spatial weights cancel against
the chart coordinate. -/
theorem sourcedBBFRescaledInput_hasSum_of_periodization
    (Γ : AddSubgroup (ℤ × ℤ)) {m n : ℕ}
    (e : Fin m → Q[Γ]) (K : PlanarSourcedJetRows) (v : SourcedJetChart Γ)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ a y, ‖χ a y‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hv : sourcedJetChartDecode Γ e 2 κ ρ s v =
      planarSourcedPeriodization Γ
        (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) K)
    (heven : Even (n + 2)) (b : Fin (n + 2) → Bool) (a : Fin (n + 2) → JetLeg)
    (hK : Summable (fun y => ‖K n a y‖)) (x : Fin (n + 2) → Q[Γ]) :
    let Y := {y : Fin (n + 2) → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i}
    let F (y : Y) := if jetKernelOneStepWordColorMask b a then
      ((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ) *
        (∏ i, (s : ℂ) ^ (a i).2.order) *
          ((∏ i, χ (a i) (y.val i)) * K n a y.val) else 0
    Summable (fun y => ‖F y‖) ∧
      HasSum F ((∏ i, χ (a i) (infraredTorusImageEquiv Γ (x i, 0))) *
        sourcedBBFRescaledInput Γ e κ s v n b a x) := by
  intro Y F
  let d := n + 2
  let A := ((ρ ^ d * (Real.sqrt s) ^ d : ℝ) : ℂ) * ∏ i, (s : ℂ) ^ (a i).2.order
  by_cases hb : jetKernelOneStepWordColorMask b a
  · let D := quotientTupleDiameter Γ (Sum.elim e x)
    let E := Real.exp (κ * Real.sqrt (s * D))
    let P := planarSourcedPeriodization Γ
      (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) K n a x
    have hcoord := congrFun (congrFun (congrFun hv n) a) x
    have hw := sourcedJetChartWeight_pos Γ e 2 κ ρ s hρ hs ⟨n, a, x⟩
    have hcoord' : v ⟨n, a, x⟩ = P *
        (sourcedJetChartWeight Γ e 2 κ ρ s ⟨n, a, x⟩ : ℂ) :=
      (div_eq_iff (Complex.ofReal_ne_zero.mpr hw.ne')).mp hcoord
    let B := ρ ^ d * (Real.sqrt s) ^ d
    have hpow := jetKernelOneStep_input_engineering d heven ρ s hρ hs
    have hB : ‖(B : ℂ)‖ = B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      dsimp [B]
      positivity
    change (s ^ 2)⁻¹ * ‖(B : ℂ)‖ = _ at hpow
    rw [hB] at hpow
    have hscaleR : (s ^ 2 * d.factorial / E) *
        sourcedJetChartWeight Γ e 2 κ ρ s ⟨n, a, x⟩ = B * s ^ jetWordOrder a := by
      unfold sourcedJetChartWeight
      change (s ^ 2 * d.factorial / E) *
        ((ρ ^ d * s ^ (((n : ℝ) + 2) / 2 - 2) / d.factorial) *
          (s ^ jetWordOrder a * E)) = _
      have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
      have hE : E ≠ 0 := Real.exp_ne_zero _
      have hcast : (d : ℝ) = (n : ℝ) + 2 := by push_cast [d]; rfl
      rw [← hcast, ← hpow]
      field_simp
    have hscale : ((s ^ 2 * d.factorial / E : ℝ) : ℂ) *
        (sourcedJetChartWeight Γ e 2 κ ρ s ⟨n, a, x⟩ : ℂ) = A := by
      unfold A
      rw [Finset.prod_pow_eq_pow_sum]
      change _ = (B : ℂ) * (s : ℂ) ^ jetWordOrder a
      exact_mod_cast hscaleR
    have hvalue : sourcedBBFRescaledInput Γ e κ s v n b a x = A * P := by
      simp only [sourcedBBFRescaledInput, hb, if_true]
      change ((s ^ 2 * d.factorial / E : ℝ) : ℂ) * v ⟨n, a, x⟩ = _
      rw [hcoord', ← hscale]
      ring
    have h := sourcedRow_gauged_lifts_hasSum Γ (fun i => χ (a i)) (fun i => hχ (a i))
      (K n a) hK x
    refine ⟨(h.1.mul_left ‖A‖).congr (fun y => ?_), ?_⟩
    · simp only [F, hb, if_true, norm_mul, A, d]
    · rw [hvalue]
      have hsum : HasSum (fun y : Y => A * ((∏ i, χ (a i) (y.val i)) * K n a y.val))
          (A * ((∏ i, χ (a i) (infraredTorusImageEquiv Γ (x i, 0))) * P)) := h.2.mul_left A
      rw [mul_left_comm] at hsum
      apply hsum.congr_fun
      intro y
      simp only [F, hb, ite_true, A, d]
  · exact ⟨by simpa only [F, hb, if_false, norm_zero] using
      (summable_zero : Summable (fun _ : Y => (0 : ℝ))),
      by simpa only [F, sourcedBBFRescaledInput, hb, if_false, mul_zero] using
        (hasSum_zero : HasSum (fun _ : Y => (0 : ℂ)) 0)⟩

/-- Use a relative pinned image sum for each bulk child and an absolute one
for each sourced child. The product is an absolutely convergent sum on the
full word fibre, supported on the prescribed bulk pivots. -/
theorem sourcedMixedInputProduct_hasSum_of_rows
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → Q[Γ]) → ℂ)
    (m : Fin s → ℕ) (pivot : (i : Fin s) → Fin (a.words i).length)
    (htranslate : ∀ i, m i = 0 → ∀ β y t, K i β (fun j => y j + t) = K i β y)
    (hbulk : ∀ i, m i = 0 → ∀ β (u : Fin (a.words i).length → Q[Γ]),
      let Y := {y : Fin (a.words i).length → ℤ × ℤ //
        y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) = u j - u (pivot i)}
      Summable (fun y : Y => ‖K i β y.val‖) ∧
        HasSum (fun y : Y => K i β y.val) (Kq i β u))
    (hsource : ∀ i, m i ≠ 0 → ∀ β (u : Fin (a.words i).length → Q[Γ]),
      let Y := {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j}
      Summable (fun y : Y => ‖K i β y.val‖) ∧
        HasSum (fun y : Y => K i β y.val) (Kq i β u))
    (w : Fin N → L × Q[Γ]) :
    let base i := infraredTorusImageEquiv Γ ((w ((a.words i).get (pivot i))).2, 0)
    let K₀ i β x := if m i = 0 ∧ x (pivot i) ≠ base i then 0 else K i β x
    let F (v : SourcedWordFiber Γ w) := jetKernelOneStepInputProduct a K₀ v.val
    Summable (fun v => ‖F v‖) ∧ HasSum F (jetKernelOneStepInputProduct a Kq w) := by
  intro base K₀ F
  let P (i : Fin s) (u : Fin (a.words i).length → Q[Γ]) :=
    infraredTorusImageEquiv Γ (u (pivot i), 0)
  let K' i β (x : Fin (a.words i).length → ℤ × ℤ) :=
    if m i = 0 ∧ x (pivot i) ≠ P i (fun j => (x j : Q[Γ])) then 0 else K i β x
  have hK' : ∀ i β (u : Fin (a.words i).length → Q[Γ]),
      let Y := {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j}
      Summable (fun y : Y => ‖K' i β y.val‖) ∧
        HasSum (fun y : Y => K' i β y.val) (Kq i β u) := by
    intro i β u Y
    by_cases hm : m i = 0
    · have h := hbulk i hm β u
      obtain ⟨hn, hv⟩ := bulkRow_anchored_lifts_hasSum Γ (K i β) (fun t y => htranslate i hm β y t)
        u (pivot i) (Kq i β u) h.1 h.2
      have heq (y : Y) : K' i β y.val =
          if y.val (pivot i) = P i u then K i β y.val else 0 := by
        simp only [K', P, y.property, hm, true_and]
        by_cases h : y.val (pivot i) = infraredTorusImageEquiv Γ (u (pivot i), 0) <;> simp [h]
      exact ⟨hn.congr (fun y => congrArg norm (heq y).symm), hv.congr_fun heq⟩
    · obtain ⟨hn, hv⟩ := hsource i hm β u
      simpa only [K', hm, false_and, ite_false] using
        (show Summable (fun y : Y => ‖K i β y.val‖) ∧
          HasSum (fun y : Y => K i β y.val) (Kq i β u) from ⟨hn, hv⟩)
  have h := sourcedInputProduct_hasSum_of_lift Γ a K' Kq hK' w
  have heq (v : SourcedWordFiber Γ w) :
      jetKernelOneStepInputProduct a K' v.val = F v := by
    unfold F jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    let j := (a.words i).get (pivot i)
    have hp : ((v.val j).2 : Q[Γ]) = (w j).2 :=
      congrArg Prod.snd (congrFun v.property j)
    dsimp only [K', K₀, P, base]
    have he : ((v.val ((a.words i).get (pivot i))).2 : Q[Γ]) =
        (w ((a.words i).get (pivot i))).2 := hp
    simp only [he]
  exact ⟨h.1.congr (fun v => congrArg norm (heq v)), h.2.congr_fun (fun v => (heq v).symm)⟩

/-- Encode the sourced periodic-gauge row with its representative phases.
The phases preserve the chart budget used by the selection and colour sum. -/
theorem sourcedJetChart_of_gauged_periodization
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ a y, ‖χ a y‖ = 1)
    (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : planarSourcedJetRowNorm e K σ κ ρ s < ⊤) :
    let eq := fun i => (e i : Q[Γ])
    let P := planarSourcedPeriodization Γ
      (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) K
    let Q : SourcedJetRows Γ := fun n a x =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (x i, 0))) * P n a x
    ∃ v : SourcedJetChart Γ, sourcedJetChartDecode Γ eq σ κ ρ s v = Q ∧
      ENNReal.ofReal ‖v‖ ≤ planarSourcedJetRowNorm e K σ κ ρ s := by
  intro eq P Q
  have hnorm : sourcedJetRowNorm Γ eq Q σ κ ρ s =
      sourcedJetRowNorm Γ eq P σ κ ρ s := by
    unfold sourcedJetRowNorm
    apply tsum_congr
    intro i
    simp only [Q, norm_mul, norm_prod, hχ, Finset.prod_const_one, one_mul]
  have hle : sourcedJetRowNorm Γ eq Q σ κ ρ s ≤ planarSourcedJetRowNorm e K σ κ ρ s := by
    rw [hnorm]
    exact sourcedJetRowNorm_planarSourcedPeriodization_le Γ e _
      (fun _ a i γ => hχ (a i) γ.val) K σ κ ρ s hκ hρ.le hs
  let hQ := hle.trans_lt hK
  exact ⟨sourcedJetChartEncode Γ eq σ κ ρ s hρ hs Q hQ,
    sourcedJetChartDecode_encode Γ eq σ κ ρ s hρ hs Q hQ,
    (sourcedJetChartEncode_norm Γ eq σ κ ρ s hρ hs Q hQ).le.trans hle⟩

end TiltedIsing.Impl.RG
