-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainBirthEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstEndpointValues
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PreparedUnary

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRootEnvelope

/-! # Summed plain covariance births on the canonical pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Metric
open scoped BigOperators ENNReal

/-- Sum the counted polynomial payment for the residual entries of a
unary birth. The ordered self-datum index and complete marked addresses
are both preserved. -/
theorem item4_unaryBirthEnvelope_summable {I : Type}
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hη : 0 ≤ η)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hSelf : 1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5)
    (A : I → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (m : ℝ)
    (hAs : ∀ i, Summable (fun n => (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * A i n))
    (hMass : (∑' i, ENNReal.ofReal (∑' n, (((n + 2 : ℕ) + 1 : ℝ) ^
      (Fintype.card JetLeg + 2)) * A i n)) ≤ ENNReal.ofReal m) :
    let w (i : FreshSelfMarkIndex I) :=
      item4PlainBirthEnvelope i.1.datum b s c₁ cΓ η ζ (fun _ => A i.2.1) i.2.2
    (∀ i, 0 ≤ w i) ∧ Summable w := by
  intro w
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  let lam := 2 * (c₁ / cΓ)
  let Ap i n := (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * A i n
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity
  have hAp i n : 0 ≤ Ap i n := by dsimp only [Ap]; positivity [hA i n]
  have hw i : 0 ≤ w i := item4PlainBirthEnvelope_nonneg i.1.datum hb hs hc₁ hcΓ hη ζ
    (fun _ => A i.2.1) (fun _ => hA i.2.1) i.2.2
  have hfinite : (∑' i, ENNReal.ofReal (w i)) < ⊤ := by
    change (∑' i : (z : JetKernelOneStepCanonicalSelfIndex) × I × WickMarkedRootIndex z.datum.family,
      ENNReal.ofReal (w i)) < ⊤
    rw [ENNReal.tsum_sigma']
    simp only [ENNReal.tsum_prod', tsum_fintype (L := SummationFilter.unconditional _)]
    rw [ENNReal.tsum_comm]
    have hf (i : I) : (∑' z : JetKernelOneStepCanonicalSelfIndex, ∑ j : WickMarkedRootIndex z.datum.family,
        ENNReal.ofReal (w ⟨z, i, j⟩)) ≤
        ENNReal.ofReal ((250 * η) * (4 * jetKernelOneStepSelfConstant * τ ^ 2)) * ENNReal.ofReal (∑' n, Ap i n) := by
      calc
        _ ≤ ∑' z : JetKernelOneStepCanonicalSelfIndex,
            ENNReal.ofReal (250 * η) * ENNReal.ofReal (item4CountedEnvelope z.datum (fun _ => Ap i) a τ lam) := by
          apply ENNReal.tsum_le_tsum
          intro z
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw ⟨z, i, j⟩), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (item4_plainBirthEnvelope_sum_le z.datum hb hs hc₁ hcΓ hη
            ζ hζ (fun _ => A i) (fun _ => hA i))
        _ ≤ _ := by
          let L := 4 * jetKernelOneStepSelfConstant * τ ^ 2
          have hC : 0 ≤ jetKernelOneStepSelfConstant := by
            have h := jetKernelOneStep_le_self_constant 0
            norm_num at h
            linarith
          have hL : 0 ≤ L := by dsimp only [L]; positivity
          rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := 250 * η) (q := L) (by positivity), mul_assoc,
            ← ENNReal.ofReal_mul hL]
          exact mul_le_mul_right (item4_countedUnaryEnvelope_of_degreeEnvelope (Ap i)
            (hAp i) (hAs i) ha hτ hlam hSelf) _
    exact ((ENNReal.tsum_le_tsum hf).trans (by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hMass _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact ⟨hw, (ENNReal.summable_toReal hfinite.ne).congr (fun i => ENNReal.toReal_ofReal (hw i))⟩

/-- A strict degree reserve pays a fixed polynomial cost at every field degree. -/
theorem item4_polynomial_geometric_summable (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Summable (fun n : ℕ => (((n + 2 : ℕ) + 1 : ℝ) ^ d) * (C * q ^ (n + 2))) := by
  let q' := (1 + q) / 2
  have hq' : 0 ≤ q' := by dsimp only [q']; positivity
  have hq₁' : q' < 1 := by dsimp only [q']; linarith
  obtain ⟨L, hL, hpay⟩ := item4_polynomial_paid_by_degree_reserve d
    hq (show q < q' by dsimp only [q']; linarith)
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => (C * L) * q' ^ (n + 2))
    (fun n => by positivity)
  · intro n
    rw [mul_assoc C L]
    exact (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (hpay (n + 2)) hC)
  · exact ((summable_nat_add_iff 2).2 (summable_geometric_of_lt_one hq' hq₁')).mul_left _

private theorem item4_firstBirth_input_count (x : ℝ) :
    (∑' _i : Unit ⊕ Bool, ENNReal.ofReal x) ≤ ENNReal.ofReal (3 * x) := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (Unit ⊕ Bool) = 3 := by decide
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  rfl

/-- The scaled covariance coordinate of a unit direction uses the
unit relative shell constants, including the direction of amplitude zero. -/
noncomputable def Item4Pencil.item4_unitDirection_shellControl
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (k : ℕ) (hk : k ≤ J) (hη : 0 < P.relativeActivity k)
    (v : Item4EndpointCoordinates D.p Q J) (hv : ‖v‖ ≤ 1)
    {κ s c₁ cΓ : ℝ}
    (T : JetKernelTreeShellControl (P.covarianceDirection k) κ s
      (P.relativeActivity k * c₁) (P.relativeActivity k * cΓ)) :
    JetKernelTreeShellControl
      (rescalePairing (P.covarianceDirection k) ((v.pencil P.activity P.relativeActivity P.ratio).1.covariance k))
      κ s (1 * c₁) (1 * cΓ) := by
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let t := (P.relativeActivity k)⁻¹
  have ht : 0 < t := inv_pos.mpr hη
  have hdir : ‖d.1.covariance k‖ ≤ t := by
    rw [PrimitivePencilCoordinates.covariance, dite_eq_left (Nat.lt_succ_of_le hk)]
    change ‖v.2.1 ⟨k, Nat.lt_succ_of_le hk⟩ / (P.relativeActivity k : ℂ)‖ ≤ t
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
      show t = 1 / P.relativeActivity k by exact (one_div _).symm]
    apply (div_le_div_iff_of_pos_right hη).2
    exact (norm_le_pi_norm v.2.1 _).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv))
  simpa only [t, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] using
    rescalePairing_shellControl T (d.1.covariance k) t ht hdir

/-- At shell zero every actual covariance entry birth has one summable
pretrim envelope, on the whole endpoint ball and for all unit directions. -/
theorem Item4Pencil.firstUnaryBirth_pretrimEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B c₁ cΓ : ℝ)
    (hb : 0 < b) (hB : 1 ≤ B) (hbB : b < B) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hSelf : 1 / Real.sqrt 2 + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5)
    {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hP : 0 ≤ P.activity)
    (hκ : κ.val ≤ Q.κ) (hρ : B ≤ Q.ρ) (hQ : Q.s = infraredScale D.shell 0)
    (hV : wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
    (hzero : (P.history 0).2 = 0) (hη : 0 < P.relativeActivity 0) :
    let E := Item4EndpointCoordinates D.p Q J
    let s := infraredScale D.shell 0
    let g (x : E) :=
      let a := x.pencil P.activity P.relativeActivity P.ratio
      D.item4Pair P.history (P.history + a.history) P.covarianceDirection a.1.covariance
    JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2)) s
      (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
    (∀ x ∈ ball (0 : E) r, Nonempty
      (JetKernelTreeShellControl (g x 0) (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
    ∃ w : Item4SeedIx D.loc 0 .unary → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
      ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
        (wickJoinedReweight ((P.seed x v 0 .unary).term i) κ.val s).pretrimNorm κ.val b s ≤
          ENNReal.ofReal (w i) := by
  intro E s g T hG
  obtain ⟨C, hC, hdeg⟩ := Item4Pencil.firstInput_degreeEnvelope_of_endpointBudget (D := D) κ b B hb.le hB hbB
  obtain ⟨hAs, hDegree⟩ := hdeg (J := J) P δ r hδ hr hP hκ hρ hQ hV hzero
  let A (n : ℕ) := C * (δ + P.activity * r) * (b / B) ^ (n + 2)
  let Ap (n : ℕ) := (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * A n
  have hA n : 0 ≤ A n := by dsimp only [A]; positivity
  have hApS : Summable Ap :=
    item4_polynomial_geometric_summable (Fintype.card JetLeg + 2)
      (C * (δ + P.activity * r)) (by positivity)
      (div_pos hb (zero_lt_one.trans_le hB)) ((div_lt_one (zero_lt_one.trans_le hB)).2 hbB)
  have hm := item4_firstBirth_input_count (∑' n, Ap n)
  obtain ⟨hw₀, hw⟩ := item4_unaryBirthEnvelope_summable (I := Unit ⊕ Bool)
    hb T.scale_pos hc₁.le hcΓ (show (0 : ℝ) ≤ 1 by norm_num) 1 one_ne_zero
    (by simpa only [norm_one, mul_one] using hSelf) (fun _ => A) (fun _ => hA)
    (3 * ∑' n, Ap n) (fun _ => hApS) hm
  refine ⟨_, hw₀, hw, ?_⟩
  intro x hx v hv i
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let H : Hist 0 := fun j => (P.history + a.history) j.val
  let U := D.rootInput H (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
  have T' := P.item4_unitDirection_shellControl (Q := Q) 0 (Nat.zero_le J) hη v hv T
  letI sampling : JetSamplingKernel := D.sampler
  exact item4_plainBirth_pretrim_le_of_degreeEnvelope D.shell 0 κ.property.le hb (by norm_num)
    (hG x hx).some T' i.1.datum (fun _ => U.term i.2.1) 1 1 one_ne_zero le_rfl
    (fun _ => A) (fun _ => hA) (fun _ => hAs) (fun _ n => hDegree x hx i.2.1 n) i.2.2

/-- Sum all plain branching covariance addresses, with one polynomial
degree payment for the line and cofactor occurrence choices. -/
theorem item4_branchBirthEnvelope_summable {I : Type}
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hη : 0 ≤ η)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hSelf : 1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5)
    (hBranch : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1)
    (A : I → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (m : ℝ) (hm : 0 ≤ m)
    (hsmall : (2 * (c₁ / cΓ)) * m ≤ 1)
    (hAs : ∀ i, Summable (fun n => (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * A i n))
    (hMass : (∑' i, ENNReal.ofReal (∑' n, (((n + 2 : ℕ) + 1 : ℝ) ^
      (Fintype.card JetLeg + 2)) * A i n)) ≤ ENNReal.ofReal m) :
    let w (i : PlainBranchMarkIndex I) :=
      item4PlainBirthEnvelope i.1.2.1 b s c₁ cΓ η ζ (fun l => A (i.1.2.2 l)) i.2
    (∀ i, 0 ≤ w i) ∧ Summable w := by
  intro w
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  let lam := 2 * (c₁ / cΓ)
  let Ap i n := (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * A i n
  have hAp i n : 0 ≤ Ap i n := by dsimp only [Ap]; positivity [hA i n]
  have hw i : 0 ≤ w i := item4PlainBirthEnvelope_nonneg i.1.2.1 hb hs hc₁ hcΓ hη ζ
    (fun l => A (i.1.2.2 l)) (fun l => hA (i.1.2.2 l)) i.2
  obtain ⟨_, hB₀, _, hBs, _, _⟩ := item4_countedEnvelope_summable_of_degreeEnvelope
    (a := a) (τ := τ) (lam := lam)
    (by dsimp only [a]; positivity) (by dsimp only [τ]; positivity) (by dsimp only [lam]; positivity)
    hSelf hBranch Ap hAp hAs m hm hsmall hMass
  have hfinite : (∑' i, ENNReal.ofReal (w i)) < ⊤ := by
    change (∑' i : (z : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)) ×
      WickMarkedRootIndex z.2.1.family, ENNReal.ofReal (w i)) < ⊤
    rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' z : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I),
        ENNReal.ofReal (250 * η) * ENNReal.ofReal
          (item4CountedEnvelope z.2.1 (fun l => Ap (z.2.2 l)) a τ lam) := by
        apply ENNReal.tsum_le_tsum
        intro z
        rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw ⟨z, j⟩),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (item4_plainBirthEnvelope_sum_le z.2.1 hb hs hc₁ hcΓ hη
          ζ hζ (fun l => A (z.2.2 l)) (fun l => hA (z.2.2 l)))
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hB₀ hBs]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨hw, (ENNReal.summable_toReal hfinite.ne).congr (fun i => ENNReal.toReal_ofReal (hw i))⟩

/-- At shell zero the common envelope includes all arities, ordered
child tuples, signed cofactor entries, and tree-line occurrences. -/
theorem Item4Pencil.firstBranchBirth_pretrimEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B c₁ cΓ : ℝ)
    (hb : 0 < b) (hB : 1 ≤ B) (hbB : b < B) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hSelf : 1 / Real.sqrt 2 + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5)
    (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 → 0 < P.relativeActivity 0 →
      let E := Item4EndpointCoordinates D.p Q J
      let s := infraredScale D.shell 0
      let g (x : E) :=
        let a := x.pencil P.activity P.relativeActivity P.ratio
        D.item4Pair P.history (P.history + a.history) P.covarianceDirection a.1.covariance
      let e (n : ℕ) := C * (δ + P.activity * r) * (b / B) ^ (n + 2)
      let m := 3 * ∑' n, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * e n
      (2 * (c₁ / cΓ)) * m ≤ 1 →
      JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2)) s
        (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
      (∀ x ∈ ball (0 : E) r, Nonempty
        (JetKernelTreeShellControl (g x 0) (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
      ∃ w : Item4SeedIx D.loc 0 .branch → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
        ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
          (wickJoinedReweight ((P.seed x v 0 .branch).term i) κ.val s).pretrimNorm κ.val b s ≤
            ENNReal.ofReal (w i) := by
  obtain ⟨C, hC, hdeg⟩ := Item4Pencil.firstInput_degreeEnvelope_of_endpointBudget (D := D) κ b B hb.le hB hbB
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hδ hr hP hκ hρ hQ hV hzero hη E s g e m hsmall T hG
  obtain ⟨hAs, hDegree⟩ := hdeg (J := J) P δ r hδ hr hP hκ hρ hQ hV hzero
  let Ap (n : ℕ) := (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * e n
  have he n : 0 ≤ e n := by dsimp only [e]; positivity
  have hApS : Summable Ap :=
    item4_polynomial_geometric_summable (Fintype.card JetLeg + 2)
      (C * (δ + P.activity * r)) (by positivity)
      (div_pos hb (zero_lt_one.trans_le hB)) ((div_lt_one (zero_lt_one.trans_le hB)).2 hbB)
  have hm : 0 ≤ m := mul_nonneg (by norm_num) (tsum_nonneg fun n => mul_nonneg (by positivity) (he n))
  obtain ⟨hw₀, hw⟩ := item4_branchBirthEnvelope_summable (I := Unit ⊕ Bool)
    hb T.scale_pos hc₁.le hcΓ (show (0 : ℝ) ≤ 1 by norm_num) 1 one_ne_zero
    (by simpa only [norm_one, mul_one] using hSelf)
    (by simpa only [norm_one, mul_one] using hBranch) (fun _ => e) (fun _ => he)
    m hm hsmall (fun _ => hApS) (item4_firstBirth_input_count (∑' n, Ap n))
  refine ⟨_, hw₀, hw, ?_⟩
  intro x hx v hv i
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let H : Hist 0 := fun j => (P.history + a.history) j.val
  let U := D.rootInput H (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
  have T' := P.item4_unitDirection_shellControl (Q := Q) 0 (Nat.zero_le J) hη v hv T
  letI sampling : JetSamplingKernel := D.sampler
  exact item4_plainBirth_pretrim_le_of_degreeEnvelope D.shell 0 κ.property.le hb (by norm_num)
    (hG x hx).some T' i.1.2.1 (fun l => U.term (i.1.2.2 l)) 1 1 one_ne_zero le_rfl
    (fun _ => e) (fun _ => he) (fun _ => hAs) (fun l n => hDegree x hx (i.1.2.2 l) n) i.2

/-- A joined norm at the stronger degree weight gives a geometric degree profile. -/
theorem item4_joinedDegreeMass_le_geometric_of_wide {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b B s m : ℝ) (hb : 0 ≤ b) (hB : 0 < B) (hs : 0 ≤ s)
    (hK : wickJoinedNormAt K κ B s ≤ ENNReal.ofReal m) (n : ℕ) :
    item4JoinedDegreeMass K κ b s n ≤ ENNReal.ofReal ((b / B) ^ (n + 2) * m) := by
  have hq : 0 ≤ (b / B) ^ (n + 2) := pow_nonneg (div_nonneg hb hB.le) _
  have he : item4JoinedDegreeMass K κ b s n =
      ENNReal.ofReal ((b / B) ^ (n + 2)) * item4JoinedDegreeMass K κ B s n := by
    unfold item4JoinedDegreeMass
    rw [← mul_assoc, ← ENNReal.ofReal_mul hq, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hB.ne']
  rw [he, ENNReal.ofReal_mul hq]
  exact mul_le_mul_right ((item4_joinedDegreeMass_le_joinedNorm K κ B s hs n).trans hK) _

/-- On the positive charts the selected unary row can use the
ordinary prepared input with its two dispensable sine quadratic rows
set to zero. The marked datum and its signed residual entry are unchanged. -/
theorem KernelChart.item4_unaryBirth_eq_of_prepared (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g dg : JetKernelOneStepPairingData D.p) (i : FreshSelfMarkIndex (D.sineFreshSelfInput H R).Ix) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    wickFreshSelfRoot g dg s ζ (D.sineFreshSelfInput H R).term i =
      wickFreshSelfRoot g dg s ζ (D.item4UnaryInput H R).term i := by
  intro s ζ
  rcases i with ⟨z, i | i | i | i, o⟩
  · have he := (oldUnitQuartic_eq D.p ζ (H (Fin.last (j + 1))).1.2.2).symm
    exact congrArg (fun K => wickMarkedRoot g dg s ζ z.datum.family z.datum.mask (fun _ => K) o) he
  · let K := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
    change wickMarkedRoot g dg s ζ z.datum.family z.datum.mask (fun _ => K) o =
      wickMarkedRoot g dg s ζ z.datum.family z.datum.mask
        (fun _ => if D.loc = .sine then JetKernel.zero D.p else K) o
    split_ifs with hD
    · have hK (n : ℕ) (hn : 2 < n) (l : Fin n → JetLeg) (x : Fin n → Pt) :
          K.value n l x = 0 := by
        dsimp only [K]
        rw [D.kin_sub_sine_value hD]
        simp [sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
      exact (wickMarkedRoot_self_eq_zero_of_quadratic z g dg s ζ K hK o).trans
        (wickMarkedRoot_self_eq_zero_of_quadratic z g dg s ζ (JetKernel.zero D.p) (by intros; rfl) o).symm
    · rfl
  · let K := D.oldLocal H
    change wickMarkedRoot g dg s ζ z.datum.family z.datum.mask (fun _ => K) o =
      wickMarkedRoot g dg s ζ z.datum.family z.datum.mask
        (fun _ => if D.loc = .sine then JetKernel.zero D.p else K) o
    split_ifs with hD
    · have hK (n : ℕ) (hn : 2 < n) (l : Fin n → JetLeg) (x : Fin n → Pt) :
          K.value n l x = 0 := by
        dsimp only [K]
        rw [D.oldLocal_sine_value hD H]
        simp [jetLocalQuadratic, JetKernel.onsite, hn.ne',
          sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
      exact (wickMarkedRoot_self_eq_zero_of_quadratic z g dg s ζ K hK o).trans
        (wickMarkedRoot_self_eq_zero_of_quadratic z g dg s ζ (JetKernel.zero D.p) (by intros; rfl) o).symm
    · rfl
  · rfl

/-- The ordinary prefix's stronger degree reserve gives one common
majorant for the positive-shell unary covariance birth on either chart.
On Taylor it also gives the plain branching birth, including every
ordered tuple and marked occurrence. -/
theorem KernelChart.item4_positivePlainBirths_pretrimEnvelope_of_joined
    (D : KernelChart) (κ b B : ℝ) (hb : 0 < b) (hB : 1 ≤ B) (hbB : b < B) (hκ : 0 ≤ κ) :
    ∃ L : ℝ, 0 < L ∧
    ∀ {I Y : Type} {j : ℕ} (U : Set Y) (H : Y → Hist (j + 1))
      (K : I → Y → JetKernel D.p) (tag : Y → I → Bool)
      (g : Y → JetKernelOneStepPairingData D.p) (dg : Y → JetKernelOneStepPairingData D.p)
      {c₁ cΓ η ε x : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hη : 0 < η)
      (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hx : 0 ≤ x)
      (hSelf : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5)
      (hBranch : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1)
      (m : I → ℝ) (hm : Summable m) (hm₀ : ∀ i, 0 ≤ m i) (hmx : (∑' i, m i) ≤ x),
      let s := infraredScale D.shell (j + 1)
      let ζ (y : Y) := 1 + KernelChart.z (H y)
      let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag y⟩
      (∀ y ∈ U, ‖(H y (Fin.last (j + 1))).1‖ ≤ ε ∧
        ‖KernelChart.z (H y)‖ ≤ ε ∧ ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
      (∀ y ∈ U, Nonempty (JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
      (∀ y ∈ U, Nonempty (JetKernelTreeShellControl (dg y) (κ * Real.sqrt (Real.sqrt 2)) s
        (η * c₁) (η * cΓ))) →
      (∀ y ∈ U, ∀ i, wickJoinedNormAt (K i y) κ B s ≤ ENNReal.ofReal (m i)) →
      let G := ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * (b / B) ^ (n + 2)
      let I' := Unit ⊕ Unit ⊕ Unit ⊕ I
      (∃ w : FreshSelfMarkIndex I' → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
        ∀ y ∈ U, ∀ i,
          (wickJoinedReweight (wickFreshSelfRoot (g y) (dg y) s (ζ y) (D.sineFreshSelfInput (H y) (R y)).term i)
            κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i)) ∧
      (D.loc = .taylor → (2 * (c₁ / cΓ)) * (G * (x + 3 * L * ε)) ≤ 1 →
        ∃ w : PlainBranchMarkIndex I' → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
          ∀ y ∈ U, ∀ i,
            (wickJoinedReweight (wickMarkedRoot (g y) (dg y) s (ζ y) i.1.2.1.family i.1.2.1.mask
              (fun l => (D.taylorMarkInput (H y) (R y)).term (i.1.2.2 l)) i.2) κ s).pretrimNorm κ b s ≤
                ENNReal.ofReal (w i)) := by
  obtain ⟨L, hL, hLocal⟩ := D.item4_unaryLocalEnvelope κ B hB
  refine ⟨L, hL, ?_⟩
  intro I Y j U H K tag g dg c₁ cΓ η ε x hc₁ hcΓ hη hε hε₁ hx hSelf hBranch m hm hm₀ hmx
    s ζ R hh hG hT hK G I'
  let ζmin : ℂ := (95 / 96 : ℝ)
  have hmin : ‖ζmin‖ = (95 / 96 : ℝ) := by
    dsimp only [ζmin]
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hmin₀ : ζmin ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hmin]
    norm_num
  have hζ (y : Y) (hy : y ∈ U) : ‖ζmin‖ ≤ ‖ζ y‖ := by
    rw [hmin]
    have he := norm_sub_norm_le (1 : ℂ) (ζ y)
    rw [norm_one, norm_sub_rev, show ζ y - 1 = KernelChart.z (H y) by simp only [ζ, add_sub_cancel_left]] at he
    linarith only [he, (hh y hy).2.2]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hbB₀ : 0 < B := zero_lt_one.trans_le hB
  let m' : I' → ℝ := Sum.elim (fun _ => L * ε)
    (Sum.elim (fun _ => L * ε) (Sum.elim (fun _ => L * ε) m))
  have hm' (i : I') : 0 ≤ m' i := by
    rcases i with i | i | i | i
    · exact mul_nonneg hL.le hε
    · exact mul_nonneg hL.le hε
    · exact mul_nonneg hL.le hε
    · exact hm₀ i
  have hsum : Summable m' ∧ (∑' i, m' i) = 3 * (L * ε) + ∑' i, m i := by
    simpa only [one_mul] using item4_positiveCarry_sum m hm (L * ε) 1
  let K' (y : Y) := (D.item4UnaryInput (H y) (R y)).term
  have hK' (y : Y) (hy : y ∈ U) (i : I') : wickJoinedNormAt (K' y i) κ B s ≤ ENNReal.ofReal (m' i) := by
    have h := hLocal j (H y) ε hε hε₁ (hh y hy).1 (hh y hy).2.1
    rcases i with i | i | i | i
    · exact h (.inl i)
    · exact h (.inr (.inl i))
    · exact h (.inr (.inr (.inl i)))
    · exact hK y hy i
  let A (i : I') (n : ℕ) := (b / B) ^ (n + 2) * m' i
  let p := Fintype.card JetLeg + 2
  have hq : 0 < b / B := div_pos hb hbB₀
  have hq₁ : b / B < 1 := (div_lt_one hbB₀).2 hbB
  have hA i n : 0 ≤ A i n := mul_nonneg (pow_nonneg hq.le _) (hm' i)
  have hAs i : Summable (A i) := ((summable_nat_add_iff 2).2
    (summable_geometric_of_lt_one hq.le hq₁)).mul_right _
  have hApS i : Summable (fun n : ℕ => (((n + 2 : ℕ) + 1 : ℝ) ^ p) * A i n) := by
    simpa only [A, mul_comm ((b / B) ^ _) (m' _)] using
      item4_polynomial_geometric_summable p (m' i) (hm' i) hq hq₁
  have hG₀ : 0 ≤ G := tsum_nonneg (fun _ => by positivity)
  have hMass : (∑' i, ENNReal.ofReal (∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ p) * A i n)) ≤
      ENNReal.ofReal (G * (x + 3 * L * ε)) := by
    have he i : (∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ p) * A i n) = G * m' i := by
      simp only [A, ← mul_assoc, tsum_mul_right, G, p]
    simp_rw [he, ENNReal.ofReal_mul hG₀]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hm' hsum.1, hsum.2]
    apply mul_le_mul_right
    exact ENNReal.ofReal_le_ofReal (by linarith only [hmx])
  let sampling : JetSamplingKernel := D.sampler
  have hRow {r : ℕ} (y : Y) (hy : y ∈ U) (d : JetKernelOneStepColorDatum (r + 1))
      (ch : Fin (r + 1) → I') (i : WickMarkedRootIndex d.family) :
      (wickJoinedReweight (wickMarkedRoot (g y) (dg y) s (ζ y) d.family d.mask
        (fun l => K' y (ch l)) i) κ s).pretrimNorm κ b s ≤
          ENNReal.ofReal (item4PlainBirthEnvelope d b s c₁ cΓ η ζmin (fun l => A (ch l)) i) := by
    exact item4_plainBirth_pretrim_le_of_degreeEnvelope D.shell (j + 1) hκ hb hη
      (hG y hy).some (hT y hy).some d (fun l => K' y (ch l)) (ζ y) ζmin hmin₀ (hζ y hy)
      (fun l => A (ch l)) (fun l => hA (ch l)) (fun l => hAs (ch l))
      (fun l n => item4_joinedDegreeMass_le_geometric_of_wide (K' y (ch l)) κ b B s (m' (ch l))
        hb.le hbB₀ hs.le (hK' y hy (ch l)) n) i
  obtain ⟨hw₀, hw⟩ := item4_unaryBirthEnvelope_summable hb hs hc₁.le hcΓ hη.le ζmin hmin₀
    (by rw [hmin]; exact hSelf) A hA _ hApS hMass
  refine ⟨⟨_, hw₀, hw, ?_⟩, ?_⟩
  · intro y hy i
    rw [D.item4_unaryBirth_eq_of_prepared (H y) (R y) (g y) (dg y) i]
    exact hRow y hy i.1.datum (fun _ => i.2.1) i.2.2
  · intro hD hsmall
    obtain ⟨hw₀, hw⟩ := item4_branchBirthEnvelope_summable hb hs hc₁.le hcΓ hη.le ζmin hmin₀
      (by rw [hmin]; exact hSelf) (by rw [hmin]; exact hBranch) A hA _
      (mul_nonneg hG₀ (by positivity)) hsmall hApS hMass
    refine ⟨_, hw₀, hw, ?_⟩
    intro y hy i
    have hne : D.loc ≠ .sine := fun h => Loc.noConfusion (hD.symm.trans h)
    have he (l : I') : (D.taylorMarkInput (H y) (R y)).term l = K' y l := by
      rcases l with l | l | l | l
      · rfl
      · let N := (D.kin (j + 1) (KernelChart.z (H y))).smul (-1)
        change N = if D.loc = .sine then JetKernel.zero D.p else N
        exact (ite_eq_right hne).symm
      · let L := D.oldLocal (H y)
        change L = if D.loc = .sine then JetKernel.zero D.p else L
        exact (ite_eq_right hne).symm
      · rfl
    simp only [he]
    exact hRow y hy i.1.2.1 i.1.2.2 i.2

end TiltedIsing.Impl.RG.Packet3
