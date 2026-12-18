-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBirthSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SinePreparedEnvelope

/-! # Positive-shell sine label profiles from the common ordinary prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem item4_sineBirth_localLabel_le
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (κ b radius M L : ℝ) (hb : 0 < b) (hr : 0 ≤ radius) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hRadius : radius ≤ M * infraredScale D.shell (j + 1))
    (hCost : M * D.oldUnitWeightedLocalCost b (H (Fin.last (j + 1))).1 (KernelChart.z H) ≤ L)
    (a : Unit ⊕ Unit ⊕ Unit) (n : ℕ) (c : Fin (n + 2) → Bool) :
    let s := infraredScale D.shell (j + 1)
    let i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix :=
      match a with
      | .inl t => .inl t
      | .inr (.inl t) => .inr (.inl t)
      | .inr (.inr t) => .inr (.inr (.inl t))
    ∀ (u : sineAddressComponents i) (l : Fin (n + 2) → JetLeg),
      (if jetKernelOneStepWordColorMask c l then sineBranchDegreeWeight b s (n + 2) *
        D.sineInputChargedSlice H R i u κ s radius l else 0) ≤
      if n = (match a with | .inl _ => 2 | .inr _ => 0) then L else 0 := by
  intro s i u l
  let V (u : sineAddressComponents i) (l : Fin (n + 2) → JetLeg) :=
    if jetKernelOneStepWordColorMask c l then sineBranchDegreeWeight b s (n + 2) *
      D.sineInputChargedSlice H R i u κ s radius l else 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hV u l : 0 ≤ V u l := by
    dsimp only [V]
    split_ifs
    · exact mul_nonneg (by unfold sineBranchDegreeWeight; positivity)
        (D.sineInputChargedSlice_nonneg H R i u κ s radius hr l)
    · exact le_rfl
  refine ((Finset.single_le_sum (fun l _ => hV u l) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (fun u _ => Finset.sum_nonneg (fun l _ => hV u l)) (Finset.mem_univ u))).trans ?_
  rcases a with a | a | a
  · exact D.item4_sineLocalColors_le_of_cost H R κ b radius M L hb hr hM hL hRadius hCost (.inl a) n c
  · exact D.item4_sineLocalColors_le_of_cost H R κ b radius M L hb hr hM hL hRadius hCost (.inr (.inl a)) n c
  · exact D.item4_sineLocalColors_le_of_cost H R κ b radius M L hb hr hM hL hRadius hCost (.inr (.inr a)) n c

private theorem item4_sineBirth_localCount_le {U : Type} [Fintype U] (hU : Fintype.card U ≤ 6)
    (d n : ℕ) (hd : d ≤ 2) {L : ℝ} (hL : 0 ≤ L) :
    (∑ _c : Fin (n + 2) → Bool, ∑ _u : U, ∑ _l : Fin (n + 2) → JetLeg,
      (((n + 2 : ℕ) + 1 : ℝ) ^ 2) * (if n = d then L else 0)) ≤
      if n = d then (16 * 6 * Fintype.card JetLeg ^ 4 * 25 : ℝ) * L else 0 := by
  by_cases hn : n = d
  · subst n
    simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    have h₂ : (2 : ℝ) ^ (d + 2) ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (by omega : d + 2 ≤ 4)).trans_eq (by norm_num)
    have hJ : (Fintype.card JetLeg : ℝ) ^ (d + 2) ≤ (Fintype.card JetLeg : ℝ) ^ 4 := by
      have hn : Nonempty JetLeg := ⟨(0, JetMultiIndex.zero)⟩
      have hc : 0 < Fintype.card JetLeg := Fintype.card_pos_iff.mpr hn
      exact pow_le_pow_right₀ (by exact_mod_cast hc) (by omega)
    have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    have hD : ((d : ℝ) + 2 + 1) ^ 2 ≤ 25 :=
      (pow_le_pow_left₀ (by positivity) (show (d : ℝ) + 2 + 1 ≤ 5 by linarith) 2).trans_eq (by norm_num)
    have hUc : (Fintype.card U : ℝ) ≤ 6 := by exact_mod_cast hU
    calc
      _ ≤ 16 * (6 * ((Fintype.card JetLeg : ℝ) ^ 4 * (25 * L))) := by
        apply mul_le_mul h₂ _ (by positivity) (by norm_num)
        apply mul_le_mul hUc _ (by positivity) (by norm_num)
        apply mul_le_mul hJ _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hD hL
      _ = _ := by ring
  · simp [hn]

private theorem item4_sineBirth_wordProfile_sum_le {n : ℕ} (c : Fin (n + 2) → Bool) :
    (∑ l, (item4CompleteLabelProfile c l).toReal) ≤ (((n + 2 : ℕ) + 1 : ℝ) ^ Fintype.card JetLeg) := by
  have h := item4CompleteLabelProfile_sum_le c
  have htop : (((↑(n + 2) : ENNReal) + 1) ^ Fintype.card JetLeg) ≠ ⊤ := by simp
  have hl l : item4CompleteLabelProfile c l ≠ ⊤ :=
    ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ l)).trans_lt
      (h.trans_lt (lt_top_iff_ne_top.mpr htop))).ne
  rw [← ENNReal.toReal_sum (fun l _ => hl l)]
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_add (by simp : (↑(n + 2) : ENNReal) ≠ ⊤)
    ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] using ENNReal.toReal_mono htop h

/-- Degree budgets for prescribed sine pieces and ordinary remainder addresses. -/
@[expose] noncomputable def item4SineBirthDegreeProfile {I : Type} (L : ℝ) (e : I → ℕ → ℝ) :
    (Unit ⊕ Unit ⊕ Unit ⊕ I) → ℕ → ℝ :=
  fun i n =>
    let C := (16 * 6 * Fintype.card JetLeg ^ 4 * 25 : ℝ) * L
    match i with
    | .inl _ => if n = 2 then C else 0
    | .inr (.inl _) | .inr (.inr (.inl _)) => if n = 0 then C else 0
    | .inr (.inr (.inr i)) => (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * e i n

/-- One common component and label profile on the positive sine chart.
The local components have finite label degrees. Ordinary remainder
children use the exact colour partition and the complete-label orbit
profile. The counts of marked slots are included in the output budget. -/
theorem KernelChart.item4_sineBirthLabelProfile_of_degreeEnvelope
    (D : KernelChart) {j : ℕ} {I Y : Type} (U : Set Y)
    (H : Y → Hist (j + 1)) (K : I → Y → JetKernel D.p) (tag : Y → I → Bool)
    (κ b radius M L : ℝ) (hb : 0 < b) (hr : 0 ≤ radius) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hRadius : radius ≤ M * infraredScale D.shell (j + 1))
    (hCost : ∀ y ∈ U, M * D.oldUnitWeightedLocalCost b (H y (Fin.last (j + 1))).1 (KernelChart.z (H y)) ≤ L)
    (e : I → ℕ → ℝ) (he : ∀ i n, 0 ≤ e i n)
    (hK : ∀ y ∈ U, ∀ i n, item4JoinedDegreeMass (K i y) κ b (infraredScale D.shell (j + 1)) n ≤
      ENNReal.ofReal (e i n)) :
    let s := infraredScale D.shell (j + 1)
    let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag y⟩
    let J := Unit ⊕ Unit ⊕ Unit ⊕ I
    let A := item4SineBirthDegreeProfile L e
    ∃ F : (i : J) → (n : ℕ) → (Fin (n + 2) → Bool) →
        sineAddressComponents i → (Fin (n + 2) → JetLeg) → ℝ,
      (∀ i n c u l, 0 ≤ F i n c u l) ∧
      (∀ i n, (∑ c : Fin (n + 2) → Bool, ∑ u : sineAddressComponents i, ∑ l : Fin (n + 2) → JetLeg,
         ((((n + 2 : ℕ) + 1 : ℝ) ^ 2) * (F i n c u l * sineBranchDegreeWeight b s (n + 2)))) ≤ A i n) ∧
      ∀ y ∈ U, ∀ i n c u l,
        (if jetKernelOneStepWordColorMask c l then D.sineInputChargedSlice (H y) (R y) i u κ s radius l else 0) ≤
          F i n c u l := by
  intro s R J A
  let P (i : J) (n : ℕ) (c : Fin (n + 2) → Bool) (_u : sineAddressComponents i)
      (l : Fin (n + 2) → JetLeg) : ℝ :=
    match i with
    | .inl _ => if n = 2 then L else 0
    | .inr (.inl _) | .inr (.inr (.inl _)) => if n = 0 then L else 0
    | .inr (.inr (.inr i)) => (item4CompleteLabelProfile c l).toReal * (item4ColorProfile n c * e i n)
  let w (n : ℕ) := sineBranchDegreeWeight b s (n + 2)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hw n : 0 < w n := by dsimp only [w, sineBranchDegreeWeight]; positivity
  let F i n c u l := P i n c u l / w n
  have hP (i : J) n c u l : 0 ≤ P i n c u l := by
    rcases i with i | i | i | i <;> dsimp only [P]
    · split_ifs <;> first | exact hL | exact le_rfl
    · split_ifs <;> first | exact hL | exact le_rfl
    · split_ifs <;> first | exact hL | exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (item4ColorProfile_nonneg _ _) (he _ _))
  refine ⟨F, fun i n c u l => div_nonneg (hP i n c u l) (hw n).le, ?_, ?_⟩
  · intro i n
    simp only [F, show sineBranchDegreeWeight b s (n + 2) = w n from rfl, div_mul_cancel₀ _ (hw n).ne']
    rcases i with i | i | i | i
    · exact item4_sineBirth_localCount_le (U := Unit) (by decide) 2 n le_rfl hL
    · exact item4_sineBirth_localCount_le (U := Fin 2 × Fin 2) (by decide) 0 n (by omega) hL
    · exact item4_sineBirth_localCount_le (U := Fin 2 ⊕ (Fin 2 × Fin 2)) (by decide) 0 n (by omega) hL
    · change (∑ c : Fin (n + 2) → Bool, ∑ _u : Unit, ∑ l : Fin (n + 2) → JetLeg,
        (((n + 2 : ℕ) + 1 : ℝ) ^ 2) *
          ((item4CompleteLabelProfile c l).toReal * (item4ColorProfile n c * e i n))) ≤ _
      simp only [Fintype.sum_unique, ← Finset.mul_sum, ← Finset.sum_mul]
      have hc c : 0 ≤ item4ColorProfile n c * e i n := mul_nonneg (item4ColorProfile_nonneg _ _) (he _ _)
      apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ =>
        mul_le_mul_of_nonneg_right (item4_sineBirth_wordProfile_sum_le (n := n) c) (hc c))) (sq_nonneg _)).trans
      rw [← Finset.mul_sum]
      have hp : (∑ c, item4ColorProfile n c * e i n) ≤ e i n := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (item4ColorProfile_sum_le n) (he i n)).trans_eq (one_mul _)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (sq_nonneg _)).trans_eq ?_
      dsimp only [A, item4SineBirthDegreeProfile]
      rw [pow_add]
      ring
  · intro y hy i n c u l
    apply (le_div_iff₀ (hw n)).2
    rw [mul_comm, mul_ite, mul_zero]
    rcases i with i | i | i | i
    · exact item4_sineBirth_localLabel_le D (H y) (R y) κ b radius M L hb hr hM hL hRadius (hCost y hy) (.inl i) n c u l
    · exact item4_sineBirth_localLabel_le D (H y) (R y) κ b radius M L hb hr hM hL hRadius (hCost y hy) (.inr (.inl i)) n c u l
    · exact item4_sineBirth_localLabel_le D (H y) (R y) κ b radius M L hb hr hM hL hRadius (hCost y hy) (.inr (.inr i)) n c u l
    · simpa only [KernelChart.sineInputChargedSlice, KernelChart.sineInputSlopeComponent,
        KernelChart.sineComponentLabelBudget, Option.isSome_none, Bool.false_eq_true, ite_false, one_mul,
        KernelChart.sineInputComponent, R, w, P] using
          item4_markedOrdinaryLabelMass_le_of_degreeEnvelope (K i y) κ b s hb hs n c l (e i n) (he i n) (hK y hy i n)

/-- The actual sine branching covariance rows on the common endpoint
ball admit a single summable pretrim envelope. The complete, signed
displacement calculation precedes the absolute norm at every address. -/
theorem KernelChart.item4_positiveSineBirth_pretrimEnvelope_of_degreeEnvelope [JetSamplingKernel]
    (D : KernelChart) {j : ℕ} {I Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
    (K : I → Y → JetKernel D.p) (tag : Y → I → Bool)
    (g dg : Y → JetKernelOneStepPairingData D.p) (κ b c₁ cΓ radius M L η : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hr : 0 < radius)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hη : 0 < η)
    (ζmin : ℂ) (hζmin : ζmin ≠ 0)
    (hBranch : 1 / Real.sqrt (2 * ‖ζmin‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1) :
    let s := infraredScale D.shell (j + 1)
    let ζ (y : Y) := 1 + KernelChart.z (H y)
    let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag y⟩
    radius ≤ M * s →
    (∀ y ∈ U, M * D.oldUnitWeightedLocalCost b (H y (Fin.last (j + 1))).1 (KernelChart.z (H y)) ≤ L) →
    (∀ y ∈ U, ‖ζmin‖ ≤ ‖ζ y‖) →
    (∀ y ∈ U, ∃ S : JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
      S.HasDisplacementBound radius) →
    (∀ y ∈ U, ∃ T : JetKernelTreeShellControl (dg y) (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ),
      T.HasDisplacementBound radius) →
    let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
      ‖sineWickCovariance G a b (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
    (∀ y ∈ U, ∀ l m a b, Summable (F (g y).value l m a b) ∧
      (∑' x, F (g y).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
    (∀ y ∈ U, ∀ l m a b, Summable (F (dg y).value l m a b) ∧
      (∑' x, F (dg y).value l m a b x) ≤ (η * c₁ / s) * f l a * f m b) →
    ∀ (e : I → ℕ → ℝ) (he : ∀ i n, 0 ≤ e i n)
      (heS : ∀ i, Summable (fun n => (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * e i n))
      (m : ℝ) (hm : 0 ≤ m) (hsmall : 2 * (c₁ / cΓ) * m ≤ 1),
      let A := item4SineBirthDegreeProfile L e
      (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal m →
      (∀ y ∈ U, ∀ i n, item4JoinedDegreeMass (K i y) κ b s n ≤ ENNReal.ofReal (e i n)) →
      ∃ w : FreshBranchMarkIndex I → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
        ∀ y ∈ U, ∀ i,
          (wickJoinedReweight (wickMarkedRoot (g y) (dg y) s (ζ y) i.1.2.1.family i.1.2.1.mask
            (fun l => D.sineInputComponent (H y) (R y) (i.1.2.2 l) (i.2.1 l)) i.2.2) κ s).pretrimNorm κ b s ≤
              ENNReal.ofReal (w i) := by
  intro s ζ R hRadius hCost hζ hS hT G f hLine hDir e he heS m hm hsmall A hMass hK
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let C := (16 * 6 * Fintype.card JetLeg ^ 4 * 25 : ℝ) * L
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA i n : 0 ≤ A i n := by
    rcases i with i | i | i | i
    · change 0 ≤ if n = 2 then C else 0
      split_ifs <;> first | exact hC | exact le_rfl
    · change 0 ≤ if n = 0 then C else 0
      split_ifs <;> first | exact hC | exact le_rfl
    · change 0 ≤ if n = 0 then C else 0
      split_ifs <;> first | exact hC | exact le_rfl
    · exact mul_nonneg (by positivity) (he i n)
  have hAs i : Summable (A i) := by
    rcases i with i | i | i | i
    · change Summable (fun n : ℕ => if n = 2 then C else 0)
      exact (hasSum_ite_eq 2 C).summable
    · change Summable (fun n : ℕ => if n = 0 then C else 0)
      exact (hasSum_ite_eq 0 C).summable
    · change Summable (fun n : ℕ => if n = 0 then C else 0)
      exact (hasSum_ite_eq 0 C).summable
    · exact heS i
  obtain ⟨F, hF, hFP, hFL⟩ := D.item4_sineBirthLabelProfile_of_degreeEnvelope
    U H K tag κ b radius M L hb hr.le hM hL hRadius hCost e he hK
  obtain ⟨hw₀, hw⟩ := item4_sineBirthEnvelope_summable_of_colorProfile hb hs hc₁.le hcΓ hη.le
    ζmin hζmin hBranch F hF A hA hAs m hm hsmall hMass hFP
  refine ⟨_, hw₀, hw, ?_⟩
  intro y hy i
  obtain ⟨S, hsS⟩ := hS y hy
  obtain ⟨T, hsT⟩ := hT y hy
  let d := i.1.2.1
  let ch := i.1.2.2
  let u := i.2.1
  let o := i.2.2
  have hm' : 2 ≤ d.external := d.nonconstant
  obtain ⟨root, pivot, hpin⟩ := d.retained_pivot_exists ⟨0, by omega⟩
  have hdeg l : 2 ≤ (d.family.words l).length := by rw [d.length]; omega
  have hfin (i : I) : wickJoinedNormAt ((R y).term i) κ b s < ⊤ := by
    have he' : Summable (e i) := by
      apply Summable.of_nonneg_of_le (he i) _ (heS i)
      intro n
      have hnn : 1 ≤ ((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2) :=
        one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (n + 2)))
      exact le_mul_of_one_le_left (he i n) hnn
    exact (item4_finiteJoined_of_degreeEnvelope (K i y) κ b s hs.le (e i) (he i) he' (hK y hy i)).trans_lt
      ENNReal.ofReal_lt_top
  let A' l := F (ch l) (d.degree l) (d.color l) (u l)
    (fun v => o.2.1 ((d.family.words l).get (Fin.cast (d.length l).symm v)))
  refine D.item4_sineBirth_pretrim_le_of_retainedLabel (H y) (R y) hκ hb hr hη S T hsS hsT hfin
    (hLine y hy) (hDir y hy) d.family hm' hdeg root pivot hpin d.mask ch u o (ζ y) ζmin
    hζmin (hζ y hy) A' ?_
  intro l
  let word := fun v => o.2.1 ((d.family.words l).get v)
  let a := fun v => word (Fin.cast (d.length l).symm v)
  have heq : (fun v => a (Fin.cast (d.length l) v)) = word := by
    funext v
    simp [a]
  have hmask : d.mask l word ↔ jetKernelOneStepWordColorMask (d.color l) a := by
    rw [← d.mask_original, heq]
  have hslice {v w : ℕ} (h : v = w) (a : Fin w → JetLeg) :
      D.sineInputChargedSlice (H y) (R y) (ch l) (u l) κ s radius (fun j => a (Fin.cast h j)) =
        D.sineInputChargedSlice (H y) (R y) (ch l) (u l) κ s radius a := by
    subst w
    rfl
  have h := hFL y hy (ch l) (d.degree l) (d.color l) (u l) a
  rw [← hslice (d.length l) a, heq, ← hmask] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
