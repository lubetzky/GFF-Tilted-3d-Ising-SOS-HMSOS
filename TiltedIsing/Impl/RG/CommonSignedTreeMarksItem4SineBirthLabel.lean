-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPretrim

/-! # Signed sine covariance births at the moving pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem markedCoefficient_eq_zero_of_input_zero
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (hzero : ∀ x : Fin (q + q + (n + 1)) → Pt,
      jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i)) = 0) :
    wickSineMarkedCompleteCoefficient d h g dg s o mask K α = 0 := by
  funext x
  unfold wickSineMarkedCompleteCoefficient
  calc
    _ = ∑' _ : Fin (q + q) → JetLeg × Pt, (0 : ℂ) := by
      apply tsum_congr
      intro u
      let z := jetKernelOneStepOccurrences u (α ∘ Fin.natAdd (q + q)) x.val
      change (if (fun i => (z i).1) = α then wickSineMarkedCompleteRow d h g dg s o mask K z else 0) = 0
      split_ifs with hz
      · have he : z = fun i => (α i, (z i).2) :=
          funext fun i => Prod.ext (congrFun hz i) rfl
        have hprod := hzero (fun i => (z i).2)
        rw [← he] at hprod
        rw [wickSineMarkedCompleteRow, hprod, zero_mul]
      · rfl
    _ = _ := by simp

/-- At an actual component tuple the child factors are disjoint masked
slices. A vanishing complete label discharges every marked coefficient;
otherwise the actual slope leaves justify the signed displacement sum. -/
theorem KernelChart.item4_sineComponent_markedIncomingMass_le_of_pairing [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F g.value l m a b) ∧
          (∑' x, F g.value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
        ∀ {r q n : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (α : Fin (q + q + (n + 1)) → JetLeg),
        let K i := D.sineInputComponent H R (a i) (u i)
        let active i := (D.sineInputSlopeComponent H R (a i) (u i)).isSome
        let word i := fun k => α ((d.words i).get k)
        let N i := if mask i (word i) then D.sineComponentLabelBudget H R (a i) (u i) κ s (word i) else 0
        let B := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
          (∏ i, if active i then radius else 1) * ∏ i, N i
        let coef o := wickSineMarkedCompleteCoefficient d h g dg s o mask K α
        (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ q) *
          wickSineCompleteRetainedMass κ s (coef o)) ≤ ENNReal.ofReal B := by
  intro κ hκ D j H R g dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hline hdline
    r q n _ d hdeg h root pivot hpin mask a u α K active word N B coef
  let A (x : Fin (q + q + (n + 1)) → Pt) :=
    jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i))
  by_cases hzero : ∀ x, A x = 0
  · have hc o : coef o = 0 :=
      markedCoefficient_eq_zero_of_input_zero d h _ _ s o mask K α hzero
    simp [hc, wickSineCompleteRetainedMass]
  · have hmask (i : Fin (r + 1)) : mask i (word i) := by
      by_contra hi
      apply hzero
      intro x
      unfold A jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right hi
    obtain ⟨L, hL⟩ := (D.sineLeaves_or_zero_of_componentLabels H R d h mask a u s α).resolve_left hzero
    have hactive i : (L i).elim 1 (fun _ => radius) = if active i then radius else 1 := by
      have he := congrArg Option.isSome (hL i).1
      rw [← show (L i).isSome = active i by simpa only [Option.isSome_map, active] using he]
      cases L i <;> rfl
    have hfin i : (K i).FiniteAt κ b s :=
      D.sineInputComponent_finiteAt_of_joined H R κ b s hκ S.scale_pos hR (a i) (u i)
    have hchild i := D.sineComponentLabelBudget_centered_of_joined H R κ b s hb S.scale_pos hR
      d mask i a u (pivot i) (hdeg i) (L i) α (hL i).1
      (fun leaf he => ((hL i).2 leaf he).2.1)
    have hmass := wickSineMarkedCompleteCoefficient_incomingMass_le_of_rows D.shell (j + 1) hκ S T
      hS hT hr hη d h root pivot hpin mask K L α q le_rfl N hb hfin hdeg (fun i leaf he => ((hL i).2 leaf he).1)
      (fun i leaf he => ((hL i).2 leaf he).2.1)
      (fun _ _ => hline _ _ _ _) (fun _ _ => hdline _ _ _ _)
      (fun i => (hchild i).1) (fun i => by
        unfold N
        rw [ite_eq_left (hmask i)]
        exact (hchild i).2) hs
    simpa only [hactive] using hmass

/-- Keep the component tuple, complete label and marked covariance
occurrence fixed while summing signed displacements. A common charged
child-label profile can be substituted at this stage. -/
theorem KernelChart.item4_sineBirth_pretrim_le_of_chargedLabel [JetSamplingKernel]
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {g dg : JetKernelOneStepPairingData D.p} {κ b c₁ cΓ radius η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hr : 0 < radius) (hη : 0 < η) :
    let s := infraredScale D.shell (j + 1)
    ∀ (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
      (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
    S.HasDisplacementBound radius → T.HasDisplacementBound radius →
    (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
    let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
      ‖sineWickCovariance G a b (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
    (∀ l m a b, Summable (F g.value l m a b) ∧ (∑' x, F g.value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
    (∀ l m a b, Summable (F dg.value l m a b) ∧ (∑' x, F dg.value l m a b x) ≤ (η * c₁ / s) * f l a * f m b) →
    ∀ {r q n : ℕ} [Nontrivial (Fin (r + 1))] (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
      (hn : 1 ≤ n) (hdeg : ∀ i, 2 ≤ (d.words i).length)
      (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
      (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
      (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
      (ch : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
      (u : (i : Fin (r + 1)) → sineAddressComponents (ch i))
      (i : WickMarkedRootIndex d) (ζ ζmin : ℂ) (hζmin : ζmin ≠ 0) (hζ : ‖ζmin‖ ≤ ‖ζ‖)
      (A : Fin (r + 1) → ℝ),
    let K l := D.sineInputComponent H R (ch l) (u l)
    let word l := fun v => i.2.1 ((d.words l).get v)
    (∀ l, (if mask l (word l) then D.sineInputChargedSlice H R (ch l) (u l) κ s radius (word l) else 0) ≤ A l) →
    let W := b ^ (n + 1) * (s / 2) ^ ((n + 1 : ℝ) / 2 - 2) * ‖ζmin⁻¹ ^ ((n + 1) / 2)‖ *
      ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d‖ / ((n + 1).factorial : ℝ))
    let B := (5 / 4 : ℝ) ^ q * (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r))
    (wickJoinedReweight (wickMarkedRoot g dg s ζ d mask K i) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal ((W * B) * ∏ l, A l) := by
  intro s S T hS hT hR F f hLine hDir r q n _ d hn hdeg root pivot hpin mask ch u i ζ ζmin hζmin hζ A K word hA W B
  obtain ⟨h, α, o⟩ := i
  let P m := wickSineCompleteRetainedMass κ s (wickSineMarkedCompleteCoefficient d h g dg s m mask K α)
  let E := ENNReal.ofReal ((4 / 5 : ℝ) ^ q)
  let L l := if mask l (word l) then D.sineInputChargedSlice H R (ch l) (u l) κ s radius (word l) else 0
  let C := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r)
  have hL l : 0 ≤ L l := by
    dsimp only [L]
    split_ifs
    · exact D.sineInputChargedSlice_nonneg H R (ch l) (u l) κ s radius hr.le _
    · exact le_rfl
  have hA₀ l : 0 ≤ A l := (hL l).trans (hA l)
  have hC : 0 ≤ C := by dsimp only [C]; positivity [S.scale_pos, S.line_pos, S.gram_pos]
  have hsum : (∑ m, E * P m) ≤ ENNReal.ofReal (C * ∏ l, L l) := by
    refine (KernelChart.item4_sineComponent_markedIncomingMass_le_of_pairing hκ D H R g S T hS hT hr hη rfl
      hb hR hLine hDir d hdeg h root pivot hpin mask ch u α).trans_eq ?_
    congr 1
    have hmul l :
        (if mask l (word l) then D.sineInputChargedSlice H R (ch l) (u l) κ s radius (word l) else 0) =
          (if (D.sineInputSlopeComponent H R (ch l) (u l)).isSome then radius else 1) *
            (if mask l (word l) then D.sineComponentLabelBudget H R (ch l) (u l) κ s (word l) else 0) := by
      simp only [KernelChart.sineInputChargedSlice, mul_ite, mul_zero]
    simp only [L, hmul, Finset.prod_mul_distrib, mul_assoc, C]
    rfl
  have hP : E * P o ≤ ENNReal.ofReal (C * ∏ l, A l) := by
    refine (Finset.single_le_sum (s := Finset.univ) (f := fun m => E * P m)
      (fun _ _ => bot_le) (Finset.mem_univ o)).trans (hsum.trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun l _ => hL l) (fun l _ => hA l)) hC)
  have hE : 0 < (4 / 5 : ℝ) ^ q := by positivity
  have hInv : E⁻¹ = ENNReal.ofReal ((5 / 4 : ℝ) ^ q) := by
    dsimp only [E]
    rw [← ENNReal.ofReal_inv_of_pos hE, ← inv_pow]
    norm_num
  have hP' := mul_le_mul_right hP E⁻¹
  rw [← mul_assoc E⁻¹, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hE)
    ENNReal.ofReal_ne_top, one_mul, hInv, ← ENNReal.ofReal_mul (by positivity)] at hP'
  have hPb : P o ≤ ENNReal.ofReal (B * ∏ l, A l) := by simpa only [B, C, mul_assoc] using hP'
  let W₀ := b ^ (n + 1) * (s / 2) ^ ((n + 1 : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ ((n + 1) / 2)‖ *
    ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d‖ / ((n + 1).factorial : ℝ))
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity [S.scale_pos]
  have hW : W₀ ≤ W := by
    have hpow : ‖ζ⁻¹ ^ ((n + 1) / 2)‖ ≤ ‖ζmin⁻¹ ^ ((n + 1) / 2)‖ := by
      simp only [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (norm_pos_iff.mpr hζmin) hζ) _
    dsimp only [W, W₀]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left hpow (by positivity [S.scale_pos])
  have hHalf : (1 / 2 : ℝ) ^ jetWordOrder (α ∘ Fin.natAdd (q + q)) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  refine (wickMarkedRoot_joinedPretrim_le hn d g dg κ b s hb.le S.scale_pos ζ mask K ⟨h, α, o⟩).trans ?_
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right hW₀ hHalf).trans hW)) hPb).trans_eq ?_
  rw [← ENNReal.ofReal_mul (hW₀.trans hW)]
  congr 1
  ring

/-- Use the canonical nonconstant retained length without changing
the selected complete word. -/
theorem KernelChart.item4_sineBirth_pretrim_le_of_retainedLabel [JetSamplingKernel]
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {g dg : JetKernelOneStepPairingData D.p} {κ b c₁ cΓ radius η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hr : 0 < radius) (hη : 0 < η) :
    let s := infraredScale D.shell (j + 1)
    ∀ (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
      (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
    S.HasDisplacementBound radius → T.HasDisplacementBound radius →
    (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
    let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
      ‖sineWickCovariance G a b (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
    (∀ l m a b, Summable (F g.value l m a b) ∧ (∑' x, F g.value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
    (∀ l m a b, Summable (F dg.value l m a b) ∧ (∑' x, F dg.value l m a b x) ≤ (η * c₁ / s) * f l a * f m b) →
    ∀ {r q m : ℕ} [Nontrivial (Fin (r + 1))] (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
      (hm : 2 ≤ m) (hdeg : ∀ i, 2 ≤ (d.words i).length)
      (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
      (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (⟨0, by omega⟩ : Fin m))
      (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
      (ch : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
      (u : (i : Fin (r + 1)) → sineAddressComponents (ch i))
      (i : WickMarkedRootIndex d) (ζ ζmin : ℂ) (hζmin : ζmin ≠ 0) (hζ : ‖ζmin‖ ≤ ‖ζ‖)
      (A : Fin (r + 1) → ℝ),
    let K l := D.sineInputComponent H R (ch l) (u l)
    let word l := fun v => i.2.1 ((d.words l).get v)
    (∀ l, (if mask l (word l) then D.sineInputChargedSlice H R (ch l) (u l) κ s radius (word l) else 0) ≤ A l) →
    let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζmin⁻¹ ^ (m / 2)‖ *
      ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d‖ / (m.factorial : ℝ))
    let B := (5 / 4 : ℝ) ^ q * (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r))
    (wickJoinedReweight (wickMarkedRoot g dg s ζ d mask K i) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal ((W * B) * ∏ l, A l) := by
  intro s S T hS hT hR F f hLine hDir r q m _ d hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro hdeg root pivot hpin mask ch u i ζ ζmin hζmin hζ A K word hA W B
  simpa only [W, B, K, s, Nat.cast_add, Nat.cast_one] using D.item4_sineBirth_pretrim_le_of_chargedLabel H R
    hκ hb hr hη S T hS hT hR hLine hDir d (by omega) hdeg root pivot hpin mask ch u i ζ ζmin hζmin hζ A hA

end TiltedIsing.Impl.RG.Packet3
