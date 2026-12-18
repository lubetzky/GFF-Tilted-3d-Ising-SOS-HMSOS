-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneInputTupleDegreeBudget
import all TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant
import all TiltedIsing.Impl.RG.FiniteWindowActivityFibre
import all TiltedIsing.Impl.Reference.SelectedOrdinarySubsetPlane
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetWeights
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Route B plane activity through a fixed source order -/

@[expose] public section

open Classical MeasureTheory Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

noncomputable section

/-- The plane input activity over the field-bearing source subwords
used up to order `M`. Field directions keep their degree prices. -/
def boundedSourceInputActivity (M : ℕ) (κ A δ : ℝ) (j : ℕ)
    (v : SelectedPlaneWords) (p : PlaneInputIndex) : ℝ≥0∞ :=
  let ⟨f,m,β,c⟩ := p
  let R := ((2 : ℝ)^j)⁻¹
  let K := ∑ i, (selectedPlaneDirections (β i)).length
  if Even f ∧ 0 < f ∧ m ≤ M then
    ENNReal.ofReal ((A * Real.sqrt R)^f * R^(K+m) / R^2 * δ^m / m.factorial) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(v f m β c).variation
  else 0

variable {n m : ℕ} {out : Fin n → SelectedPlaneLeg}

private theorem boundedSourceShapePayment (M : ℕ) (B κ A δ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (col : Fin m → Fin 3) (hm : m ≤ M) (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ)
    (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (d : SelectedPlaneShape (m := m) out) (N : ℕ)
    (hn : N ≤ n.factorial * 2^(∑ i, d.fields i) * m.factorial) :
    (N : ℝ≥0∞) * shapeMajorant B κ j v col d ≤
      ENNReal.ofReal (rowConstant ((2^j : ℝ)⁻¹) δ n m
        (ordinaryJetOrder (selectedPlaneDirections ∘ out))) * ENNReal.ofReal B ^ d.r *
      ∏ i, boundedSourceInputActivity M κ A δ j v (inputTuple col d.r ⟨d,rfl⟩ i) := by
  rcases isEmpty_or_nonempty (histories d) with h|hne
  · simp [shapeMajorant]
  have hq : d.r ≤ d.q := by
    let H : histories d := Classical.choice hne
    have ht : H.1.val.toList.length = d.r :=
      wickSpanningTrees_toList_length H.1.val H.1.property
    exact ht.symm.le.trans (contractionHistory_le H.2.val)
  have hh : Nat.card (histories d) ≤ (d.r+1).factorial * 4^(∑ i, d.fields i) := by
    rcases Nat.eq_zero_or_pos d.r with hr|hr
    · have hu {s q : ℕ} (b w : Fin q → Fin s) (hs : s = 1) :
          Nat.card (JetKernelOneStepWickHistories b w) ≤ 1 := by
        subst s
        exact (jetKernelOneStep_wick_histories_card_le b w).trans (assignedWickTrees_card_le_one _)
      exact (hu (selectedPlaneOccurrenceFamily d).blackVertex
        (selectedPlaneOccurrenceFamily d).whiteVertex (by omega)).trans
          (Nat.one_le_iff_ne_zero.mpr (by positivity))
    · exact selectedPlaneShape_history_card_le_degreeReserve_of_pos d hr
  let R := ((2:ℝ)^j)⁻¹
  let G : ℝ := 384 / Real.pi^2
  let L := ordinaryJetOrder (selectedPlaneDirections ∘ out)
  let dirs := fun i l => selectedPlaneDirections (d.legs i l)
  let k := fun i => ordinaryJetOrder (dirs i)
  let K := (∑ i, (dirs (d.pick (.inl i)).1 (d.pick (.inl i)).2).length) +
    ∑ i, (dirs (d.pick (.inr (.inl i))).1 (d.pick (.inr (.inl i))).2).length
  have hk : K + L = ∑ i, k i := by
    have ho : (fun i => dirs (d.pick (.inr (.inr i))).1 (d.pick (.inr (.inr i))).2) =
        selectedPlaneDirections ∘ out := by
      funext i
      exact congrArg selectedPlaneDirections (d.output i)
    have ho' := (ordinaryJetOrder_eq_retained_add_contracted d.pick dirs).symm
    rw [ho, ← Nat.add_assoc] at ho'
    exact ho'
  have hs : m = ∑ i, d.sources i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr d.sourceSlots
  have hf : 2*d.q+n = ∑ i, d.fields i := by
    simpa only [two_mul, add_assoc, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      using Fintype.card_congr d.pick
  have hR : 0 < R := by unfold R; positivity
  have hg : 1 ≤ G := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  let c (i) := (A * Real.sqrt R)^(d.fields i) * R^(k i + d.sources i) / R^2 *
    δ^(d.sources i) / (d.sources i).factorial
  let w (i) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
    ∂(selectedPlaneVertexInput d v col i).variation
  have ei (i) : boundedSourceInputActivity M κ A δ j v (inputTuple col d.r ⟨d,rfl⟩ i) =
      ENNReal.ofReal (c i) * w i := by
    have hsi : d.sources i ≤ M := (Finset.single_le_sum (fun l _ => Nat.zero_le (d.sources l))
      (Finset.mem_univ i)).trans (hs.symm.le.trans hm)
    change (if Even (d.fields i) ∧ 0 < d.fields i ∧ d.sources i ≤ M then
      ENNReal.ofReal (c i) * w i else 0) = _
    exact if_pos ⟨d.fields_even i, d.fields_positive i, hsi⟩
  let t := (B/R)^d.r * (G*R)^(d.q-d.r) * (2*R)^K
  let z := (((d.r+1).factorial : ℝ) * n.factorial)⁻¹
  let C := rowConstant R δ n m L
  have hz : ‖selectedPlaneOccurrenceFactor d‖ₑ = ENNReal.ofReal z := by
    rw [← ofReal_norm, selectedPlaneOccurrenceFactor, norm_inv, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast]
  have hc : 0 ≤ C := by unfold C rowConstant; positivity
  have hnz : 0 ≤ z := by unfold z; positivity
  have ht : (N : ℝ) * Nat.card (histories d) * z * t ≤ C * B^d.r * ∏ i, c i :=
    scalarPayment d.fields k d.sources R δ A B G hR hd ha hB hg hA hs hf hq hk
      (selectedPlaneShape_fastDirectionDegree_le_twoFields d) hn hh
  have h := ENNReal.ofReal_le_ofReal ht
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ) * Nat.card (histories d) * z),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ) * Nat.card (histories d)),
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ C * B^d.r),
    ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hB,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold c; positivity)] at h
  simp_rw [ei]
  rw [Finset.prod_mul_distrib]
  change (N:ℝ≥0∞) * (↑(Nat.card (histories d)) *
    ((∏ i, w i) * (‖selectedPlaneOccurrenceFactor d‖ₑ * ENNReal.ofReal t))) ≤ _
  rw [hz, ← mul_assoc (ENNReal.ofReal (rowConstant _ _ _ _ _) * _)]
  refine le_trans ?_ (mul_le_mul' h (le_refl (∏ i, w i)))
  exact le_of_eq (by ac_rfl)

/-- A field-price reserve pays for each retained field before the
output labels and degrees are summed. -/
theorem boundedSourceInputTuple_fibre_le_with_retainedPrice
    (M : ℕ) (B κ A δ t : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ M)
    (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ) (ht : 1 ≤ t)
    (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A) (r : ℕ) (p : Fin (r+1) → PlaneInputIndex) :
    ENNReal.ofReal t ^ n * (∑' d : (inputTuple (out := out) col r) ⁻¹' {p},
      shapeMajorant B κ j v col d.val.val) ≤
    let R := ((2 : ℝ)^j)⁻¹
    ENNReal.ofReal ((m.factorial : ℝ)^2 * R^2 /
      ((Real.sqrt R)^n * R^(ordinaryJetOrder (selectedPlaneDirections ∘ out)) * R^m * δ^m)) *
      ENNReal.ofReal B ^ r * ∏ i, boundedSourceInputActivity M κ (t*A) δ j v (p i) := by
  change _ ≤ ENNReal.ofReal (rowConstant ((2^j : ℝ)⁻¹) δ n m
    (ordinaryJetOrder (selectedPlaneDirections ∘ out))) * ENNReal.ofReal B ^ r * _
  let X := (inputTuple (out := out) col r) ⁻¹' {p}
  let mass (x : X) := shapeMajorant B κ j v col x.val.val
  obtain ⟨hX,hN⟩ := fibreSize (out := out) col r p
  let _ := Fintype.ofFinite X
  rcases isEmpty_or_nonempty X with h|h
  · simp
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ mass Finset.univ_nonempty
  rw [tsum_fintype]
  refine (mul_le_mul' le_rfl (Finset.sum_le_card_nsmul _ mass (mass x) hx)).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rcases x with ⟨⟨d,rfl⟩,hp⟩
  change inputTuple (out := out) col d.r ⟨d,rfl⟩ = p at hp
  subst p
  let e (a : ℝ) (i : Fin (d.r+1)) :=
    boundedSourceInputActivity M κ a δ j v (inputTuple col d.r ⟨d,rfl⟩ i)
  have he (i : Fin (d.r+1)) :
      e (t*A) i = ENNReal.ofReal t ^ d.fields i * e A i := by
    unfold e boundedSourceInputActivity
    dsimp only [inputTuple, Fin.cast_eq_self]
    split
    · rw [← mul_assoc, ← ENNReal.ofReal_pow (zero_le_one.trans ht),
        ← ENNReal.ofReal_mul (by positivity [zero_le_one.trans ht])]
      congr 2
      rw [mul_assoc t, mul_pow]
      ring
    · simp
  have hf : 2*d.q+n = ∑ i, d.fields i := by
    simpa only [two_mul, add_assoc, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      using Fintype.card_congr d.pick
  have ht' : 1 ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.mpr ht
  change _ ≤ _ * ∏ i, e (t*A) i
  simp_rw [he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow := pow_le_pow_right₀ ht' (show n ≤ ∑ i, d.fields i by rw [← hf]; omega)
  refine (mul_le_mul' hpow
    (boundedSourceShapePayment M B κ A δ j v col hm hB ha hd hA d _ hN)).trans_eq ?_
  ac_rfl

theorem boundedSourceInputTuple_fibre_le (M : ℕ) (B κ A δ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ M)
    (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ) (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℕ) (p : Fin (r+1) → PlaneInputIndex),
      (∑' d : (inputTuple (out := out) col r) ⁻¹' {p},
        shapeMajorant B κ j v col d.val.val) ≤
      C * ENNReal.ofReal B ^ r * ∏ i, boundedSourceInputActivity M κ A δ j v (p i) := by
  refine ⟨ENNReal.ofReal (rowConstant ((2^j : ℝ)⁻¹) δ n m
    (ordinaryJetOrder (selectedPlaneDirections ∘ out))), ENNReal.ofReal_lt_top, ?_⟩
  intro r p
  simpa only [rowConstant, ENNReal.ofReal_one, one_pow, one_mul] using
    boundedSourceInputTuple_fibre_le_with_retainedPrice M B κ A δ 1 j v out col
    hm hB ha hd le_rfl hA r p

/-- A common source radius makes the bounded-order activity summable
and small when the ordinary sector fits the same reserve. -/
theorem boundedSourceActivity_of_doubleRadius_from_slices
    (M : ℕ) (B κ A : ℝ) (j : ℕ) (v : SelectedPlaneWords) (hB : 0 ≤ B)
    (U : ℕ → ℝ) (hu : ∀ m, 0 ≤ U m) (hs : B * (2 * U 0) < 1)
    (h : ∀ f m : ℕ, m ≤ M →
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        boundedSourceInputActivity M κ (2*A) 1 j v ⟨f,m,z⟩) ≤ ENNReal.ofReal (U m)) :
    ∃ δ : ℝ, 0 < δ ∧
      let E := ∑' p, boundedSourceInputActivity M κ A δ j v p
      E < ⊤ ∧ ENNReal.ofReal B * E < 1 := by
  let L (x : ℝ) := ∑ m ∈ Finset.range (M + 1), x^m * U m
  have hc : Continuous (fun x : ℝ => B * (2 * L x)) := by
    unfold L
    fun_prop
  have h0 : B * (2 * L 0) < 1 := by
    have hL₀ : L 0 = U 0 := by
      unfold L
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm
        simp [zero_pow hm]
      · simp
    rw [hL₀]
    exact hs
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, B * (2 * L x) < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0)
  obtain ⟨δ,hδ,hd⟩ := (he.and he').exists
  refine ⟨δ,hδ,?_⟩
  let e := boundedSourceInputActivity M κ A δ j v
  let e' := boundedSourceInputActivity M κ (2*A) 1 j v
  have sc (f m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      e ⟨f,m,z⟩ = (2⁻¹ : ℝ≥0∞)^f * ENNReal.ofReal (δ^m) * e' ⟨f,m,z⟩ := by
    unfold e e' boundedSourceInputActivity
    dsimp only
    split
    · have ht : (2⁻¹ : ℝ≥0∞)^f = ENNReal.ofReal ((2⁻¹ : ℝ)^f) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      rw [ht, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_assoc (2 : ℝ) A, mul_pow 2, one_pow, inv_pow]
      field_simp
      rw [mul_assoc _ ((1/2 : ℝ)^f) (2^f), ← mul_pow (1/2 : ℝ) 2 f,
        show (1/2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
    · simp
  have sl (f : ℕ) :
      (∑' m : ℕ, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), e ⟨f,m,z⟩)
        ≤ (2⁻¹ : ℝ≥0∞)^f * ENNReal.ofReal (L δ) := by
    rw [tsum_eq_sum (s := Finset.range (M + 1)) (fun m hm => by
      have hm' : ¬m ≤ M := fun h => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [e, boundedSourceInputActivity, hm'])]
    unfold L
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (pow_nonneg hδ.le _) (hu m)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    simp_rw [sc]
    rw [ENNReal.tsum_mul_left]
    rw [ENNReal.ofReal_mul (pow_nonneg hδ.le m), ← mul_assoc]
    exact mul_le_mul' le_rfl (h f m (by simp at hm; omega))
  have bound : (∑' p, e p) ≤ ENNReal.ofReal (2 * L δ) := by
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum sl).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨bound.trans_lt ENNReal.ofReal_lt_top, (mul_le_mul' le_rfl bound).trans_lt ?_⟩
  rw [← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_lt_one.mpr hd

/-- The bounded-order activity yields a summable occurrence majorant for
every output source length through the same cutoff. -/
theorem boundedSourceGeometric_of_sliceActivity
    (M : ℕ) (B κ A : ℝ) (j : ℕ) (v : SelectedPlaneWords) (hB : 0 ≤ B)
    (hA : 0 < A) (hA' : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (U : ℕ → ℝ) (hu : ∀ m, 0 ≤ U m) (hs : B * (2 * U 0) < 1)
    (h : ∀ f m : ℕ, m ≤ M →
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        boundedSourceInputActivity M κ (2*A) 1 j v ⟨f,m,z⟩) ≤ ENNReal.ofReal (U m))
    {n m : ℕ} (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ M) :
    ∃ C t : ℝ≥0∞, C < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
      (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
        shapeMajorant B κ j v col d.val) ≤ C * t^r := by
  obtain ⟨δ,hδ,he,ht⟩ := boundedSourceActivity_of_doubleRadius_from_slices M B κ A j v hB U hu hs h
  obtain ⟨C,hC,hf⟩ := boundedSourceInputTuple_fibre_le M B κ A δ j v out col hm hB hA hδ hA'
  let e := boundedSourceInputActivity M κ A δ j v
  refine ⟨C * ∑' p, e p, ENNReal.ofReal B * ∑' p, e p, ENNReal.mul_lt_top hC he, ht, ?_⟩
  intro r
  rw [← ENNReal.tsum_fiberwise _ (inputTuple (out := out) col r)]
  refine (ENNReal.tsum_le_tsum (hf r)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, tsum_inputProduct_eq_prod_tsum (fun _ : Fin (r+1) => e),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_pow]
  ac_rfl

/-- The sum over all shapes retains the outgoing field-price reserve
and the source factorial at the requested order. -/
theorem boundedSourceShapeMass_mul_price_le
    (M : ℕ) (B κ A δ t : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ) (ht : 1 ≤ t)
    (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ M) :
    let R := ((2 : ℝ)^j)⁻¹
    let E := ∑' p, boundedSourceInputActivity M κ (t*A) δ j v p
    ENNReal.ofReal ((t * Real.sqrt R)^n * R^(ordinaryJetOrder
      (selectedPlaneDirections ∘ out) + m) / R^2 / m.factorial) *
      (∑' d : SelectedPlaneShape (m := m) out, shapeMajorant B κ j v col d) ≤
      ENNReal.ofReal ((m.factorial : ℝ) / δ^m) *
        E * (∑' r : ℕ, (ENNReal.ofReal B * E)^r) := by
  intro R E
  let L := ordinaryJetOrder (selectedPlaneDirections ∘ out)
  let Q := (Real.sqrt R)^n * R^(L+m) / R^2 / m.factorial
  have hR : 0 < R := by unfold R; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hPrice : ENNReal.ofReal ((t * Real.sqrt R)^n * R^(L+m) / R^2 / m.factorial) =
      ENNReal.ofReal Q * ENNReal.ofReal t ^ n := by
    rw [← ENNReal.ofReal_pow ht₀, ← ENNReal.ofReal_mul hQ, mul_pow]
    congr 1
    unfold Q
    ring
  have hCancel : ENNReal.ofReal Q * ENNReal.ofReal (rowConstant R δ n m L) =
      ENNReal.ofReal ((m.factorial : ℝ) / δ^m) := by
    rw [← ENNReal.ofReal_mul hQ]
    congr 1
    unfold Q rowConstant
    rw [pow_add R]
    field_simp
  let e := boundedSourceInputActivity M κ (t*A) δ j v
  let F := fun d : SelectedPlaneShape (m := m) out => shapeMajorant B κ j v col d
  change _ * (∑' d, F d) ≤ _
  rw [hPrice, ← ENNReal.tsum_fiberwise F (fun d => d.r), mul_assoc, ← ENNReal.tsum_mul_left]
  have H (r : ℕ) : ENNReal.ofReal t ^ n * (∑' d : {d // d.r = r}, F d.val) ≤
      ENNReal.ofReal (rowConstant R δ n m L) * E * (ENNReal.ofReal B * E)^r := by
    rw [← ENNReal.tsum_fiberwise _ (inputTuple (out := out) col r), ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun p =>
      boundedSourceInputTuple_fibre_le_with_retainedPrice M B κ A δ t j v out col
        hm hB ha hd ht hA r p).trans_eq ?_
    rw [ENNReal.tsum_mul_left, tsum_inputProduct_eq_prod_tsum (fun _ : Fin (r+1) => e),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change ENNReal.ofReal (rowConstant R δ n m L) * ENNReal.ofReal B ^ r * E ^ (r+1) = _
    rw [pow_succ, mul_pow]
    ac_rfl
  refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum H)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← mul_assoc, hCancel]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
