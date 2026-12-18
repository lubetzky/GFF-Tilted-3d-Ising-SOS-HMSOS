-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.SelectedPlaneInputTupleDegreeBudget
import all TiltedIsing.Impl.Reference.SelectedOrdinarySubsetPlane
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetWeights
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

@[expose] public section
open Classical MeasureTheory Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
noncomputable section

theorem preparedActivity_of_doubleRadius (D : AdaptedInfraredCutoffData)
    (g κ A B : ℝ) (V : State) (j : ℕ) (hB : 0 ≤ B)
    (U : ℕ → ℝ) (hu : ∀ m, 0 ≤ U m) (hs : B * (2 * U 0) < 1)
    (h : ∀ f m : ℕ, m ≤ 2 →
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        inputActivity κ (2*A) 1 j (prepared D g j (V j)) ⟨f,m,z⟩) ≤
          ENNReal.ofReal (U m)) :
    ∃ δ : ℝ, 0 < δ ∧
      let E := ∑' p, inputActivity κ A δ j (prepared D g j (V j)) p
      E < ⊤ ∧ ENNReal.ofReal B * E < 1 := by
  let v := prepared D g j (V j)
  let L (x : ℝ) := ∑ m ∈ Finset.range 3, x^m * U m
  have hc : Continuous (fun x : ℝ => B * (2 * L x)) := by
    unfold L
    fun_prop
  have h0 : B * (2 * L 0) < 1 := by
    simpa [L, Finset.sum_range_succ] using hs
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, B * (2 * L x) < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0)
  obtain ⟨δ,hδ,hd⟩ := (he.and he').exists
  refine ⟨δ,hδ,?_⟩
  let e := inputActivity κ A δ j v
  let e' := inputActivity κ (2*A) 1 j v
  have sc (f m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      e ⟨f,m,z⟩ = (2⁻¹ : ℝ≥0∞)^f * ENNReal.ofReal (δ^m) * e' ⟨f,m,z⟩ := by
    unfold e e' inputActivity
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
    rw [tsum_eq_sum (s := Finset.range 3) (fun m hm => by
      have hm' : ¬m ≤ 2 := by simp at hm; omega
      simp [e, inputActivity, hm'])]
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

variable {n m : ℕ} {out : Fin n → SelectedPlaneLeg}

private theorem pick_of_retained {X : Type} {q N : ℕ} (a : X ≃ Fin N) (c : X → Bool)
    (u v : Fin q ⊕ (Fin q ⊕ Fin n) ≃ X)
    (bu : ∀ i, c (u (.inl i)) = true) (wu : ∀ i, c (u (.inr (.inl i))) = false)
    (bv : ∀ i, c (v (.inl i)) = true) (wv : ∀ i, c (v (.inr (.inl i))) = false)
    (ou : StrictMono fun i => a (u (.inl i)))
    (pu : StrictMono fun i => a (u (.inr (.inl i))))
    (ov : StrictMono fun i => a (v (.inl i)))
    (pv : StrictMono fun i => a (v (.inr (.inl i))))
    (e : ∀ k, u (.inr (.inr k)) = v (.inr (.inr k))) : u = v := by
  have aux (x y : Fin q ⊕ (Fin q ⊕ Fin n) ≃ X)
      (b : ∀ i, c (x (.inl i)) = true) (w : ∀ i, c (x (.inr (.inl i))) = false)
      (b' : ∀ i, c (y (.inl i)) = true) (w' : ∀ i, c (y (.inr (.inl i))) = false)
      (t : ∀ k, x (.inr (.inr k)) = y (.inr (.inr k))) :
      Set.range (fun i => a (x (.inl i))) ⊆ Set.range (fun i => a (y (.inl i))) ∧
      Set.range (fun i => a (x (.inr (.inl i)))) ⊆ Set.range (fun i => a (y (.inr (.inl i)))) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      obtain ⟨k|k|k,hk⟩ := y.surjective (x (.inl i))
      · exact ⟨k,congrArg a hk⟩
      · have := w' k
        rw [hk,b] at this
        contradiction
      · rw [← t] at hk
        cases x.injective hk
    · rintro _ ⟨i,rfl⟩
      obtain ⟨k|k|k,hk⟩ := y.surjective (x (.inr (.inl i)))
      · have := b' k
        rw [hk,w] at this
        contradiction
      · exact ⟨k,congrArg a hk⟩
      · rw [← t] at hk
        cases x.injective hk
  have h := aux u v bu wu bv wv e
  have g := aux v u bv wv bu wu (fun k => (e k).symm)
  have l := (ou.range_inj_of_wellFoundedLT ov).mp (Set.Subset.antisymm h.1 g.1)
  have r := (pu.range_inj_of_wellFoundedLT pv).mp (Set.Subset.antisymm h.2 g.2)
  apply Equiv.ext
  rintro (i|i|i)
  · exact a.injective (congrFun l i)
  · exact a.injective (congrFun r i)
  · exact e i

private def fibreCode (col : Fin m → Fin 3) (r : ℕ) (p : Fin (r+1) → PlaneInputIndex)
    (x : (inputTuple (out := out) col r) ⁻¹' {p}) :
    (Fin n ↪ Fin (∑ i, (p i).1)) × Equiv.Perm (Fin m) :=
  let d := x.val.val
  let a : (Σ i, Fin (d.fields i)) ≃ Fin (∑ i, (p i).1) :=
    Fintype.equivFinOfCardEq (by
      have h : inputTuple col r x.val = p := x.property
      rw [← h]
      rcases x with ⟨⟨d₀,rfl⟩,_⟩
      simp [d, inputTuple, Fintype.card_sigma])
  let b : (Σ i, Fin (d.sources i)) ≃ Fin m :=
    Fintype.equivFinOfCardEq ((Fintype.card_congr d.sourceSlots).symm.trans (Fintype.card_fin _))
  (⟨fun k => a (d.pick (.inr (.inr k))), fun _ _ h => by
    simpa only [Sum.inr.injEq] using d.pick.injective (a.injective h)⟩, d.sourceSlots.trans b)

private theorem fibreCode_inj (col : Fin m → Fin 3) (r : ℕ) (p : Fin (r+1) → PlaneInputIndex) :
    Function.Injective (fibreCode (out := out) col r p) := by
  rintro ⟨⟨⟨r₁,f,fe,fp,s,l,q,u,a,ao,bu,wu,ou,pu,tu⟩,hr⟩,hx⟩
         ⟨⟨⟨r₂,f',fe',fp',s',l',q',v,b,bo,bv,wv,ov,pv,tv⟩,hr'⟩,hy⟩ he
  change r₁ = r at hr
  change r₂ = r at hr'
  subst r₁ r₂
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
  have hh := hx.trans hy.symm
  have hf : f = f' := funext fun i => congrArg (fun z : PlaneInputIndex => z.1) (congrFun hh i)
  have hs : s = s' := funext fun i => congrArg (fun z : PlaneInputIndex => z.2.1) (congrFun hh i)
  subst f' s'
  have hl : l = l' := by
    funext i
    have hi := congrFun hh i
    simp only [inputTuple, Fin.cast_refl, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hi
    tauto
  subst l'
  have hq : q = q' := by
    have h := (Fintype.card_congr u).trans (Fintype.card_congr v).symm
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  subst q'
  have hab : a = b := by
    apply Equiv.ext
    intro k
    exact (Fintype.equivFinOfCardEq ((Fintype.card_congr a).symm.trans
      (Fintype.card_fin _))).injective (DFunLike.congr_fun (congrArg Prod.snd he) k)
  subst b
  have huv : u = v := by
    apply pick_of_retained (jetKernelOneStepInputEnum f) (fun z => (l z.1 z.2).1.2)
      u v bu wu bv wv ou pu ov pv
    intro k
    have hF : Fintype.card (Σ i, Fin (f i)) = ∑ i, (p i).1 := by
      rw [← hx]
      simp [inputTuple, Fintype.card_sigma]
    exact (Fintype.equivFinOfCardEq hF).injective (DFunLike.congr_fun (congrArg Prod.fst he) k)
  subst v
  rfl

private theorem fibreSize (col : Fin m → Fin 3) (r : ℕ) (p : Fin (r+1) → PlaneInputIndex) :
    let X := (inputTuple (out := out) col r) ⁻¹' {p}
    Finite X ∧ Nat.card X ≤ n.factorial * 2^(∑ i, (p i).1) * m.factorial := by
  intro X
  have hi := fibreCode_inj (out := out) col r p
  let : Finite X := Finite.of_injective _ hi
  let _ := Fintype.ofFinite X
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective _ hi).trans ?_
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))

private theorem degreePayment {G A : ℝ} {F k q r : ℕ} (hg : 1 ≤ G)
    (ha : 32 * Real.sqrt G ≤ A) (hk : k ≤ 2*F) (hq : 2*q ≤ F) :
    2^F * 4^F * G^(q-r) * 2^k ≤ A^F := by
  have hg' := zero_le_one.trans hg
  have hp : G^(q-r) ≤ (Real.sqrt G)^F := by
    have h1 : 1 ≤ Real.sqrt G := by simpa using Real.sqrt_le_sqrt hg
    calc
      _ = (Real.sqrt G)^(2*(q-r)) := by rw [pow_mul, Real.sq_sqrt hg']
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  calc
    _ ≤ 2^F * 4^F * (Real.sqrt G)^F * 2^(2*F) := by
      gcongr
      norm_num
    _ = (32 * Real.sqrt G)^F := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
      ring
    _ ≤ _ := by gcongr

private def rowConstant (R δ : ℝ) (n m L : ℕ) : ℝ :=
  (m.factorial : ℝ)^2 * R^2 / ((Real.sqrt R)^n * R^L * R^m * δ^m)

private theorem scalarPayment {r q K L H N : ℕ} (f k s : Fin (r+1) → ℕ)
    (R δ A B G : ℝ) (hR : 0 < R) (hd : 0 < δ) (ha : 0 < A) (hb : 0 ≤ B)
    (hg : 1 ≤ G) (hA : 32 * Real.sqrt G ≤ A)
    (hm : m = ∑ i, s i) (hf : 2*q+n = ∑ i, f i) (hq : r ≤ q)
    (hk : K + L = ∑ i, k i) (hK : K ≤ 2 * ∑ i, f i)
    (hn : N ≤ n.factorial * 2^(∑ i, f i) * m.factorial)
    (hh : H ≤ (r+1).factorial * 4^(∑ i, f i)) :
    (N : ℝ) * H * (((r+1).factorial : ℝ) * n.factorial)⁻¹ *
      ((B/R)^r * (G*R)^(q-r) * (2*R)^K) ≤
    rowConstant R δ n m L * B^r *
      ∏ i, (A * Real.sqrt R)^(f i) * R^(k i + s i) / R^2 * δ^(s i) / (s i).factorial := by
  let F := ∑ i, f i
  let T := (Real.sqrt R)^F * R^(∑ i, k i) / R^(2*r)
  let W (i : Fin (r+1)) := (Real.sqrt R)^(f i) * R^(k i + s i) / R^2
  have hg' := zero_le_one.trans hg
  have sc : (Real.sqrt R)^n * R^L * ((B/R)^r * (G*R)^(q-r) * (2*R)^K) =
      T * (B^r * G^(q-r) * 2^K) := by
    simpa only [one_mul, one_pow, hf, hk, T, F] using
      plane_subset_scale 1 B G R hR r q n K L hq
  have hw : R^m * T = R^2 * ∏ i, W i := plane_tuple_engineering_scale f k s R hR hm
  have hprod : (∏ i, (A * Real.sqrt R)^(f i) * R^(k i + s i) / R^2 *
        δ^(s i) / (s i).factorial) =
      A^F * (∏ i, W i) * δ^m / ∏ i, ((s i).factorial : ℝ) := by
    have h (i) : (A * Real.sqrt R)^(f i) * R^(k i + s i) / R^2 =
        A^(f i) * W i := by unfold W; rw [mul_pow]; ring
    simp_rw [h, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hm]
    rfl
  have hfac : (∏ i, ((s i).factorial : ℝ)) ≤ m.factorial := by
    rw [hm]
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum
      Finset.univ s)
  have hfac' : 0 < ∏ i, ((s i).factorial : ℝ) :=
    Finset.prod_pos fun _ _ => by positivity
  have hn' : (N : ℝ) ≤ n.factorial * (2:ℝ)^F * m.factorial := by exact_mod_cast hn
  have hh' : (H : ℝ) ≤ (r+1).factorial * (4:ℝ)^F := by exact_mod_cast hh
  have hdg : (2:ℝ)^F * 4^F * G^(q-r) * 2^K ≤ A^F :=
    degreePayment hg hA hK (by omega)
  have ht : 0 ≤ T := by unfold T; positivity
  have hw' : 0 ≤ ∏ i, W i := by unfold W; positivity
  rw [hprod]
  calc
    _ ≤ n.factorial * (2:ℝ)^F * m.factorial * ((r+1).factorial * (4:ℝ)^F) *
        (((r+1).factorial : ℝ) * n.factorial)⁻¹ *
        ((B/R)^r * (G*R)^(q-r) * (2*R)^K) := by gcongr
    _ = m.factorial * B^r * T * (2^F * 4^F * G^(q-r) * 2^K) / ((Real.sqrt R)^n * R^L) := by
      rw [eq_div_iff (by positivity)]
      calc
        _ = (m.factorial : ℝ) * (2^F * 4^F) *
            ((Real.sqrt R)^n * R^L * ((B/R)^r * (G*R)^(q-r) * (2*R)^K)) := by
              field_simp
        _ = _ := by rw [sc]; ring
    _ ≤ m.factorial * B^r * T * A^F / ((Real.sqrt R)^n * R^L) := by gcongr
    _ = rowConstant R δ n m L * B^r * (A^F * (∏ i, W i) * δ^m / m.factorial) := by
      unfold rowConstant
      field_simp
      linear_combination B^r * hw
    _ ≤ _ := by
      have hc : 0 ≤ rowConstant R δ n m L := by unfold rowConstant; positivity
      gcongr

private theorem shapePayment (B κ A δ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (col : Fin m → Fin 3) (hm : m ≤ 2) (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ)
    (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (d : SelectedPlaneShape (m := m) out) (N : ℕ)
    (hn : N ≤ n.factorial * 2^(∑ i, d.fields i) * m.factorial) :
    (N : ℝ≥0∞) * shapeMajorant B κ j v col d ≤
      ENNReal.ofReal (rowConstant ((2^j : ℝ)⁻¹) δ n m
        (ordinaryJetOrder (selectedPlaneDirections ∘ out))) * ENNReal.ofReal B ^ d.r *
      ∏ i, inputActivity κ A δ j v (inputTuple col d.r ⟨d,rfl⟩ i) := by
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
  have ei (i) : inputActivity κ A δ j v (inputTuple col d.r ⟨d,rfl⟩ i) =
      ENNReal.ofReal (c i) * w i := by
    have hsi : d.sources i ≤ 2 := (Finset.single_le_sum (fun l _ => Nat.zero_le (d.sources l))
      (Finset.mem_univ i)).trans (hs.symm.le.trans hm)
    change (if Even (d.fields i) ∧ 0 < d.fields i ∧ d.sources i ≤ 2 then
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

theorem inputTuple_fibre_le (B κ A δ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ 2)
    (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ) (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℕ) (p : Fin (r+1) → PlaneInputIndex),
      (∑' d : (inputTuple (out := out) col r) ⁻¹' {p},
        shapeMajorant B κ j v col d.val.val) ≤
      C * ENNReal.ofReal B ^ r * ∏ i, inputActivity κ A δ j v (p i) := by
  refine ⟨ENNReal.ofReal (rowConstant ((2^j : ℝ)⁻¹) δ n m
    (ordinaryJetOrder (selectedPlaneDirections ∘ out))), ENNReal.ofReal_lt_top, ?_⟩
  intro r p
  let X := (inputTuple (out := out) col r) ⁻¹' {p}
  let M (x : X) := shapeMajorant B κ j v col x.val.val
  obtain ⟨hX,hN⟩ := fibreSize (out := out) col r p
  let _ := Fintype.ofFinite X
  rcases isEmpty_or_nonempty X with h|h
  · simp
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ M Finset.univ_nonempty
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ M (M x) hx).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rcases x with ⟨⟨d,rfl⟩,hp⟩
  change inputTuple (out := out) col d.r ⟨d,rfl⟩ = p at hp
  subst p
  exact shapePayment B κ A δ j v col hm hB ha hd hA d _ hN

theorem geometric_of_doubleRadius (D : AdaptedInfraredCutoffData)
    (g κ A B : ℝ) (V : State) (j : ℕ) (hB : 0 ≤ B) (ha : 0 < A)
    (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (U : ℕ → ℝ) (hu : ∀ m, 0 ≤ U m) (hs : B * (2 * U 0) < 1)
    (h : ∀ f m : ℕ, m ≤ 2 →
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        inputActivity κ (2*A) 1 j (prepared D g j (V j)) ⟨f,m,z⟩) ≤ ENNReal.ofReal (U m))
    (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ 2) :
    ∃ M t : ℝ≥0∞, M < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
      (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
        shapeMajorant B κ j (prepared D g j (V j)) col d.val) ≤ M * t^r := by
  obtain ⟨δ,hd,he,ht⟩ := preparedActivity_of_doubleRadius D g κ A B V j hB U hu hs h
  obtain ⟨C,hC,hf⟩ := inputTuple_fibre_le B κ A δ j (prepared D g j (V j)) out col hm hB ha hd hA
  exact geometric_of_inputTuples B κ j _ out col ha hd hC he ht hf

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
