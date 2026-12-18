-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionHistoryCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneQuarticSeries
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Data, layouts and series of the plane correction at a general external count

The quartic count `uvPlaneQuarticDatum_card_le` and series `uvPlaneQuarticDatum_totalMass_le_of_layoutCap`
(external count four) are redone at an arbitrary external count `e`. The data with `e` retained
occurrences and `k` pairs beyond the `r` selected lines of a tree on `r + 1` children number at most
`2 ^ (3 e - 2) 32 ^ r 64 ^ k` (the degree profile has `2 k + e - 2` excess slots); the output
permutations and compatible histories of one datum are paid by `e ! 16 ^ (r + k)`; and the product of
the child caps is `T ^ (2 (r + k) + e)` times `A B ^ r` when some child has degree above two
(always the case for `e ≥ 4`), or times `B ^ (r + 1)` in general.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped ENNReal

/-- Correction data with `e` retained occurrences and `k` pairs beyond the `r` selected lines of a
tree on `r + 1` children. -/
abbrev UVPlaneDatum (e r k : ℕ) :=
  {d : JetKernelOneStepColorDatum (r+1) // d.external = e ∧ d.pairs = r + k}

private abbrev degreeSliceE (e r k : ℕ) :=
  {f : Fin (r+1) → ℕ // ∑ i, f i = 2*k+e-2}

private abbrev wordChoicesE {r : ℕ} (f : Fin (r+1) → ℕ) :=
  (∀ i, Finset (Fin (f i + 2))) × (∀ i, Fin (f i + 2) → Bool)

private theorem uvPlaneDatum_degreeSum {e r k : ℕ} (d : UVPlaneDatum e r k) :
    ∑ i, d.val.degree i = 2*k+e-2 := by
  have h := d.val.total_degree
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, d.property.1, d.property.2] at h
  omega

private def uvPlaneDatumChoices {e r k : ℕ} (d : UVPlaneDatum e r k) :
    Σ f : degreeSliceE e r k, wordChoicesE f.val :=
  ⟨⟨d.val.degree, uvPlaneDatum_degreeSum d⟩, (fun i => (d.val.selection i).val), d.val.color⟩

private theorem uvPlaneDatumChoices_injective (e r k : ℕ) :
    Function.Injective (@uvPlaneDatumChoices e r k) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hdegree : a.degree = b.degree := congrArg (fun x => x.1.val) hab
  cases a with
  | mk ar da ea Sa ca ba na va =>
    cases b with
    | mk br db eb Sb cb bb nb vb =>
      dsimp only at hdegree
      subst db
      have hd : ∑ i, da i = 2*k+e-2 := uvPlaneDatum_degreeSum (e := e) (r := r) (k := k) ⟨_,ha⟩
      let f : degreeSliceE e r k := ⟨da, hd⟩
      change (⟨f, ((fun i => (Sa i).val), ca)⟩ : Σ f : degreeSliceE e r k, wordChoicesE f.val) =
        ⟨f, ((fun i => (Sb i).val), cb)⟩ at hab
      have hw : ((fun i => (Sa i).val), ca) = ((fun i => (Sb i).val), cb) :=
        eq_of_heq (Sigma.mk.inj_iff.mp hab).2
      have hc : ca = cb := congrArg Prod.snd hw
      have hs (i : Fin (r+1)) : (Sa i).val = (Sb i).val :=
        congrFun (congrArg Prod.fst hw) i
      have he : ea = eb := by
        funext i
        exact (Sa i).property.symm.trans ((congrArg Finset.card (hs i)).trans (Sb i).property)
      subst eb
      have hS : Sa = Sb := funext fun i => Subtype.ext (hs i)
      subst Sb
      subst cb
      rfl

/-- Degree, retained occurrences and colors form a finite index at fixed arity, external count and
pair count. -/
@[no_expose] noncomputable instance instFintypeUVPlaneDatum (e r k : ℕ) :
    Fintype (UVPlaneDatum e r k) := by
  letI : Fintype (degreeSliceE e r k) := Fintype.ofEquiv (Sym (Fin (r+1)) (2*k+e-2))
    (Sym.equivNatSumOfFintype _ _)
  exact Fintype.ofInjective uvPlaneDatumChoices (uvPlaneDatumChoices_injective e r k)

/-- **The datum count at a general external count.** -/
theorem uvPlaneDatum_card_le (e r k : ℕ) (he : 2 ≤ e) :
    Fintype.card (UVPlaneDatum e r k) ≤ 2^(3*e-2) * 32^r * 64^k := by
  let : Fintype (degreeSliceE e r k) := Fintype.ofEquiv (Sym (Fin (r+1)) (2*k+e-2))
    (Sym.equivNatSumOfFintype _ _)
  have hD : Fintype.card (degreeSliceE e r k) ≤ 2^(r+(2*k+e-2)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Sym.equivNatSumOfFintype _ _),
      Sym.natCard_sym_eq_choose, Nat.card_fin]
    have he' : r+1+(2*k+e-2)-1 = r+(2*k+e-2) := by omega
    rw [he']
    exact Nat.choose_le_two_pow _ _
  have hW (f : degreeSliceE e r k) : Fintype.card (wordChoicesE f.val) = 4^(2*(r+k)+e) := by
    have hsum : ∑ i, (f.val i + 2) = 2*(r+k)+e := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, f.property]
      omega
    simp only [wordChoicesE, Fintype.card_prod, Fintype.card_pi, Fintype.card_finset]
    simp only [Fintype.card_bool, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    simp only [Finset.prod_pow_eq_pow_sum, hsum]
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ Fintype.card (Σ f : degreeSliceE e r k, wordChoicesE f.val) :=
      Fintype.card_le_of_injective uvPlaneDatumChoices (uvPlaneDatumChoices_injective e r k)
    _ = Fintype.card (degreeSliceE e r k) * 4^(2*(r+k)+e) := by
      simp only [Fintype.card_sigma, hW, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 2^(r+(2*k+e-2)) * 4^(2*(r+k)+e) := Nat.mul_le_mul_right _ hD
    _ = _ := by
      have h₄ : (4 : ℕ) = 2^2 := by decide
      conv_lhs => arg 2; rw [h₄]
      rw [← pow_mul, ← pow_add]
      have he2 : r+(2*k+e-2)+2*(2*(r+k)+e) = (3*e-2)+5*r+6*k := by omega
      change 2^(r+(2*k+e-2)+2*(2*(r+k)+e)) = _
      rw [he2, pow_add, pow_add, pow_mul, pow_mul]
      rfl

/-- At external count at least four some child has degree above two. -/
theorem uvPlaneDatum_exists_largeChild {e r k : ℕ} (he : 4 ≤ e) (d : UVPlaneDatum e r k) :
    ∃ i, 2 < (d.val.family.words i).length := by
  by_contra! h
  have hz : ∀ i, d.val.degree i = 0 := by
    intro i
    have hi := h i
    rw [d.val.length] at hi
    omega
  have hd := uvPlaneDatum_degreeSum d
  simp only [hz, Finset.sum_const_zero] at hd
  omega

private theorem uvPlaneDatum_historyPower {e r k : ℕ} (d : UVPlaneDatum e r k) :
    (∏ i, (4 : ℝ≥0∞) ^ Nat.card {j : Fin d.val.pairs ⊕ Fin d.val.pairs //
      Sum.elim d.val.family.blackVertex d.val.family.whiteVertex j = i}) = 16^(r+k) := by
  let f : Fin d.val.pairs ⊕ Fin d.val.pairs → Fin (r+1) :=
    Sum.elim d.val.family.blackVertex d.val.family.whiteVertex
  let capacity (i : Fin (r+1)) := Nat.card {j // f j = i}
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have h : (∑ i, capacity i) = d.val.pairs + d.val.pairs := by
    simpa only [capacity, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin,
      Nat.card_eq_fintype_card] using hh
  calc
    _ = (4 : ℝ≥0∞) ^ (∑ i, capacity i) := by
      change (∏ i, (4 : ℝ≥0∞) ^ capacity i) = _
      rw [Finset.prod_pow_eq_pow_sum]
    _ = (4 : ℝ≥0∞) ^ (d.val.pairs + d.val.pairs) := congrArg (fun n : ℕ => (4 : ℝ≥0∞)^n) h
    _ = _ := by
      rw [d.property.2, ← two_mul, pow_mul]
      norm_num

private theorem uvPlaneDatum_factorialCast_inv_cancel (n : ℕ) :
    (n.factorial : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_ne_zero n)) (ENNReal.natCast_ne_top _)

/-- **The layout sum of one datum at a general external count:** all output permutations and
compatible histories are paid by `e ! 16 ^ (r + k)`, cancelling the connected sibling factorial. -/
theorem uvPlaneDatum_layoutSum_le_of_layoutCap {e r k : ℕ}
    (d : UVPlaneDatum e r k)
    (M : Equiv.Perm (Fin d.val.external) →
      JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex → ℝ≥0∞)
    (Z : ℝ≥0∞) (hM : ∀ π h, M π h ≤ ((r+1).factorial : ℝ≥0∞)⁻¹ * Z) :
    (∑ π, ∑ h, M π h) ≤ (e.factorial : ℝ≥0∞) * 16^(r+k) * Z := by
  have hfac : (d.val.external.factorial : ℝ≥0∞) = e.factorial := by rw [d.property.1]
  by_cases hr : r = 0
  · subst r
    refine (@uvPlaneCorrection_selfLayoutSum_le_of_historyMass d.val.pairs d.val.external d.val.family M _ hM).trans ?_
    rw [hfac]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num)))
  · have h := @uvPlaneCorrection_layoutSum_le_of_historyMass r d.val.pairs d.val.external d.val.family
      (show 1 ≤ r by omega) M _ hM
    rw [hfac] at h
    have h' : (∑ π, ∑ h, M π h) ≤
        (e.factorial : ℝ≥0∞) * (((r-1).factorial : ℝ≥0∞) / 2^(r+1) * 16^(r+k)) *
          (((r+1).factorial : ℝ≥0∞)⁻¹ * Z) :=
      h.trans_eq (congrArg (fun X : ℝ≥0∞ => (e.factorial : ℝ≥0∞) * (((r-1).factorial : ℝ≥0∞) / 2^(r+1) * X) *
        (((r+1).factorial : ℝ≥0∞)⁻¹ * Z)) (uvPlaneDatum_historyPower d))
    have hs : ((r-1).factorial : ℝ≥0∞) / 2^(r+1) ≤ ((r+1).factorial : ℝ≥0∞) := by
      apply ENNReal.div_le_of_le_mul
      exact le_trans (by exact_mod_cast (Nat.factorial_le (show r-1 ≤ r+1 by omega)))
        (le_mul_of_one_le_right' (one_le_pow₀ (by norm_num)))
    refine h'.trans ((mul_le_mul' (mul_le_mul' le_rfl
      (mul_le_mul' hs le_rfl)) le_rfl).trans_eq ?_)
    calc
      _ = ((e.factorial : ℝ≥0∞) * 16^(r+k) * Z) *
          (((r+1).factorial : ℝ≥0∞) * ((r+1).factorial : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = _ := by rw [uvPlaneDatum_factorialCast_inv_cancel, mul_one]

/-- The product of the child caps when some child has degree above two. -/
theorem uvPlaneDatum_childProduct_le_of_large {e r k : ℕ} (d : UVPlaneDatum e r k)
    (hlarge : ∃ i, 2 < (d.val.family.words i).length)
    {A B T : ℝ≥0∞} (hAB : A ≤ B) (N : Fin (r+1) → ℝ≥0∞)
    (hN : ∀ i, N i ≤ T^((d.val.family.words i).length) *
      (if (d.val.family.words i).length = 2 then B else A)) :
    ∏ i, N i ≤ T^(2*(r+k)+e) * (A * B^r) := by
  obtain ⟨j,hj⟩ := hlarge
  let X (i : Fin (r+1)) : ℝ≥0∞ := if i = j then A else B
  have hX (i : Fin (r+1)) :
      (if (d.val.family.words i).length = 2 then B else A) ≤ X i := by
    by_cases hij : i = j
    · subst i
      simp [X, ne_of_gt hj]
    · simp only [X, ite_eq_right hij]
      split_ifs <;> first | exact le_rfl | exact hAB
  have hp : ∏ i, X i = A * B^r := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have he : ∏ i ∈ Finset.univ.erase j, X i = B^r := by
      calc
        _ = ∏ _i ∈ Finset.univ.erase j, B :=
          Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
        _ = _ := by
          simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [he]
    simp only [X, ite_true]
  have hdeg : (∑ i, (d.val.family.words i).length) = 2*(r+k)+e := by
    simp_rw [d.val.length]
    have h := d.val.total_degree
    rw [d.property.1, d.property.2] at h
    omega
  calc
    _ ≤ ∏ i, T^((d.val.family.words i).length) * X i :=
      Finset.prod_le_prod fun i _ => (hN i).trans (mul_le_mul' le_rfl (hX i))
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, hp]

/-- The product of the child caps with no hypothesis on the degrees. -/
theorem uvPlaneDatum_childProduct_le {e r k : ℕ} (d : UVPlaneDatum e r k)
    {A B T : ℝ≥0∞} (hAB : A ≤ B) (N : Fin (r+1) → ℝ≥0∞)
    (hN : ∀ i, N i ≤ T^((d.val.family.words i).length) *
      (if (d.val.family.words i).length = 2 then B else A)) :
    ∏ i, N i ≤ T^(2*(r+k)+e) * (B * B^r) := by
  have hX (i : Fin (r+1)) :
      (if (d.val.family.words i).length = 2 then B else A) ≤ B := by
    split_ifs <;> first | exact le_rfl | exact hAB
  have hdeg : (∑ i, (d.val.family.words i).length) = 2*(r+k)+e := by
    simp_rw [d.val.length]
    have h := d.val.total_degree
    rw [d.property.1, d.property.2] at h
    omega
  calc
    _ ≤ ∏ i, T^((d.val.family.words i).length) * B :=
      Finset.prod_le_prod fun i _ => (hN i).trans (mul_le_mul' le_rfl (hX i))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [pow_succ']

/-- **The series over data at a general external count.** The sum over `r`, `k`, data, output
permutations and compatible histories of terms bounded by the layout cap is at most
`2 ^ (3 e - 2) e ! T ^ e A / ((1 - 512 T ^ 2 C B) (1 - 1024 T ^ 2 G))`. -/
theorem uvPlaneDatum_totalMass_le_of_layoutCap (e : ℕ) (he : 2 ≤ e)
    (M : (r k : ℕ) → (d : UVPlaneDatum e r k) →
      Equiv.Perm (Fin d.val.external) →
      JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex → ℝ≥0∞)
    (T G C A B : ℝ≥0∞)
    (hM : ∀ r k d π h, M r k d π h ≤ ((r+1).factorial : ℝ≥0∞)⁻¹ *
      (G^k * C^r * T^(2*(r+k)+e) * (A * B^r))) :
    (∑' r, ∑' k, ∑ d, ∑ π, ∑ h, M r k d π h) ≤
      (2^(3*e-2) * (e.factorial : ℝ≥0∞) * T^e * A) / ((1-512*T^2*C*B) * (1-1024*T^2*G)) := by
  let D := 2^(3*e-2) * (e.factorial : ℝ≥0∞) * T^e * A
  let b := 512*T^2*C*B
  let g := 1024*T^2*G
  have hfinite (r k : ℕ) : (∑ d, ∑ π, ∑ h, M r k d π h) ≤ D * b^r * g^k := by
    let F := (e.factorial : ℝ≥0∞) * 16^(r+k) * (G^k * C^r * T^(2*(r+k)+e) * (A * B^r))
    have hc : (Fintype.card (UVPlaneDatum e r k) : ℝ≥0∞) ≤ 2^(3*e-2) * 32^r * 64^k := by
      exact_mod_cast uvPlaneDatum_card_le e r k he
    calc
      _ ≤ ∑ _ : UVPlaneDatum e r k, F :=
        Finset.sum_le_sum fun d _ => uvPlaneDatum_layoutSum_le_of_layoutCap d _ _ (hM r k d)
      _ = (Fintype.card (UVPlaneDatum e r k) : ℝ≥0∞) * F := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2^(3*e-2) * 32^r * 64^k) * F := mul_le_mul' hc le_rfl
      _ = _ := by
        simp only [F, D, b, g, mul_pow, pow_add, pow_mul]
        calc
          _ = ((2 : ℝ≥0∞)^(3*e-2) * (e.factorial : ℝ≥0∞)) * ((32 : ℝ≥0∞)^r * 16^r) *
              ((64 : ℝ≥0∞)^k * 16^k) *
              (T^e * (T^2)^r * (T^2)^k * A * B^r * C^r * G^k) := by ac_rfl
          _ = _ := by
            rw [← mul_pow (32 : ℝ≥0∞) 16 r, ← mul_pow (64 : ℝ≥0∞) 16 k,
              show (32 : ℝ≥0∞) * 16 = 512 by norm_num,
              show (64 : ℝ≥0∞) * 16 = 1024 by norm_num]
            ring
  refine (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum (hfinite r)).trans_eq ?_
  have hbt : 1-b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hgt : 1-g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  calc
    _ = ∑' r, D * b^r * (1-g)⁻¹ := by
      apply tsum_congr
      intro r
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ∑' r, (D * (1-g)⁻¹) * b^r := tsum_congr fun _ => by ac_rfl
    _ = _ := by
      change _ = D / ((1-b)*(1-g))
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr hgt) (Or.inl hbt)]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
