-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLifts
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Pinned lifts of the complete selected occurrence configuration

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Split a lift into the internal endpoint configurations
and the lifts of the child anchors. The latter are the independent tree
image shifts after applying the rooted tree equivalence.
-/

public section
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The lifts of a pinned quotient word split into relative endpoint
lifts and child-anchor lifts. The labels and the original slot order
are preserved. The pin is the chosen pivot of the root child. -/
@[expose] noncomputable def finiteVolumeBBFPinnedWordLiftEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {s n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) n)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (z : {z : Fin n → JetLeg × Q[Γ] //
      (z ((a.words root).get (pivot root))).2 = 0}) :
    let P := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
    let u := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot z
    {x : {x : Fin n → JetLeg × (ℤ × ℤ) //
      (x ((a.words root).get (pivot root))).2 = 0} // P ∘ x.val = z.val} ≃
      ({y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot //
        ∀ i j, P ((y i).val j) = (u.1 i).val j} ×
        {v : {v : Fin s → ℤ × ℤ // v root = 0} // ∀ i, (v.val i : Q[Γ]) = u.2.val i}) := by
  intro P u
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot
  have hproject (x : {x : Fin n → JetLeg × (ℤ × ℤ) //
      (x ((a.words root).get (pivot root))).2 = 0}) :
      P ∘ x.val = z.val ↔
        (∀ i j, P (((e x).1 i).val j) = (u.1 i).val j) ∧
        (∀ i, ((e x).2.val i : Q[Γ]) = u.2.val i) := by
    constructor
    · intro h
      constructor
      · intro i j
        have hj := congrFun h ((a.words i).get j)
        have hp := congrFun h ((a.words i).get (pivot i))
        change P (x.val ((a.words i).get j)) = z.val ((a.words i).get j) at hj
        change P (x.val ((a.words i).get (pivot i))) = z.val ((a.words i).get (pivot i)) at hp
        change
          ((x.val ((a.words i).get j)).1,
            (((x.val ((a.words i).get j)).2 - (x.val ((a.words i).get (pivot i))).2 : ℤ × ℤ) :
              Q[Γ])) =
          ((z.val ((a.words i).get j)).1,
            (z.val ((a.words i).get j)).2 - (z.val ((a.words i).get (pivot i))).2)
        have hl := congrArg Prod.fst hj
        have hq : ((x.val ((a.words i).get j)).2 : Q[Γ]) = (z.val ((a.words i).get j)).2 :=
          congrArg Prod.snd hj
        have hq' : ((x.val ((a.words i).get (pivot i))).2 : Q[Γ]) =
            (z.val ((a.words i).get (pivot i))).2 := congrArg Prod.snd hp
        apply Prod.ext
        · exact hl
        · simp only [QuotientAddGroup.mk_sub, hq, hq']
      · intro i
        exact congrArg Prod.snd (congrFun h ((a.words i).get (pivot i)))
    · rintro ⟨hrel, hanchor⟩
      funext j
      have hx := jetBBFSpatialEquiv_symm_occurrence a root pivot (e x).1 (e x).2 j
      have hz := jetBBFSpatialEquiv_symm_occurrence a root pivot u.1 u.2 j
      rw [show e.symm (e x) = x from e.symm_apply_apply x] at hx
      rw [show (jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm u = z
        from (jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm_apply_apply z] at hz
      change P (x.val j) = z.val j
      rw [hx, hz]
      have hrel' := hrel (a.owner j) (a.wordSlot j)
      change
        ((jetBBFRelativeOccurrence a pivot (e x).1 j).1,
          (((jetBBFRelativeOccurrence a pivot (e x).1 j).2 + (e x).2.val (a.owner j) :
            ℤ × ℤ) : Q[Γ])) =
        ((jetBBFRelativeOccurrence a pivot u.1 j).1,
          (jetBBFRelativeOccurrence a pivot u.1 j).2 + u.2.val (a.owner j))
      have hl := congrArg Prod.fst hrel'
      have hq : ((jetBBFRelativeOccurrence a pivot (e x).1 j).2 : Q[Γ]) =
          (jetBBFRelativeOccurrence a pivot u.1 j).2 := congrArg Prod.snd hrel'
      apply Prod.ext
      · exact hl
      · simp only [QuotientAddGroup.mk_add, hq, hanchor]
  exact (e.subtypeEquiv hproject).trans Equiv.subtypeProdEquivProd

/-- The actual physical boundary twist removes the translation
character of a balanced endpoint. The common twist cancels by
black-white balance, including at mixed-flavour vertices. -/
theorem finiteVolumeBBF_gaugedBulkInput_translate
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    {n : ℕ} (α : Fin n → JetLeg) (hα : InfraredBalancedLabels (fun i => (α i).1))
    (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun i => if (α i).1.val % 2 = 0 then
      (τ (infraredLabelFlavor (α i).1))⁻¹ else τ (infraredLabelFlavor (α i).1)
    let F := fun y => K.value n α y * ∏ i, χ i (y i)
    F (fun i => x i + t) = F x := by
  classical
  intro τ χ F
  let mom (i : Fin n) := infraredSignedMomentum (α i).1 (p (infraredLabelFlavor (α i).1))
  let L := fun v => renormalizedLatticeCharacter v t
  have h0 : L 0 = 1 := by simp [L, renormalizedLatticeCharacter, sourceMomentumDot]
  have hneg (v : ℝ × ℝ) : L (-v) = (L v)⁻¹ := by
    have h := renormalizedLatticeCharacter_add_momentum v (-v) t
    change L (v + -v) = L v * L (-v) at h
    rw [add_neg_cancel, h0] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hp (w : Fin 2) : τ w t = L (p w) * θ t := by
    have hs : jetLabelSign (jetBlackLabel w) = 1 := by simp [jetLabelSign, jetBlackLabel]
    change finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) t * θ t = _
    congr 1
    change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
      momentumPairing (p w) (rgIntegerDisplacement t) : ℝ) : ℂ)) = L (p w)
    rw [hs, one_mul]
    rfl
  have hterm (i : Fin n) : L (mom i) * χ i t =
      if (α i).1.val % 2 = 0 then (θ t)⁻¹ else θ t := by
    let w := infraredLabelFlavor (α i).1
    have hn : L (p w) ≠ 0 := Complex.exp_ne_zero _
    by_cases h : (α i).1.val % 2 = 0
    · simp only [mom, infraredSignedMomentum, χ, h, ite_true, AddChar.inv_apply', hp, mul_inv_rev]
      rw [show infraredLabelFlavor (α i).1 = w from rfl]
      rw [mul_comm (L (p w)), mul_assoc, inv_mul_cancel₀ hn, mul_one]
    · simp only [mom, infraredSignedMomentum, χ, h, ite_false, hp, hneg]
      rw [show infraredLabelFlavor (α i).1 = w from rfl, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hsum (U : Finset (Fin n)) : L (∑ i ∈ U, mom i) = ∏ i ∈ U, L (mom i) := by
    induction U using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using h0
    | insert i U hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
      exact renormalizedLatticeCharacter_add_momentum _ _ _
  have hfilter : (Finset.univ.filter fun i : Fin n => ¬ (α i).1.val % 2 = 0) =
      Finset.univ.filter fun i : Fin n => (α i).1.val % 2 = 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hphase : L (jetWordMomentum p α) * (∏ i, χ i t) = 1 := by
    rw [show jetWordMomentum p α = ∑ i, mom i from rfl, hsum, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hfilter,
      show (Finset.univ.filter fun i : Fin n => (α i).1.val % 2 = 0).card =
        (Finset.univ.filter fun i : Fin n => (α i).1.val % 2 = 1).card from hα,
      ← mul_pow, inv_mul_cancel₀ (θ.val_isUnit t).ne_zero, one_pow]
  dsimp only [F]
  rw [K.translate]
  simp only [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
  calc
    _ = (K.value n α x * ∏ i, χ i (x i)) *
        (L (jetWordMomentum p α) * ∏ i, χ i t) := by dsimp only [L]; ring
    _ = _ := by rw [hphase, mul_one]

/-- Position-dependent phases on contracted slots cancel through
the full signed cumulant. The remaining product is precisely the
phase of the retained word, before periodization. -/
theorem finiteVolumeBBF_bulkContraction_phase
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let t (l : JetLeg × (ℤ × ℤ)) := χ l.1 l.2
    jetKernelOneStepContraction a
      (fun l m => (t l)⁻¹ * (t m)⁻¹ * g l m)
      (fun i β y => (∏ j, χ (β j) (y j)) * K i β y) α x =
      (∏ j, χ (α j) (x j)) * jetKernelOneStepContraction a g K α x := by
  intro t
  unfold jetKernelOneStepContraction
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  let y := jetKernelOneStepOccurrences z α x
  let B := fun i : Fin q => t (z (Fin.castAdd q i))
  let W := fun i : Fin q => t (z (Fin.natAdd q i))
  let Out := ∏ j, χ (α j) (x j)
  have hp : jetKernelOneStepInputProduct a
      (fun i β y => (∏ j, χ (β j) (y j)) * K i β y) y =
        (((∏ i, B i) * ∏ i, W i) * Out) * jetKernelOneStepInputProduct a K y := by
    unfold jetKernelOneStepInputProduct
    rw [Finset.prod_mul_distrib]
    have h := jetKernelOneStep_prod_occurrences a (fun j => t (y j))
    change (∏ i, ∏ j, t (y ((a.words i).get j))) = ∏ j, t (y j) at h
    change (∏ i, ∏ j, t (y ((a.words i).get j))) * _ = _
    rw [h]
    simp only [y, jetKernelOneStepOccurrences, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, B, W, Out, t]
  have hc := jetKernelOneStep_cumulant_row_column a heven
    (jetKernelOneStepCovariance g z) (fun i => (B i)⁻¹) (fun j => (W j)⁻¹)
  change jetKernelOneStepInputProduct a _ y *
    renormalizedVertexCumulant a (fun i j => (B i)⁻¹ * (W j)⁻¹ *
      jetKernelOneStepCovariance g z i j) =
      Out * (jetKernelOneStepInputProduct a K y *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z))
  rw [hp, hc]
  simp only [Finset.prod_inv_distrib]
  have hB : (∏ i, B i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => ((χ _).val_isUnit _).ne_zero)
  have hW : (∏ i, W i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => ((χ _).val_isUnit _).ne_zero)
  field_simp

end TiltedIsing.Impl.RG
