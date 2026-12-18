-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUniformF54Budget
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledScalarIteration
public import TiltedIsing.Impl.Transfer.WitnessEndpointTerminalSiteRows
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledScalarIteration
import Mathlib.Tactic

/-! # Terminal degree bounds from the actual marked site coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledTerminal_scale_le (s₀ : ℝ) (hs₀ : 0 < s₀) (j : ℕ) :
    let s := s₀ / (2 : ℝ) ^ j
    s ^ 2 * (7 / 3 : ℝ) ^ j ≤ s₀ ^ (5 / 4 : ℝ) * s ^ (3 / 4 : ℝ) := by
  intro s
  have hpow : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  have hleft : s ^ 2 * (7 / 3 : ℝ) ^ j = s₀ ^ 2 * (7 / 12 : ℝ) ^ j := by
    simp only [s, div_pow, hpow, show (7 / 12 : ℝ) = (7 / 3) / 4 by norm_num]
    ring
  rw [hleft]
  calc
    _ ≤ s₀ ^ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) :=
      mul_le_mul_of_nonneg_left (sampledScalar_rate_le j) (sq_nonneg _)
    _ = _ := by
      dsimp only [s]
      rw [Real.div_rpow hs₀.le (by positivity), ← mul_div_assoc,
        ← Real.rpow_add hs₀, show (5 / 4 : ℝ) + 3 / 4 = 2 by norm_num,
        Real.rpow_two, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show -(3 / 4 : ℝ) * j = -((j : ℝ) * (3 / 4)) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (div_eq_mul_inv _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual balanced site representative at the stop supplies the
degree-indexed terminal rows. Restriction kills rows of degree above
twice the terminal mode count. Its engineering factors turn the coarse
prefix mass into the terminal (s^{3/4-n/2}) bound at fermion degree
(n) (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_terminalRows_of_sampledMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin m ↪ Fin d)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (κ ρ s₀ L q : ℝ) (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hs₀ : 0 < s₀) (hL : 1 ≤ L)
    (J : ℕ) (coeff : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hbal : ∀ i, coeff i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) :
    let s := s₀ / (2 : ℝ) ^ J
    let Y := FiniteVolumeBBFSiteWordIndex Γ d
    let coord (i : Y) := finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
    let W (i : Y) := witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (i.1.val + 2) (coord i)
    (∑ i, W i * ‖coeff i‖) ≤ q * (7 / 3 : ℝ) ^ J →
    let ψ (l : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let node (i : Y) := ((finiteVolumeBBFSiteWord i).map
      (fun l => ExteriorAlgebra.ι ℂ (ψ l))).prod
    let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
    let I (k : Fin m) := {i : Y // i.1.val + 2 = 2 * (k.val + 1) ∧ coeff i ≠ 0}
    let α (k : Fin m) (i : I k) (j : Fin (2 * (k.val + 1))) :=
      (coord i.val (Fin.cast i.property.1.symm j)).1
    let x (k : Fin m) (i : I k) (j : Fin (2 * (k.val + 1))) :=
      (coord i.val (Fin.cast i.property.1.symm j)).2
    restrict (∑ i, coeff i • node i) =
      restrict (∑ k, ∑ i : I k, coeff i.val • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1))
        (fun j => ψ (α k i j, x k i j))) ∧
    (∀ k i, InfraredBalancedLabels (fun j => (α k i j).1)) ∧
    ∀ k, (∑ i : I k, ‖coeff i.val‖ * (L * s) ^ jetWordOrder (α k i)) ≤
      (L ^ (4 * m) * s₀ ^ (5 / 4 : ℝ) * q) * s ^ (3 / 4 - ((k.val : ℝ) + 1)) := by
  intro s Y coord W hmass ψ node restrict I α x
  have hs : 0 < s := div_pos hs₀ (by positivity)
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hW (i : Y) : 0 ≤ W i := by
    unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (norm_nonneg _)).trans hmass)
    (by positivity)
  have heven (i : Y) (hi : coeff i ≠ 0) : Even (i.1.val + 2) := by
    obtain ⟨l, hl⟩ := infraredBalancedLabels_even i.2.1
      ((witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp (hbal i hi))
    exact ⟨l, by omega⟩
  have hnode (i : Y) (hi : Even (i.1.val + 2)) :
      node i = ExteriorAlgebra.ιMulti ℂ (i.1.val + 2) (ψ ∘ coord i) := by
    simp only [node, finiteVolumeBBFSiteWord, ite_eq_left hi, List.map_ofFn,
      ExteriorAlgebra.ιMulti_apply, Function.comp_def]
    rfl
  have hbalanced (k : Fin m) (i : I k) : InfraredBalancedLabels (fun j => (α k i j).1) := by
    rcases i with ⟨i, hi, hn⟩
    have hb := (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp (hbal i hn)
    unfold InfraredBalancedLabels at hb ⊢
    let eqv := finCongr hi.symm
    have hf (v : ℕ) : (Finset.univ.filter (fun j => (α k ⟨i, hi, hn⟩ j).1.val % 2 = v)).card =
        (Finset.univ.filter (fun j => (i.2.1 j).val % 2 = v)).card := by
      apply Finset.card_bij (fun j _ => eqv j)
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · exact fun _ _ _ _ h => eqv.injective h
      · intro j hj
        refine ⟨eqv.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply j⟩
        change (i.2.1 (eqv (eqv.symm j))).val % 2 = v
        rw [eqv.apply_symm_apply]
        exact (Finset.mem_filter.mp hj).2
    exact (hf 0).trans (hb.trans (hf 1).symm)
  refine ⟨?_, hbalanced, ?_⟩
  · let keep := Finset.univ.filter (fun i : Y => i.1.val + 2 ≤ 2 * m ∧ coeff i ≠ 0)
    let term (i : Y) := coeff i • restrict (node i)
    rw [map_sum, map_sum]
    simp only [map_smul, map_sum]
    let term' (i : Σ k, I k) : Algebra m := coeff i.2.val • restrict
      (ExteriorAlgebra.ιMulti ℂ (2 * (i.1.val + 1)) (fun j => ψ (α i.1 i.2 j, x i.1 i.2 j)))
    change (∑ i, term i) = ∑ k, ∑ i, term' ⟨k, i⟩
    have hdrop : (∑ i : Y, term i) = ∑ i ∈ keep, term i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_cases hc : coeff i = 0
      · simp [term, hc]
      have hlarge : 2 * m < i.1.val + 2 := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_gt h, hc⟩)
      dsimp only [term]
      rw [hnode i (heven i hc), ExteriorAlgebra.map_apply_ιMulti,
        retainedWedge_eq_zero_of_dimension_lt hlarge, smul_zero]
    rw [hdrop, ← Fintype.sum_sigma]
    symm
    refine Finset.sum_bij (fun (i : Σ k, I k) _ => i.2.val)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [i.2.property.1]
        omega, i.2.property.2⟩) ?_ ?_ ?_
    · rintro ⟨k, i⟩ _ ⟨k', i'⟩ _ h
      have hh : k = k' := by
        apply Fin.ext
        have h' := congrArg (fun v : Y => v.1.val + 2) h
        change i.val.1.val + 2 = i'.val.1.val + 2 at h'
        rw [i.property.1, i'.property.1] at h'
        omega
      subst k'
      exact congrArg (Sigma.mk k) (Subtype.ext h)
    · intro i hi
      obtain ⟨hd, hn⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨l, hl⟩ := heven i hn
      let k : Fin m := ⟨l - 1, by omega⟩
      exact ⟨⟨k, i, by dsimp [k]; omega, hn⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨k, i⟩ _
      have hv : (fun j => ψ (α k i j, x k i j)) = ψ ∘ coord i.val ∘ Fin.cast i.property.1.symm := rfl
      dsimp only [term, term']
      rw [hnode _ (heven _ i.property.2), hv]
      simp only [ExteriorAlgebra.ιMulti_apply]
      change _ • restrict (List.ofFn (((ExteriorAlgebra.ι ℂ) ∘ ψ ∘ coord i.val) ∘
        Fin.cast i.property.1.symm)).prod =
        _ • restrict (List.ofFn ((ExteriorAlgebra.ι ℂ) ∘ ψ ∘ coord i.val)).prod
      exact congrArg (fun w : List (Algebra d) => coeff i.val • restrict w.prod)
        (List.ofFn_congr i.property.1 ((ExteriorAlgebra.ι ℂ) ∘ ψ ∘ coord i.val)).symm
  · intro k
    let l := k.val + 1
    let degree := 2 * l
    have hdegree (i : I k) : i.val.1.val + 2 = degree := i.property.1
    let R (i : I k) := jetWordOrder (α k i)
    have hR (i : I k) : R i ≤ 4 * m := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin degree)))
        (f := fun j => (α k i j).2.order) (g := fun _ => (2 : ℕ))
        (fun j _ => (α k i j).2.property)
      have hbound : R i ≤ degree * 2 := by simpa [R, jetWordOrder] using h
      dsimp [degree, l] at hbound
      omega
    have hpoint (i : I k) :
        (ρ ^ degree * s ^ l) * (‖coeff i.val‖ * s ^ R i) ≤
          s ^ 2 * (W i.val * ‖coeff i.val‖) := by
      have hpos : 1 ≤ finiteVolumeJetBBFPositionWeight Γ κ s
          (Fin.cons anchor (fun j => (coord i.val j).2)) :=
        Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
      unfold W witnessEndpointSampledRetainedAnchorWeight
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_prod]
      simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, Finset.prod_pow_eq_pow_sum]
      have hord : (∑ j, (coord i.val j).1.2.order) = R i := by
        exact (finCongr i.property.1.symm).sum_comp (fun j => (coord i.val j).1.2.order) |>.symm
      have he : (ρ * Real.sqrt s) ^ (i.val.1.val + 2) = ρ ^ (2 * l) * s ^ l := by
        rw [hdegree, mul_pow, show degree = 2 * l from rfl, pow_mul (Real.sqrt s),
          Real.sq_sqrt hs.le]
      rw [hord, he, ← mul_assoc (s ^ 2)]
      rw [show s ^ 2 * ((s ^ 2)⁻¹ * _ * _) =
          (finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (coord i.val j).2))) *
            (ρ ^ (2 * l) * s ^ l * s ^ R i) by
        field_simp [hs.ne']
        <;> ring]
      calc
        _ = (ρ ^ (2 * l) * s ^ l * s ^ R i) * ‖coeff i.val‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) hpos) (norm_nonneg _)
    have hρone : 1 ≤ ρ ^ degree := one_le_pow₀ hρ
    have hsum : s ^ l * (∑ i : I k, ‖coeff i.val‖ * (L * s) ^ R i) ≤
        L ^ (4 * m) * (s ^ 2 * (q * (7 / 3 : ℝ) ^ J)) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i : I k, L ^ (4 * m) * (s ^ 2 * (W i.val * ‖coeff i.val‖)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_pow]
          calc
            _ = L ^ R i * (s ^ l * (‖coeff i.val‖ * s ^ R i)) := by ring
            _ ≤ _ := by
              have hi : s ^ l * (‖coeff i.val‖ * s ^ R i) ≤
                  (ρ ^ degree * s ^ l) * (‖coeff i.val‖ * s ^ R i) := by
                rw [mul_assoc]
                exact le_mul_of_one_le_left (by positivity) hρone
              exact mul_le_mul (pow_le_pow_right₀ hL (hR i)) (hi.trans (hpoint i))
                (by positivity) (by positivity)
        _ ≤ _ := by
          simp only [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hL) _)
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          refine (Finset.sum_le_sum_of_injOn (g := fun i : Y => W i * ‖coeff i‖) Subtype.val
            (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
            (fun _ _ => le_rfl) (fun i _ _ => mul_nonneg (hW i) (norm_nonneg _))).trans hmass
    refine le_of_mul_le_mul_left ?_ (pow_pos hs l)
    calc
      _ ≤ _ := hsum
      _ ≤ (L ^ (4 * m) * s₀ ^ (5 / 4 : ℝ) * q) * s ^ (3 / 4 : ℝ) := by
        have hscale := sampledTerminal_scale_le s₀ hs₀ J
        calc
          _ = (L ^ (4 * m) * q) * (s ^ 2 * (7 / 3 : ℝ) ^ J) := by ring
          _ ≤ (L ^ (4 * m) * q) * (s₀ ^ (5 / 4 : ℝ) * s ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = _ := by ring
      _ = _ := by
        rw [← mul_left_comm, ← Real.rpow_natCast s l, ← Real.rpow_add hs]
        congr 2
        dsimp [l]
        push_cast
        ring

end TiltedIsing.Impl.Transfer
