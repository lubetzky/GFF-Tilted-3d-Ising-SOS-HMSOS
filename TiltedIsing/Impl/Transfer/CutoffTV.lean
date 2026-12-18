-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingClasses
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Total variation convergence of finite physical HMSOS cutoffs

The final cutoff step in the proof of Proposition 6.10 [`prop:history-rooting`],
§6.2.3 [`sec:hmsos-rooting`]. A rooted physical height is treated as an atom of the
Gibbs law; total variation on this countable configuration space is one half of the sum of
absolute differences of atom masses.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace TiltedIsing.Impl.Transfer

/-- The carrier of physically rooted HMSOS heights in the physical law
(§6.2.3 [`sec:hmsos-rooting`]). -/
abbrev PhysicalHmsosRoot (n Θ₁ Θ₂ : ℕ+) :=
  {H : ℤ × ℤ → ℤ // H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂}

/-- The Boltzmann weight of a physically rooted height
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def physicalHmsosAtomWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : ℝ :=
  Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))

/-- The unrestricted physical partition function as a sum over rooted heights
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def physicalHmsosAtomPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  ∑' H : PhysicalHmsosRoot n Θ₁ Θ₂, physicalHmsosAtomWeight β n Θ₁ Θ₂ H

/-- The partition function of a finite height cutoff. -/
noncomputable def physicalHmsosCutoffPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (F : Finset (PhysicalHmsosRoot n Θ₁ Θ₂)) : ℝ :=
  ∑ H ∈ F, physicalHmsosAtomWeight β n Θ₁ Θ₂ H

/-- The full physical Gibbs law as an atom-mass function on rooted physical heights. -/
noncomputable def physicalHmsosAtomMass (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : ℝ :=
  physicalHmsosAtomWeight β n Θ₁ Θ₂ H / physicalHmsosAtomPartition β n Θ₁ Θ₂

/-- The normalized restriction of the physical law to a finite height cutoff. -/
noncomputable def physicalHmsosCutoffAtomMass (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (F : Finset (PhysicalHmsosRoot n Θ₁ Θ₂))
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : ℝ :=
  by
    classical
    exact if H ∈ F then
      physicalHmsosAtomWeight β n Θ₁ Θ₂ H / physicalHmsosCutoffPartition β n Θ₁ Θ₂ F
    else 0

/-- Total variation distance on a countable discrete state space, in the probability convention
TV equals one half of the ℓ¹ distance between atom masses. -/
noncomputable def physicalHmsosTV (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (F : Finset (PhysicalHmsosRoot n Θ₁ Θ₂)) : ℝ :=
  (1 / 2 : ℝ) * ∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
    |physicalHmsosCutoffAtomMass β n Θ₁ Θ₂ F H - physicalHmsosAtomMass β n Θ₁ Θ₂ H|

/-- The full-law probability of states omitted by a finite cutoff. -/
noncomputable def physicalHmsosOmittedMass (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (F : Finset (PhysicalHmsosRoot n Θ₁ Θ₂)) : ℝ :=
  ∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F},
    physicalHmsosAtomMass β n Θ₁ Θ₂ H.1

/-- An increasing exhausting sequence of finite height cutoffs. Nonemptiness makes every
normalized restriction in the source clause well-defined. -/
structure PhysicalHmsosHeightCutoffs (n Θ₁ Θ₂ : ℕ+) where
  sets : ℕ → Finset (PhysicalHmsosRoot n Θ₁ Θ₂)
  nonempty : ∀ k, (sets k).Nonempty
  increasing : ∀ k, sets k ⊆ sets (k + 1)
  exhausting : ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂, ∃ k, H ∈ sets k

private theorem physicalHmsos_cutoffs_subset_of_le
    {n Θ₁ Θ₂ : ℕ+} (C : PhysicalHmsosHeightCutoffs n Θ₁ Θ₂)
    {i j : ℕ} (hij : i ≤ j) : C.sets i ⊆ C.sets j := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | @step j hij ih => exact ih.trans (C.increasing j)

private theorem physicalHmsos_atomWeight_summable (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂) := by
  change Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
    Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ)))
  exact (physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2

private theorem physicalHmsos_cutoffs_tendsto_atTop
    {n Θ₁ Θ₂ : ℕ+} (C : PhysicalHmsosHeightCutoffs n Θ₁ Θ₂) :
    Tendsto C.sets atTop atTop := by
  classical
  apply Filter.tendsto_atTop.2
  intro s
  let first : PhysicalHmsosRoot n Θ₁ Θ₂ → ℕ :=
    fun H => Classical.choose (C.exhausting H)
  have hfirst (H : PhysicalHmsosRoot n Θ₁ Θ₂) : H ∈ C.sets (first H) :=
    Classical.choose_spec (C.exhausting H)
  let bound : ℕ := ∑ H ∈ s, first H
  have hbelow {H} (hH : H ∈ s) : first H ≤ bound := by
    dsimp [bound]
    exact Finset.single_le_sum (s := s) (f := first)
      (fun _ _ => Nat.zero_le _) hH
  filter_upwards [Filter.eventually_ge_atTop bound] with k hk
  intro H hH
  exact physicalHmsos_cutoffs_subset_of_le C (Nat.le_trans (hbelow hH) hk) (hfirst H)

private theorem physicalHmsos_cutoffTV_eq_omitted (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) (F : Finset (PhysicalHmsosRoot n Θ₁ Θ₂)) (hF : F.Nonempty) :
    physicalHmsosTV β n Θ₁ Θ₂ F = physicalHmsosOmittedMass β n Θ₁ Θ₂ F := by
  classical
  let w := physicalHmsosAtomWeight β n Θ₁ Θ₂
  let Z := ∑' H : PhysicalHmsosRoot n Θ₁ Θ₂, w H
  let S := ∑ H ∈ F, w H
  have hw : Summable w := physicalHmsos_atomWeight_summable β hβ n Θ₁ Θ₂
  have hSpos : 0 < S := by
    apply Finset.sum_pos
    · intro H hH
      exact Real.exp_pos _
    · exact hF
  have hSleZ : S ≤ Z := by
    dsimp [S, Z]
    exact hw.sum_le_tsum F (fun H _ => le_of_lt (Real.exp_pos _))
  have hZpos : 0 < Z := lt_of_lt_of_le hSpos hSleZ
  have hdecomp : S + ∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F}, w H = Z := by
    dsimp [S, Z]
    exact hw.sum_add_tsum_subtype_compl F
  have hcomplement : (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F}, w H) = Z - S := by
    linarith
  have hdiffSummable :
      Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
        |(if H ∈ F then w H / S else 0) - w H / Z|) := by
    have hmajor : Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
        w H * (1 / S + 1 / Z)) := hw.mul_right _
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hmajor
    intro H
    have hwpos : 0 ≤ w H := (Real.exp_pos _).le
    have hp : 0 ≤ w H / Z := div_nonneg hwpos hZpos.le
    have hq : 0 ≤ (if H ∈ F then w H / S else 0) := by
      split_ifs <;> positivity
    have hqle : (if H ∈ F then w H / S else 0) ≤ w H / S := by
      by_cases hmem : H ∈ F
      · simp [hmem]
      · simp [hmem]
        positivity
    calc
      |(if H ∈ F then w H / S else 0) - w H / Z| ≤
          |(if H ∈ F then w H / S else 0)| + |w H / Z| := abs_sub _ _
      _ = (if H ∈ F then w H / S else 0) + w H / Z := by
        rw [abs_of_nonneg hq, abs_of_nonneg hp]
      _ ≤ w H / S + w H / Z := add_le_add hqle le_rfl
      _ = w H * (1 / S + 1 / Z) := by ring
  have hin :
      (∑ H ∈ F, |(if H ∈ F then w H / S else 0) - w H / Z|) = (Z - S) / Z := by
    calc
      (∑ H ∈ F, |(if H ∈ F then w H / S else 0) - w H / Z|) =
          ∑ H ∈ F, w H * ((Z - S) / (S * Z)) := by
            apply Finset.sum_congr rfl
            intro H hH
            have hdiff : w H / S - w H / Z = w H * ((Z - S) / (S * Z)) := by
              field_simp <;> ring
            have hcoef : 0 ≤ (Z - S) / (S * Z) :=
              div_nonneg (sub_nonneg.mpr hSleZ) (by positivity)
            rw [if_pos hH, abs_of_nonneg]
            · exact hdiff
            · rw [hdiff]
              exact mul_nonneg (Real.exp_pos _).le hcoef
      _ = S * ((Z - S) / (S * Z)) := by
          simpa [S] using (Finset.sum_mul F (fun H => w H) ((Z - S) / (S * Z))).symm
      _ = (Z - S) / Z := by
          field_simp
  have hout :
      (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F},
        |(if H.1 ∈ F then w H.1 / S else 0) - w H.1 / Z|) = (Z - S) / Z := by
    calc
      (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F},
        |(if H.1 ∈ F then w H.1 / S else 0) - w H.1 / Z|) =
          ∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F}, w H.1 / Z := by
            apply tsum_congr
            intro H
            have hnot : H.1 ∉ F := H.2
            have hwpos : 0 ≤ w H.1 := by
              dsimp [w, physicalHmsosAtomWeight]
              exact (Real.exp_pos _).le
            have hratio : 0 ≤ w H.1 / Z := div_nonneg hwpos hZpos.le
            rw [if_neg hnot]
            rw [abs_of_nonpos]
            · ring
            · linarith
      _ = (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F}, w H.1) / Z := by
        rw [tsum_div_const]
      _ = (Z - S) / Z := by rw [hcomplement]
  have htotal :
      (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
        |(if H ∈ F then w H / S else 0) - w H / Z|) = 2 * ((Z - S) / Z) := by
    rw [← hdiffSummable.sum_add_tsum_subtype_compl F, hin, hout]
    ring
  have homit : physicalHmsosOmittedMass β n Θ₁ Θ₂ F = (Z - S) / Z := by
    change ∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ F}, w H.1 / Z = _
    rw [tsum_div_const, hcomplement]
  unfold physicalHmsosTV
  rw [show (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
      |physicalHmsosCutoffAtomMass β n Θ₁ Θ₂ F H -
        physicalHmsosAtomMass β n Θ₁ Θ₂ H|) =
      (fun H => |(if H ∈ F then w H / S else 0) - w H / Z|) by
        funext H
        simp [physicalHmsosCutoffAtomMass, physicalHmsosAtomMass,
          physicalHmsosCutoffPartition, physicalHmsosAtomPartition, w, Z, S]]
  rw [htotal, homit]
  ring

/-- Cutoff partition functions increase to the unrestricted sum, and the normalized cutoff law
converges to the physical law in total variation. For each cutoff, the distance is exactly the
full-law probability of the omitted states (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsos_cutoff_tv (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+)
    (C : PhysicalHmsosHeightCutoffs n Θ₁ Θ₂) :
    Monotone (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) ∧
    Tendsto (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) atTop
      (𝓝 (physicalHmsosAtomPartition β n Θ₁ Θ₂)) ∧
    (∀ k, physicalHmsosTV β n Θ₁ Θ₂ (C.sets k) =
      physicalHmsosOmittedMass β n Θ₁ Θ₂ (C.sets k)) ∧
    Tendsto (fun k => physicalHmsosTV β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 0) := by
  classical
  let w := physicalHmsosAtomWeight β n Θ₁ Θ₂
  let Z := physicalHmsosAtomPartition β n Θ₁ Θ₂
  have hw : Summable w := physicalHmsos_atomWeight_summable β hβ n Θ₁ Θ₂
  have hFtop : Tendsto C.sets atTop atTop := physicalHmsos_cutoffs_tendsto_atTop C
  have hpartMono : Monotone (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) := by
    intro i j hij
    change (∑ H ∈ C.sets i, w H) ≤ (∑ H ∈ C.sets j, w H)
    apply Finset.sum_le_sum_of_subset_of_nonneg (physicalHmsos_cutoffs_subset_of_le C hij)
    intro H hHi hHj
    exact (Real.exp_pos _).le
  have htail : Tendsto (fun k => ∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ C.sets k},
      w H.1) atTop (𝓝 0) := by
    have h := (tendsto_tsum_compl_atTop_zero w).comp hFtop
    change Tendsto (fun k =>
      ∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ C.sets k}, w H.1) atTop (𝓝 0) at h
    exact h
  have hpartEq (k : ℕ) :
      physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k) +
        (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ C.sets k}, w H.1) = Z := by
    dsimp [Z, w, physicalHmsosCutoffPartition, physicalHmsosAtomPartition]
    exact hw.sum_add_tsum_subtype_compl (C.sets k)
  have hpartConv :
      Tendsto (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 Z) := by
    have hconst : Tendsto (fun _ : ℕ => Z) atTop (𝓝 Z) := tendsto_const_nhds
    have hconv := hconst.sub htail
    have hconv' : Tendsto (fun k => Z -
        (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ C.sets k}, w H.1)) atTop (𝓝 Z) := by
      simpa using hconv
    apply hconv'.congr'
    filter_upwards with k
    dsimp [Z]
    linarith [hpartEq k]
  have homitEq (k : ℕ) :
      physicalHmsosOmittedMass β n Θ₁ Θ₂ (C.sets k) =
        (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ C.sets k}, w H.1) /
          physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
    change (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ C.sets k},
      w H.1 / physicalHmsosAtomPartition β n Θ₁ Θ₂) = _
    rw [tsum_div_const]
  have htvEq (k : ℕ) : physicalHmsosTV β n Θ₁ Θ₂ (C.sets k) =
      physicalHmsosOmittedMass β n Θ₁ Θ₂ (C.sets k) :=
    physicalHmsos_cutoffTV_eq_omitted β hβ n Θ₁ Θ₂ (C.sets k) (C.nonempty k)
  have htvConv : Tendsto (fun k => physicalHmsosTV β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 0) := by
    have hdiv := htail.div_const (physicalHmsosAtomPartition β n Θ₁ Θ₂)
    have hdiv' : Tendsto (fun k =>
        (∑' H : {H : PhysicalHmsosRoot n Θ₁ Θ₂ // H ∉ C.sets k}, w H.1) /
          physicalHmsosAtomPartition β n Θ₁ Θ₂) atTop (𝓝 0) := by
      simpa using hdiv
    apply hdiv'.congr'
    filter_upwards with k
    rw [← homitEq k, ← htvEq k]
  exact ⟨hpartMono, hpartConv, ⟨htvEq, htvConv⟩⟩

end TiltedIsing.Impl.Transfer

end
