-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeComparisonNorm
import TiltedIsing.Impl.Reference.LatticeContactProducts
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Consistency of local polynomial rows in the comparison norm -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The engineering weight of a local contact, including its derivative
labels and source degree. -/
@[expose] noncomputable def nativeJetContactWeight {f : ℕ}
    (m : ℕ) (ρ s : ℝ) (dirs : Fin f → List (Fin 2)) : ℝ :=
  max 0 (ρ^f * (Real.sqrt s)^f * s^(ordinaryJetOrder dirs + m) / s^2)

/-- At positive period the comparison mass of a contact family is exactly
the sum of its weighted coefficient moduli. Distinct signed contributions
to one label have already been added in the amplitude for that label. -/
theorem nativeJetLatticeRealNorm_eq_tsum_contact {I : Type*} {m : ℕ}
    (f : I → ℕ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (T κ ρ s r : ℝ) (site : ℤ × ℤ → ℝ × ℝ) (hT : 0 < r*T)
    (hslots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (U : nativeJetLatticeFamilies m f T κ ρ s r dirs site) (c : I → ℂ)
    (hU : ∀ l, U.val.val l = VectorMeasure.dirac 0 (c l)) :
    nativeJetLatticeRealNorm m f T κ ρ s r dirs site U =
      ∑' l, nativeJetContactWeight m ρ s (dirs l) * ‖c l‖ := by
  letI : Fact (0 < r*T) := ⟨hT⟩
  change (nativeJetFamilyMassAt f T κ ρ s r dirs U.val.val).toReal = _
  rw [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass]
  have hrow (l : I) : nativeJetMass T κ ρ s r (dirs l) (U.val.val l) =
      ENNReal.ofReal (nativeJetContactWeight m ρ s (dirs l)) * ‖c l‖ₑ := by
    rw [hU l, nativeJetMass_dirac_contact (hslots l)]
    simp [nativeJetContactWeight]
  simp_rw [hrow]
  rw [ENNReal.tsum_toReal_eq (fun l => ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)]
  congr 1
  funext l
  have hw : 0 ≤ nativeJetContactWeight m ρ s (dirs l) := le_max_left _ _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw, toReal_enorm]

/-- Fixed-depth convergence of the local-polynomial defect in the lattice
comparison norm. The summable budget A pays for replacing finite shell
lines by plane values. R is a dominated amplitude defect. Either budget
can incorporate a signed sum of histories within each label. -/
theorem nativeJetLatticeContactLimit_of_lineRates {I : Type*} {m : ℕ}
    (f : I → ℕ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (T : ℝ → ℝ) (κ ρ s r : ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ) (j : ℕ)
    (U V : ∀ L, nativeJetLatticeFamilies m f (T L) κ ρ s r dirs (site L))
    (A D : I → ℝ) (R : ℝ → I → ℝ)
    (hA : Summable A) (hD : Summable D)
    (hR : ∀ l, Tendsto (fun L => R L l) atTop (𝓝 0))
    (hrows : ∀ᶠ L in atTop, ∃ hT : 0 < r*T L,
      letI : Fact (0 < r*T L) := ⟨hT⟩
      ∀ l, 0 ≤ A l * (2^j/L^2) + R L l ∧
        nativeJetMass (T L) κ ρ s r (dirs l) ((U L - V L).val.val l) ≤
          ENNReal.ofReal (A l * (2^j/L^2) + R L l) ∧
        0 ≤ R L l ∧ R L l ≤ D l) :
    let N L := nativeJetLatticeRealNorm m f (T L) κ ρ s r dirs (site L) (U L - V L)
    (∀ᶠ L in atTop, N L ≤ (∑' l, A l) * (2^j/L^2) + ∑' l, R L l) ∧
    Tendsto N atTop (𝓝 0) := by
  intro N
  have hsumR : Tendsto (fun L => ∑' l, R L l) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := R) (g := fun _ => (0 : ℝ)) hD hR
      (hrows.mono fun L hL l => by
        obtain ⟨_, h⟩ := hL
        rw [Real.norm_of_nonneg (h l).2.2.1]
        exact (h l).2.2.2)
  have hbound : ∀ᶠ L in atTop, N L ≤ (∑' l, A l) * (2^j/L^2) + ∑' l, R L l := by
    filter_upwards [hrows] with L hL
    obtain ⟨hT, hL⟩ := hL
    letI : Fact (0 < r*T L) := ⟨hT⟩
    let bound l := A l * (2^j/L^2) + R L l
    have hn (l : I) : 0 ≤ bound l := (hL l).1
    have hr : Summable (R L) := hD.of_nonneg_of_le
      (fun l => (hL l).2.2.1) (fun l => (hL l).2.2.2)
    have hsum : Summable bound := (hA.mul_right ((2 : ℝ)^j/L^2)).add hr
    have hmass := ENNReal.tsum_le_tsum fun l => (hL l).2.1
    change _ ≤ ∑' l, ENNReal.ofReal (bound l) at hmass
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum] at hmass
    have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rw [ENNReal.toReal_ofReal (tsum_nonneg hn)] at hs
    change (nativeJetFamilyMassAt f (T L) κ ρ s r dirs (U L - V L).val.val).toReal ≤ _
    rw [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass]
    simpa only [bound, (hA.mul_right ((2 : ℝ)^j/L^2)).tsum_add hr, hA.tsum_mul_right]
      using hs
  have he : Tendsto (fun L : ℝ => (2 : ℝ)^j/L^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0) :
        Tendsto (fun L : ℝ => L^2) atTop atTop)).const_mul ((2 : ℝ)^j))
  have hupper : Tendsto (fun L => (∑' l, A l) * (2^j/L^2) + ∑' l, R L l) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (he.const_mul (∑' l, A l)).add hsumR
  exact ⟨hbound, squeeze_zero' (Eventually.of_forall fun L =>
    nativeJetLatticeRealNorm_nonneg m f (T L) κ ρ s r dirs (site L) _) hbound hupper⟩

/-- For a finite set of polynomial labels, countably many signed histories
per label can supply the line and amplitude budgets. The histories at each
label are summed with their signs before taking the contact mass. The weight
can include the norm cost of reconstructing that contact on the lattice. -/
theorem nativeJetLatticeContactLimit_of_signedHistories {I : Type*} [Finite I]
    {J : I → Type*} {m : ℕ}
    (f : I → ℕ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (T : ℝ → ℝ) (κ ρ s r : ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ) (j : ℕ)
    (U V : ∀ L, nativeJetLatticeFamilies m f (T L) κ ρ s r dirs (site L))
    (w : I → ℝ) (hw : ∀ l, 0 ≤ w l)
    (a finite : ℝ → ∀ l, J l → ℂ) (b plane : ∀ l, J l → ℂ)
    (C A D : ∀ l, J l → ℝ)
    (hA : ∀ l, Summable (A l)) (hD : ∀ l, Summable (D l))
    (hP : ∀ l, Summable (fun i => b l i * plane l i))
    (hamp : ∀ l i, Tendsto (fun L => a L l i) atTop (𝓝 (b l i)))
    (hrows : ∀ l, ∀ᶠ L in atTop, ∀ i,
      ‖finite L l i - plane l i‖ ≤ C l i * (2^j/L^2) ∧
      ‖a L l i‖ * C l i ≤ A l i ∧ ‖a L l i - b l i‖ * ‖plane l i‖ ≤ D l i)
    (hcontact : ∀ᶠ L in atTop, ∃ hT : 0 < r*T L,
      letI : Fact (0 < r*T L) := ⟨hT⟩
      ∀ l, nativeJetMass (T L) κ ρ s r (dirs l) ((U L - V L).val.val l) ≤
        ENNReal.ofReal (w l * ‖(∑' i, a L l i * finite L l i) - ∑' i, b l i * plane l i‖)) :
    let R L l := ∑' i, ‖a L l i - b l i‖ * ‖plane l i‖
    let N L := nativeJetLatticeRealNorm m f (T L) κ ρ s r dirs (site L) (U L - V L)
    (∀ᶠ L in atTop,
      N L ≤ (∑' l, w l * ∑' i, A l i) * (2^j/L^2) + ∑' l, w l * R L l) ∧
    Tendsto N atTop (𝓝 0) := by
  intro R N
  let δ L l := (∑' i, a L l i * finite L l i) - ∑' i, b l i * plane l i
  have hscalar (l : I) :=
    contact_tsum_tendsto_plane_of_lineRates (fun L => a L l) (fun L => finite L l)
      (b l) (plane l) (C l) (A l) (D l) j (hA l) (hD l) (hP l) (hamp l) (hrows l)
  have hbound : ∀ᶠ L in atTop, ∀ l, ‖δ L l‖ ≤ (∑' i, A l i) * (2^j/L^2) + R L l :=
    eventually_all.mpr fun l => (hscalar l).2.1
  refine nativeJetLatticeContactLimit_of_lineRates f dirs T κ ρ s r site j U V
    (fun l => w l * ∑' i, A l i) (fun l => w l * ∑' i, D l i) (fun L l => w l * R L l)
    Summable.of_finite Summable.of_finite (fun l => ?_) ?_
  · simpa only [mul_zero] using (hscalar l).1.const_mul (w l)
  · filter_upwards [hcontact, hbound, eventually_all.mpr hrows] with L hL hB hRow
    obtain ⟨hT, hL⟩ := hL
    refine ⟨hT, fun l => ?_⟩
    have hle : w l * ‖δ L l‖ ≤ (w l * ∑' i, A l i) * (2^j/L^2) + w l * R L l := by
      simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left (hB l) (hw l)
    refine ⟨(mul_nonneg (hw l) (norm_nonneg _)).trans hle,
      (hL l).trans (ENNReal.ofReal_le_ofReal hle), ?_, ?_⟩
    · exact mul_nonneg (hw l) (tsum_nonneg fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hnonneg (i : J l) : 0 ≤ ‖a L l i - b l i‖ * ‖plane l i‖ := by positivity
      have hle (i : J l) := (hRow l i).2.2
      have hs := (hD l).of_nonneg_of_le hnonneg hle
      exact mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hle (hD l)) (hw l)

end TiltedIsing.Impl.Reference.Packet7R1
