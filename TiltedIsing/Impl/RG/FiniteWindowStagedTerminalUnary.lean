-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedLowLineMass
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootScalar
import TiltedIsing.Impl.RG.FiniteWindowStagedWickExpansion

/-! # One fully contracted word at the joint stop -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Integrating one word at the joint stop costs its original engineering
weight, with all slots contracted by the remaining covariance. -/
theorem stagedTerminalWick_word_le (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0)
    (t : StagedTerm w) (y : Fin t.f → ℝ × ℝ) (H : ℝ)
    (hH : 16 * Real.sqrt (max 1 (169 / (4 * Real.pi))) ≤ H) :
    let j := jointStop w
    let R := stagedScale j
    ‖scalarPart (partialWick (low w j) (substitute (stagedWedge w t.β t.rdirs y)))‖ₑ ≤
      ENNReal.ofReal ((H * Real.sqrt R)^t.f * R^ordinaryJetOrder t.dirs) := by
  classical
  intro j R
  let J (l : Fin t.f) := stagedJet w (t.β l) (t.rdirs l) (y l)
  let G := 169 / (4 * Real.pi)
  have hG : 0 ≤ G := by unfold G; positivity
  have hR : 0 < R := stagedScale_pos _
  obtain ⟨ε, -, hWick⟩ := partialWick_substitute_ιMulti (low w j) t.f
  change ‖(basis _).coord ∅ (partialWick (low w j) (substitute (ExteriorAlgebra.ιMulti ℂ t.f J)))‖ₑ ≤ _
  rw [hWick J (fun l i hi => stagedJet_eq_zero_of_not_phi w _ _ _ i hi), map_sum]
  let P (s : Finset (Fin t.f)) := gaussianCovarianceFunctional (Matrix.diagonal (low w j))
    (ExteriorAlgebra.ιMulti ℂ s.card (fun k => xiGen (shiftGen (J (s.orderEmbOfFin rfl k)))))
  have hcoord (s : Finset (Fin t.f)) : (basis _).coord ∅ (ε s •
      (P s • stagedWedgeOn w t.β t.rdirs s y)) =
      ((ε s : ℤ) : ℂ) * (P s * (if s.card = t.f then 1 else 0)) := by
    rw [Units.smul_def, map_zsmul, map_smul, smul_eq_mul, zsmul_eq_mul, coord_empty_stagedWedgeOn]
  change ‖∑ s : Finset (Fin t.f), (basis _).coord ∅ (ε s •
    (P s • stagedWedgeOn w t.β t.rdirs s y))‖ₑ ≤ _
  simp_rw [hcoord]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin t.f))]
  · simp only [Finset.card_univ, Fintype.card_fin, if_true, mul_one, ← ofReal_norm, norm_mul,
      norm_intCast_units, one_mul]
    apply ENNReal.ofReal_le_ofReal
    let s : Finset (Fin t.f) := Finset.univ
    let l (k : Fin s.card) := s.orderEmbOfFin rfl k
    have h := norm_gaussian_linearWedge_le (low w j) s (fun l => (t.β l).2)
      (fun l a => J l (phiIdx a (!(t.β l).2)))
    have hvec (k : Fin s.card) : xiGen (shiftGen (J (l k))) =
        if (t.β (l k)).2 = true then ∑ a, J (l k) (phiIdx a (!(t.β (l k)).2)) • blackVector a
        else ∑ a, J (l k) (phiIdx a (!(t.β (l k)).2)) • whiteVector a :=
      xiGen_shiftGen_stagedJet w _ _ _
    have hWedge : ‖P s‖ ≤ if 2 * (Finset.univ.filter
        (fun k : Fin s.card => (t.β (l k)).2 = true)).card = s.card then
          ∏ k : Fin s.card, Real.sqrt (∑ a, ‖low w j a‖ *
            ‖J (l k) (phiIdx a (!(t.β (l k)).2))‖ ^ 2)
        else 0 := by
      unfold P
      simp_rw [show s.orderEmbOfFin rfl = l from rfl, hvec]
      exact h
    refine hWedge.trans ?_
    by_cases hb : 2 * (Finset.univ.filter
        (fun k : Fin s.card => (t.β (l k)).2 = true)).card = s.card
    · rw [if_pos hb]
      have hB (k : Fin s.card) :
          Real.sqrt (∑ a, ‖low w j a‖ * ‖J (l k) (phiIdx a (!(t.β (l k)).2))‖ ^ 2) ≤
            (H * Real.sqrt R) * R^((t.dirs (l k)).length) := by
        have hs := stagedLowCov_jet_normSq_le w hSize (t.β (l k)) (t.rdirs (l k))
          (t.rdirs_dir _) (y (l k)) (!(t.β (l k)).2)
        rw [StagedTerm.length_rdirs] at hs
        refine (Real.sqrt_le_sqrt hs).trans ?_
        change Real.sqrt (G*R*(2*R)^(2*(t.dirs (l k)).length)) ≤ _
        rw [Real.sqrt_mul (by positivity), pow_mul', Real.sqrt_sq (by positivity),
          Real.sqrt_mul hG, mul_pow]
        have hg : 4 * Real.sqrt G ≤ H := by
          have hΓ := Real.sqrt_le_sqrt (le_max_right 1 G)
          nlinarith [Real.sqrt_nonneg G]
        have hp : (2 : ℝ)^(t.dirs (l k)).length ≤ 4 :=
          (pow_le_pow_right₀ (by norm_num) (t.dirs_len (l k))).trans_eq (by norm_num)
        calc
          _ = ((2 : ℝ)^(t.dirs (l k)).length * Real.sqrt G) *
              (Real.sqrt R * R^(t.dirs (l k)).length) := by ring
          _ ≤ _ := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg G)).trans hg) (by positivity)
      refine (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun k _ => hB k)).trans_eq ?_
      have hd : (∑ i : Fin s.card, (t.dirs (l i)).length) = ordinaryJetOrder t.dirs := by
        change (∑ i : Fin s.card, (t.dirs (s.orderEmbOfFin rfl i)).length) = _
        simpa only [s, ordinaryJetOrder] using
          (sum_orderEmbOfFin s (fun i => (t.dirs i).length))
      have hc : s.card = t.f := by simp only [s, Finset.card_univ, Fintype.card_fin]
      calc
        _ = (H * Real.sqrt R)^s.card * R^(∑ i : Fin s.card, (t.dirs (l i)).length) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum]
        _ = _ := by rw [hd, hc]
    · rw [if_neg hb]
      have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 16 * Real.sqrt (max 1 G)).trans hH
      positivity
  · intro s _ h
    have h' : s.card ≠ t.f := fun hs => h (Finset.eq_univ_of_card s (by simpa using hs))
    simp [h']
  · simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
