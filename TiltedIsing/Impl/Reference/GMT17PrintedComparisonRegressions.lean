-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate
public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalChecks
public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
import TiltedIsing.Impl.Reference.GMT17PrintedSecondCanonicalQuartic
import TiltedIsing.Impl.Reference.GMT17PrintedSecondTaylorOutgoing
import Mathlib.Tactic

/-! # The first three prescribed prefixes in the localization comparison -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The canonical readout gives the prescribed reference beta with
the outgoing squared divisor. -/
theorem canonicalReferenceRawQuartic_beta (D : AdaptedInfraredCutoffData)
    (u : ℕ → ℝ) (j : ℕ) :
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
    normalizedPureReferenceBeta D u j =
      (canonicalReferenceRawQuartic D u ρ j).re / (1 + ρ (j + 1)) ^ 2 - u j := by
  simp only [normalizedPureReferenceBeta, sourceRGAction_localPart_mk,
    canonicalReferenceRawQuartic]

/-- The coupling in the all-depth statement initializes the bare quartic
on every finite prefix in its common small ball. -/
theorem printedComparison_bareCoordinate_of_prefix {J : ℕ} (u : Fin (J + 1) → ℝ)
    {η r : ℝ} (hη : η ≤ r) (hr : r < 8) (hu : ∀ k, |u k| ≤ η) :
    let v := 4 * u 0
    let a := Real.log (1 - v / 32)
    0 < 1 - v / 32 ∧ bareCoordinate a = 4 * criticalExtendPrefix u 0 := by
  intro v a
  have hv : v < 32 := by
    dsimp only [v]
    linarith only [le_abs_self (u 0), hu 0, hη, hr]
  refine ⟨by linarith only [hv], ?_⟩
  change bareCoordinate (plaquetteParameter v) = _
  rw [bareCoordinate_plaquetteParameter hv]
  simp [criticalExtendPrefix, v]

/-- At a positive shell the sum splits into the one prescribed local
quartic and all remaining tested trees. -/
theorem Functional.Step.hasSum_sub_carry {a : ℝ} {j : ℕ}
    {s : ShellHistory (j + 1)} {U : Action (j + 2)}
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (h : Functional.Step a (j + 1) s U) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    HasSum (fun τ : ShellTree (j + 1) => Functional.treeValue a (j + 1) s d (Sum.inr τ) q)
      (U d q - localQuartic (j + 2) (s (Fin.last _)).1 d q) := by
  obtain ⟨t, ht, hs⟩ :=
    (Step.inner_iff_explicit_carry.mp ((Functional.step_iff_relational hZ).mp h)) d q
  exact hs.congr_fun fun τ => (Functional.treeValue_eq_of_relational (ht τ)).symm

/-- Shell zero uses the bare terminal quartic and starts with both
ratios zero. The two increments divide by their respective first
outputs before any prescribed quartic at index one is inserted. -/
theorem printedComparison_shellZero (D : AdaptedInfraredCutoffData)
    {a : ℝ} {u : ℕ → ℝ} {J : ℕ} {V : (k : ℕ) → Action k} {ell z : ℕ → ℝ}
    (h₀ : bareCoordinate a = 4 * u 0) (h : PrintedPrescribedPrefix a u J V ell z) :
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
    ρ 0 = 0 ∧ z 0 = 0 ∧ V 0 = bare a ∧
    Functional.Step a 0 (fun _ => (bareCoordinate a, 0)) (V 1) ∧
    Jets 1 (V 1) (ell 1) (z 1) ∧ 1 + z 1 ≠ 0 ∧
    normalizedPureReferenceBeta D u 0 -
        (ell 1 / (1 + z 1)^2 - bareCoordinate a) / 4 =
      (canonicalReferenceRawQuartic D u ρ 0).re / (1 + ρ 1)^2 -
        ell 1 / (1 + z 1)^2 / 4 := by
  obtain ⟨hbare, hz, hZ, hp⟩ := h
  obtain ⟨hs, hj⟩ := hp 0 (Nat.zero_le _)
  have he : (fun i : Fin 1 => (4 * u i.val, z i.val)) =
      fun _ => (bareCoordinate a, 0) := by
    funext i
    fin_cases i
    exact Prod.ext h₀.symm hz
  rw [he] at hs
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D u)
  refine ⟨R.z_zero, hz, hbare, hs, hj, hZ 1 (Nat.succ_le_succ (Nat.zero_le _)), ?_⟩
  rw [canonicalReferenceRawQuartic_beta, h₀]
  ring

/-- Shell one with the two-entry history written out. The trivial
tree carries the prescribed quartic at index one and the divisor
uses the ratio at index two. -/
theorem printedComparison_shellOne (D : AdaptedInfraredCutoffData)
    {a : ℝ} {u : ℕ → ℝ} {J : ℕ} {V : (k : ℕ) → Action k} {ell z : ℕ → ℝ}
    (h₀ : bareCoordinate a = 4 * u 0) (hJ : 1 ≤ J) (h : PrintedPrescribedPrefix a u J V ell z) :
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (4 * u 1, z 1)]
    Functional.Step a 1 s (V 2) ∧ Jets 2 (V 2) (ell 2) (z 2) ∧ 1 + z 2 ≠ 0 ∧
    (∀ d q, HasSum (fun τ : ShellTree 1 => Functional.treeValue a 1 s d (Sum.inr τ) q)
      (V 2 d q - localQuartic 2 (4 * u 1) d q)) ∧
    normalizedPureReferenceBeta D u 1 - (ell 2 / (1 + z 2)^2 - 4 * u 1) / 4 =
      (canonicalReferenceRawQuartic D u ρ 1).re / (1 + ρ 2)^2 -
        ell 2 / (1 + z 2)^2 / 4 := by
  intro ρ s
  obtain ⟨_, hz, hZ, hp⟩ := h
  obtain ⟨hs, hj⟩ := hp 1 hJ
  have he : (fun i : Fin 2 => (4 * u i.val, z i.val)) = s := by
    funext i
    fin_cases i
    · exact Prod.ext h₀.symm hz
    · rfl
  have hguard (i : Fin 2) : 1 + (s i).2 ≠ 0 := by
    rw [← he]
    exact hZ i.val (by omega)
  rw [he] at hs
  refine ⟨hs, hj, hZ 2 (Nat.succ_le_succ hJ), Functional.Step.hasSum_sub_carry hguard hs, ?_⟩
  rw [canonicalReferenceRawQuartic_beta]
  ring

/-- Shell two receives the prescribed quartic at index two, again with
one carry. Its increment uses the two newly measured ratios at index
three, and neither expression uses the quartic at index three. -/
theorem printedComparison_shellTwo (D : AdaptedInfraredCutoffData)
    {a : ℝ} {u : ℕ → ℝ} {J : ℕ} {V : (k : ℕ) → Action k} {ell z : ℕ → ℝ}
    (h₀ : bareCoordinate a = 4 * u 0) (hJ : 2 ≤ J) (h : PrintedPrescribedPrefix a u J V ell z) :
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
    let s : ShellHistory 2 := ![(bareCoordinate a, 0), (4 * u 1, z 1), (4 * u 2, z 2)]
    Functional.Step a 2 s (V 3) ∧ Jets 3 (V 3) (ell 3) (z 3) ∧ 1 + z 3 ≠ 0 ∧
    (∀ d q, HasSum (fun τ : ShellTree 2 => Functional.treeValue a 2 s d (Sum.inr τ) q)
      (V 3 d q - localQuartic 3 (4 * u 2) d q)) ∧
    normalizedPureReferenceBeta D u 2 - (ell 3 / (1 + z 3)^2 - 4 * u 2) / 4 =
      (canonicalReferenceRawQuartic D u ρ 2).re / (1 + ρ 3)^2 -
        ell 3 / (1 + z 3)^2 / 4 := by
  intro ρ s
  obtain ⟨_, hz, hZ, hp⟩ := h
  obtain ⟨hs, hj⟩ := hp 2 hJ
  have he : (fun i : Fin 3 => (4 * u i.val, z i.val)) = s := by
    funext i
    fin_cases i
    · exact Prod.ext h₀.symm hz
    · rfl
    · rfl
  have hguard (i : Fin 3) : 1 + (s i).2 ≠ 0 := by
    rw [← he]
    exact hZ i.val (by omega)
  rw [he] at hs
  refine ⟨hs, hj, hZ 3 (Nat.succ_le_succ hJ), Functional.Step.hasSum_sub_carry hguard hs, ?_⟩
  rw [canonicalReferenceRawQuartic_beta]
  ring

/-- At a genuine trajectory the prescribed inputs are its measured
quartics. In this case its native increment is a consecutive
difference of the trajectory. -/
theorem Functional.HasPrintedTrajectory.prescribedPrefix {a : ℝ} {w : ℕ → ℝ}
    (h : Functional.HasPrintedTrajectory a w) (J : ℕ) :
    ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ),
      PrintedPrescribedPrefix a (fun k => w k / 4) J V ell z ∧
      ∀ k ≤ J, ell (k + 1) / (1 + z (k + 1))^2 - 4 * (w k / 4) =
        w (k + 1) - w k := by
  obtain ⟨V, ell, z, hbare, hV⟩ := h
  have hz := (printed_initial_jets hbare (hV 0).1).2
  have hfour k : 4 * (w k / 4) = w k := by ring
  refine ⟨V, ell, z, ⟨hbare, hz, fun k _ => (hV k).2.1, ?_⟩, ?_⟩
  · intro k _
    exact ⟨by simpa only [hfour] using (hV k).2.2.2, (hV (k + 1)).1⟩
  · intro k _
    rw [hfour, ← (hV (k + 1)).2.2.1]

/-- PROVEN UNDER FURTHER ASSUMPTIONS {the GMT17 input}. With the flat
prescription at shell one, the actual top output differs from that
prescribed input on a punctured interval. The trivial tree at shell
one takes the flat value even on this interval. -/
theorem printedComparison_flatCarry_ne_measured_of_proposition10
    (card : GMT17Proposition10Input) :
    ∃ r > 0, ∀ a : ℝ, 0 < |a| → |a| < r →
      ∃ (U : Action 1) (ell z : ℝ),
        let t := bareCoordinate a / 4
        let s : ShellHistory 1 := ![(4 * t, 0), (4 * t, z)]
        Functional.Step a 0 (fun _ => (4 * t, 0)) U ∧ Jets 1 U ell z ∧ 1 + z ≠ 0 ∧
        4 * t ≠ ell / (1 + z)^2 ∧
        ∃ q : Probe 2 4,
          Functional.treeValue a 1 s 1 (GN.trivial 0) q ≠
            localQuartic 2 (ell / (1 + z)^2) 1 q := by
  obtain ⟨r₀, _, _, _, W, hr₀, _, _, _, _, Hcard⟩ := card
  obtain ⟨r₁, hr₁, Hne⟩ := Functional.first_ne_initial
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a ha har
  have hw := (Hcard a (har.trans_le (min_le_left _ _))).1
  obtain ⟨hw₀, U, ell, z, hs, hj, hZ, hw₁⟩ := hw.first_readout
  have hfour : 4 * (bareCoordinate a / 4) = bareCoordinate a := by ring
  have hne : bareCoordinate a ≠ ell / (1 + z)^2 := by
    rw [← hw₀, ← hw₁]
    exact (Hne a ha (har.trans_le (min_le_right _ _)) _ hw).symm
  refine ⟨U, ell, z, ?_, hj, hZ, ?_, ?_⟩
  · simpa only [hfour] using hs
  · simpa only [hfour] using hne
  · obtain ⟨q, hq⟩ := localQuartic_exists_probe_of_ne_zero 2 (sub_ne_zero.mpr hne)
    refine ⟨q, ?_⟩
    change localQuartic 2 (4 * (bareCoordinate a / 4)) 1 q ≠ localQuartic 2 (ell / (1 + z)^2) 1 q
    rw [hfour]
    intro he
    apply hq
    rw [localQuartic_quartic_linearity, Complex.ofReal_sub, sub_mul,
      ← localQuartic_quartic_linearity, ← localQuartic_quartic_linearity, he, sub_self]

/-- At the zero coupling the finite prefix through shell two can be
realized with zero actions and ratios. Both sides of each outgoing
comparison vanish at shells zero, one and two. -/
theorem printedComparison_zero_through_two (D : AdaptedInfraredCutoffData) :
    let u := criticalExtendPrefix (fun _ : Fin 3 => (0 : ℝ))
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
    PrintedPrescribedPrefix (Real.log (1 - (4 * u 0) / 32)) u 2
      (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0) ∧
    ρ 0 = 0 ∧
    ∀ j ≤ 2,
      ρ (j + 1) = 0 ∧
      (canonicalReferenceRawQuartic D u ρ j).re / (1 + ρ (j + 1)) ^ 2 - u j = 0 ∧
      (0 : ℝ) / (1 + 0) ^ 2 - 4 * u j = 0 := by
  intro u ρ
  have hu : u = fun _ => 0 := by
    funext k
    simp [u, criticalExtendPrefix]
  have ha : Real.log (1 - (4 * u 0) / 32) = 0 := by simp [hu]
  have hinit : (fun _ _ => 0) = bare 0 := bare_zero.symm
  have hnative j :
      Functional.Step 0 j (fun _ => (0, 0)) (fun _ _ => 0) := by
    apply (Functional.step_iff_relational (fun _ => by norm_num)).mpr
    intro d q
    exact ⟨fun _ => 0, fun τ => TreeValue.zero j d τ q, hasSum_zero⟩
  have hprefix : PrintedPrescribedPrefix (Real.log (1 - (4 * u 0) / 32)) u 2
        (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0) := by
    rw [ha, hu]
    refine ⟨hinit, rfl, fun _ _ => by norm_num, fun j _ => ⟨?_, jets_zero (j + 1)⟩⟩
    simpa only [mul_zero] using hnative j
  obtain ⟨r, K, hr, _, H⟩ := canonicalTaylorRatio_quadratic_prefix D
  obtain ⟨r', T, hr', _, H'⟩ := canonicalTaylorRawQuartic_sub_le D
  have hsmall (k : ℕ) (_ : k ≤ 2) : |u k| ≤ 0 := by simp [hu]
  refine ⟨hprefix, (criticalCausalNormalization _).z_zero, ?_⟩
  intro j hj
  have hz := H 2 u 0 le_rfl hr.le hsmall (j + 1) (Nat.succ_le_succ hj)
  have hz' : ρ (j + 1) = 0 := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, abs_nonpos_iff] using hz
  have hq := H' j u 0 le_rfl hr'.le (fun k hk => hsmall k (hk.trans hj))
  have hq' : canonicalReferenceRawQuartic D u ρ j = 0 := by
    simpa [hu, ρ] using hq
  rw [hq']
  simp [hz', hu]

end TiltedIsing.Impl.Reference.GMT17Printed
